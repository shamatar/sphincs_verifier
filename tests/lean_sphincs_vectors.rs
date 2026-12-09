//! Vectors of `ethereum/lean-sphincs`, fetched by `scripts/download_test_vectors.py`.

#![cfg(feature = "sha3")]

mod common;

use sphincs_verifier::keccak::KeccakImplementation;
use sphincs_verifier::keccak::sha3_backend::Sha3Keccak;
use sphincs_verifier::params::LeanSphincs;
use sphincs_verifier::sig_reader::BasicSignatureReader;
use sphincs_verifier::{
    PublicKey, SphincsParameters, VerificationError, signature_bytes, verify_slice_with_keccak,
    verify_with_keccak,
};

const NODE_BYTES: usize = 18;
const MESSAGE_BYTES: usize = 36;

const SOLIDITY: &str = "ethereum/lean-sphincs/evm/test/LeanSphincs.t.sol";
const LEAN: &str = "ethereum/lean-sphincs/formal/Tests/Spec.lean";

type Key = PublicKey<<LeanSphincs as SphincsParameters>::Hash>;
type Message = <LeanSphincs as SphincsParameters>::Message;

fn downloaded(path: &str) -> String {
    common::downloaded_text(path)
        .expect("fixtures are absent: run scripts/download_test_vectors.py")
}

fn verify(public_key: &Key, message: &Message, signature: &[u8]) -> Result<(), VerificationError> {
    verify_slice_with_keccak::<LeanSphincs, Sha3Keccak>(public_key, message, signature)
}

/// The message of `formal/Tests/Spec.lean`: `a0 a1 … c3`.
fn lean_message() -> Message {
    let mut message = [0u8; MESSAGE_BYTES];
    for (byte, value) in message.iter_mut().zip(0xa0u8..) {
        *byte = value;
    }
    message
}

struct LeanVectors {
    source: String,
}

impl LeanVectors {
    fn load() -> Self {
        Self {
            source: downloaded(LEAN),
        }
    }

    fn key(&self, name: &str) -> Key {
        Key::from_slice(&common::lean_bytes(&self.source, name)).expect("public key")
    }

    fn bytes(&self, name: &str) -> Vec<u8> {
        common::lean_bytes(&self.source, name)
    }
}

#[test]
fn signature_size_matches_reference() {
    assert_eq!(signature_bytes::<LeanSphincs>(), 5646);
}

#[test]
fn solidity_vectors() {
    let cases = common::solidity_cases(&downloaded(SOLIDITY), NODE_BYTES, MESSAGE_BYTES);
    assert_eq!(cases.len(), 25);
    assert_eq!(
        cases
            .iter()
            .filter(|case| case.expected == Some(true))
            .count(),
        4
    );

    for case in cases {
        let public_key = Key {
            seed: <[u8; NODE_BYTES]>::try_from(case.public_seed.as_slice())
                .expect("seed")
                .into(),
            root: <[u8; NODE_BYTES]>::try_from(case.root.as_slice())
                .expect("root")
                .into(),
        };
        let message = Message::try_from(case.message.as_slice()).expect("message");
        let result = verify(&public_key, &message, &case.signature);
        assert_eq!(
            result.is_ok(),
            case.expected == Some(true),
            "{}: {result:?}",
            case.name
        );

        if case.name.starts_with("sum_") {
            assert_eq!(
                result,
                Err(VerificationError::WotsTargetSumMismatch),
                "{}",
                case.name
            );
        }
        if case.name.starts_with("root_bit") {
            assert_eq!(
                result,
                Err(VerificationError::RootMismatch),
                "{}",
                case.name
            );
        }
    }
}

#[test]
fn lean_vectors() {
    let vectors = LeanVectors::load();
    let message = lean_message();

    let public_key = vectors.key("publicKey");
    let signature = vectors.bytes("signature");
    assert_eq!(verify(&public_key, &message, &signature), Ok(()));

    let mut reversed = message;
    reversed.reverse();
    assert!(verify(&public_key, &reversed, &signature).is_err());

    // The last leaf of the top tree.
    let high_key = vectors.key("highPublicKey");
    let high_signature = vectors.bytes("highSignature");
    assert_eq!(verify(&high_key, &message, &high_signature), Ok(()));
    assert!(verify(&public_key, &message, &high_signature).is_err());

    assert_eq!(
        verify(
            &high_key,
            &message,
            &high_signature[..high_signature.len() - 1]
        ),
        Err(VerificationError::SignatureTooShort)
    );
    let mut longer = high_signature.clone();
    longer.push(0);
    assert_eq!(
        verify(&high_key, &message, &longer),
        Err(VerificationError::SignatureTooLong)
    );

    // `sum341Signature` of the reference: the one-time signature of layer 1 replaced.
    let wots = vectors.bytes("sum341Wots");
    let fors_bytes = 16 * (10 + 1) * NODE_BYTES;
    let layer_1 = NODE_BYTES + fors_bytes + (4 + 36 * NODE_BYTES + 5 * NODE_BYTES);
    assert_eq!(wots.len(), 4 + 36 * NODE_BYTES);
    let mut sum_341 = high_signature.clone();
    sum_341[layer_1..layer_1 + wots.len()].copy_from_slice(&wots);
    assert_ne!(sum_341, high_signature);
    assert_eq!(
        verify(&high_key, &message, &sum_341),
        Err(VerificationError::WotsTargetSumMismatch)
    );

    let root_bit_key = vectors.key("rootBitPublicKey");
    let root_bit_signature = vectors.bytes("rootBitSignature");
    assert_eq!(
        verify(&root_bit_key, &message, &root_bit_signature),
        Err(VerificationError::RootMismatch)
    );
}

#[test]
fn every_signature_byte_is_authenticated() {
    let vectors = LeanVectors::load();
    let public_key = vectors.key("highPublicKey");
    let message = lean_message();
    let mut signature = vectors.bytes("highSignature");

    for offset in 0..signature.len() {
        signature[offset] ^= 1 << (offset % 8);
        assert!(
            verify(&public_key, &message, &signature).is_err(),
            "signature byte {offset}"
        );
        signature[offset] ^= 1 << (offset % 8);
    }
    assert_eq!(verify(&public_key, &message, &signature), Ok(()));
}

#[test]
fn every_key_and_message_byte_is_authenticated() {
    let vectors = LeanVectors::load();
    let key_bytes = vectors.bytes("publicKey");
    let message = lean_message();
    let signature = vectors.bytes("signature");

    for offset in 0..key_bytes.len() {
        let mut tampered = key_bytes.clone();
        tampered[offset] ^= 0x10;
        let public_key = Key::from_slice(&tampered).expect("public key");
        assert!(
            verify(&public_key, &message, &signature).is_err(),
            "key byte {offset}"
        );
    }

    let public_key = Key::from_slice(&key_bytes).expect("public key");
    for offset in 0..message.len() {
        let mut tampered = message;
        tampered[offset] ^= 0x10;
        assert!(
            verify(&public_key, &tampered, &signature).is_err(),
            "message byte {offset}"
        );
    }
}

#[test]
fn streaming_reader_agrees() {
    let vectors = LeanVectors::load();
    let public_key = vectors.key("publicKey");
    let message = lean_message();
    let signature = vectors.bytes("signature");

    let check = |signature: &[u8]| {
        verify_with_keccak::<LeanSphincs, Sha3Keccak, _>(
            &public_key,
            &message,
            &mut BasicSignatureReader::new(signature),
        )
    };
    assert_eq!(check(&signature), Ok(()));
    for length in [0, 17, 18, 3185, 3186, 3190, signature.len() - 1] {
        assert_eq!(
            check(&signature[..length]),
            Err(VerificationError::SignatureTooShort),
            "length {length}"
        );
    }
}

// A reader that runs dry at any point must leave the hasher and the transcript reusable.
#[test]
fn streaming_reader_recovers_from_truncation() {
    let vectors = LeanVectors::load();
    let public_key = vectors.key("publicKey");
    let message = lean_message();
    let signature = vectors.bytes("signature");
    let mut hasher = Sha3Keccak::new_hasher();
    let mut transcript = Sha3Keccak::new_transcript();

    let mut streamed = |signature: &[u8]| {
        sphincs_verifier::verify::<LeanSphincs, _, _, _>(
            &public_key,
            &message,
            &mut BasicSignatureReader::new(signature),
            &mut hasher,
            &mut transcript,
        )
    };
    for length in 0..signature.len() {
        assert_eq!(
            streamed(&signature[..length]),
            Err(VerificationError::SignatureTooShort),
            "length {length}"
        );
        assert_eq!(streamed(&signature), Ok(()), "after length {length}");
    }
}
