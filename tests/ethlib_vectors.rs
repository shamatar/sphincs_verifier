#![cfg(feature = "sha3")]

mod common;

use sphincs_verifier::keccak::KeccakImplementation;
use sphincs_verifier::keccak::sha3_backend::{Sha3Hasher, Sha3Keccak, Sha3Transcript};
use sphincs_verifier::message_digest::Message;
use sphincs_verifier::params::{Lean128Hypertree, Lean128SingleTree, LeanSphincsEthLib};
use sphincs_verifier::sig_reader::BasicSignatureReader;
use sphincs_verifier::tweakable_hash::KeccakTweakableHash;
use sphincs_verifier::{
    PackedPublicKey, PublicKey, VerificationError, signature_bytes, verify, verify_slice,
    verify_slice_with_keccak, verify_slice_with_packed_key, verify_with_keccak,
    verify_with_packed_key,
};

type EthLibPublicKey = PublicKey<KeccakTweakableHash<16>>;

struct Keccak {
    hasher: Sha3Hasher,
    transcript: Sha3Transcript,
}

impl Keccak {
    fn new() -> Self {
        Self {
            hasher: Sha3Keccak::new_hasher(),
            transcript: Sha3Keccak::new_transcript(),
        }
    }

    fn verify(
        &mut self,
        public_key: &EthLibPublicKey,
        message: &Message,
        signature: &[u8],
    ) -> Result<(), VerificationError> {
        verify_slice::<LeanSphincsEthLib, _, _>(
            public_key,
            message,
            signature,
            &mut self.hasher,
            &mut self.transcript,
        )
    }
}

fn known_answer() -> (EthLibPublicKey, Message, Vec<u8>) {
    let case = common::ethlib_known_answer();
    (
        PublicKey::from_slice(&case.public_key).expect("public key"),
        case.message.as_slice().try_into().expect("message"),
        case.signature,
    )
}

#[test]
fn pinned_ethlib_vectors() {
    let mut keccak = Keccak::new();
    let vectors = common::ethlib_vectors();
    assert_eq!(vectors.len(), 26);

    for case in vectors {
        let public_key = EthLibPublicKey::from_slice(&case.public_key);
        let message = Message::try_from(case.message.as_slice()).ok();
        let (Some(public_key), Some(message)) = (public_key, message) else {
            assert_eq!(case.expected, None, "{}", case.name);
            continue;
        };

        let result = keccak.verify(&public_key, &message, &case.signature);
        match case.expected {
            Some(true) => assert_eq!(result, Ok(()), "{}", case.name),
            Some(false) => assert!(
                matches!(
                    result,
                    Err(VerificationError::RootMismatch | VerificationError::WotsTargetSumMismatch)
                ),
                "{}: {result:?}",
                case.name
            ),
            None => assert!(
                matches!(
                    result,
                    Err(VerificationError::SignatureTooShort | VerificationError::SignatureTooLong)
                ),
                "{}: {result:?}",
                case.name
            ),
        }
    }
}

#[test]
fn every_signature_byte_is_authenticated() {
    let mut keccak = Keccak::new();
    let (public_key, message, mut signature) = known_answer();
    assert_eq!(keccak.verify(&public_key, &message, &signature), Ok(()));

    for offset in 0..signature.len() {
        signature[offset] ^= 1;
        assert!(
            keccak.verify(&public_key, &message, &signature).is_err(),
            "signature byte {offset}"
        );
        signature[offset] ^= 1;
    }
    assert_eq!(keccak.verify(&public_key, &message, &signature), Ok(()));
}

#[test]
fn every_key_and_message_byte_is_authenticated() {
    let mut keccak = Keccak::new();
    let case = common::ethlib_known_answer();
    let (_, message, signature) = known_answer();

    for offset in 0..case.public_key.len() {
        let mut bytes = case.public_key.clone();
        bytes[offset] ^= 1;
        let public_key = PublicKey::from_slice(&bytes).expect("public key");
        assert!(
            keccak.verify(&public_key, &message, &signature).is_err(),
            "public key byte {offset}"
        );
    }

    let (public_key, _, _) = known_answer();
    for offset in 0..message.len() {
        let mut message = message;
        message[offset] ^= 1;
        assert!(
            keccak.verify(&public_key, &message, &signature).is_err(),
            "message byte {offset}"
        );
    }
}

#[test]
fn rejects_wrong_lengths() {
    let mut keccak = Keccak::new();
    let (public_key, message, mut signature) = known_answer();
    assert_eq!(signature.len(), signature_bytes::<LeanSphincsEthLib>());

    for length in 0..signature.len() {
        assert_eq!(
            keccak.verify(&public_key, &message, &signature[..length]),
            Err(VerificationError::SignatureTooShort),
            "length {length}"
        );
    }
    signature.push(0);
    assert_eq!(
        keccak.verify(&public_key, &message, &signature),
        Err(VerificationError::SignatureTooLong)
    );
}

// A reader that runs dry mid-way must leave the hasher and the transcript reusable.
#[test]
fn streaming_reader_recovers_from_truncation() {
    let mut keccak = Keccak::new();
    let (public_key, message, mut signature) = known_answer();

    let mut streamed = |signature: &[u8]| {
        verify::<LeanSphincsEthLib, _, _, _>(
            &public_key,
            &message,
            &mut BasicSignatureReader::new(signature),
            &mut keccak.hasher,
            &mut keccak.transcript,
        )
    };

    for length in (0..signature.len()).step_by(7) {
        assert_eq!(
            streamed(&signature[..length]),
            Err(VerificationError::SignatureTooShort),
            "length {length}"
        );
        assert_eq!(streamed(&signature), Ok(()), "after length {length}");
    }
    signature.push(0);
    assert_eq!(
        streamed(&signature),
        Err(VerificationError::SignatureTooLong)
    );
}

#[test]
fn verifies_with_keccak_created_from_implementation() {
    let (public_key, message, mut signature) = known_answer();
    let check = |signature: &[u8]| {
        verify_with_keccak::<LeanSphincsEthLib, Sha3Keccak, _>(
            &public_key,
            &message,
            &mut BasicSignatureReader::new(signature),
        )
    };

    assert_eq!(check(&signature), Ok(()));
    signature[0] ^= 1;
    assert!(check(&signature).is_err());
}

#[test]
fn verifies_slice_with_keccak_created_from_implementation() {
    let (public_key, message, mut signature) = known_answer();
    let check = |signature: &[u8]| {
        verify_slice_with_keccak::<LeanSphincsEthLib, Sha3Keccak>(&public_key, &message, signature)
    };

    assert_eq!(check(&signature), Ok(()));
    assert_eq!(
        check(&signature[1..]),
        Err(VerificationError::SignatureTooShort)
    );
    signature[0] ^= 1;
    assert!(check(&signature).is_err());
}

#[test]
fn pinned_ethlib_vectors_with_packed_key() {
    for case in common::ethlib_vectors() {
        let public_key = PackedPublicKey::try_from(case.public_key.as_slice()).ok();
        let message = Message::try_from(case.message.as_slice()).ok();
        let (Some(public_key), Some(message)) = (public_key, message) else {
            assert_eq!(case.expected, None, "{}", case.name);
            continue;
        };

        let from_slice = verify_slice_with_packed_key::<LeanSphincsEthLib, Sha3Keccak>(
            &public_key,
            &message,
            &case.signature,
        );
        assert_eq!(
            from_slice.is_ok(),
            case.expected == Some(true),
            "{}",
            case.name
        );

        // The reader variant has no upfront length check, only the outcome can be compared.
        let from_reader = verify_with_packed_key::<LeanSphincsEthLib, Sha3Keccak, _>(
            &public_key,
            &message,
            &mut BasicSignatureReader::new(&case.signature),
        );
        assert_eq!(from_reader.is_ok(), from_slice.is_ok(), "{}", case.name);
    }
}

#[test]
fn packed_key_matches_parsed_key() {
    let case = common::ethlib_known_answer();
    let packed = PackedPublicKey::try_from(case.public_key.as_slice()).expect("public key");
    assert_eq!(
        EthLibPublicKey::from(&packed),
        EthLibPublicKey::from_slice(&case.public_key).expect("public key")
    );
}

// Every parameter set with 16-byte nodes takes a packed key.
#[test]
fn packed_key_covers_16_byte_parameter_sets() {
    let public_key = [0u8; 32];
    let message = [0u8; 32];
    assert_eq!(
        verify_slice_with_packed_key::<Lean128Hypertree, Sha3Keccak>(&public_key, &message, &[]),
        Err(VerificationError::SignatureTooShort)
    );
    assert_eq!(
        verify_slice_with_packed_key::<Lean128SingleTree, Sha3Keccak>(&public_key, &message, &[]),
        Err(VerificationError::SignatureTooShort)
    );
}
