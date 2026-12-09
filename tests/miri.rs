//! One accepted and one rejected signature per parameter set, few enough to run under Miri:
//!
//! ```sh
//! MIRIFLAGS=-Zmiri-disable-isolation RUSTFLAGS='--cfg keccak_backend="soft"' \
//!     cargo +nightly miri test --test miri
//! ```
//!
//! Isolation is disabled for the vectors to be read from disk, and the portable Keccak
//! backend is selected because Miri does not interpret the ARMv8 SHA-3 instructions.

#![cfg(feature = "sha3")]

mod common;

use sphincs_verifier::keccak::sha3_backend::Sha3Keccak;
use sphincs_verifier::params::{LeanSphincs, LeanSphincsEthLib};
use sphincs_verifier::{PublicKey, SphincsParameters, VerificationError, verify_slice_with_keccak};

struct Case<P: SphincsParameters> {
    public_key: PublicKey<P::Hash>,
    message: P::Message,
    signature: Vec<u8>,
}

impl<P: SphincsParameters> Case<P> {
    fn verify(&self) -> Result<(), VerificationError> {
        verify_slice_with_keccak::<P, Sha3Keccak>(&self.public_key, &self.message, &self.signature)
    }

    /// Corrupts the last node of the top authentication path: everything before the final
    /// comparison still runs.
    fn with_wrong_root(mut self) -> Self {
        *self.signature.last_mut().expect("signature") ^= 1;
        self
    }
}

fn lean_sphincs() -> Case<LeanSphincs> {
    let source = common::downloaded_text(common::LEAN_SPEC)
        .expect("fixtures are absent: run scripts/download_test_vectors.py");
    Case {
        public_key: PublicKey::from_slice(&common::lean_bytes(&source, "publicKey"))
            .expect("public key"),
        message: common::lean_message(),
        signature: common::lean_bytes(&source, "signature"),
    }
}

fn lean_sphincs_ethlib() -> Case<LeanSphincsEthLib> {
    let case = common::ethlib_known_answer();
    Case {
        public_key: PublicKey::from_slice(&case.public_key).expect("public key"),
        message: case.message.as_slice().try_into().expect("message"),
        signature: case.signature,
    }
}

#[test]
fn lean_sphincs_accepts() {
    assert_eq!(lean_sphincs().verify(), Ok(()));
}

#[test]
fn lean_sphincs_rejects() {
    assert_eq!(
        lean_sphincs().with_wrong_root().verify(),
        Err(VerificationError::RootMismatch)
    );
}

#[test]
fn lean_sphincs_ethlib_accepts() {
    assert_eq!(lean_sphincs_ethlib().verify(), Ok(()));
}

#[test]
fn lean_sphincs_ethlib_rejects() {
    assert_eq!(
        lean_sphincs_ethlib().with_wrong_root().verify(),
        Err(VerificationError::RootMismatch)
    );
}
