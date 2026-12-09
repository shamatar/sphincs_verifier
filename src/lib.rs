#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]

pub mod address;
mod bits;
pub mod error;
pub mod fors;
pub mod hypertree;
pub mod keccak;
mod merkle;
pub mod message_digest;
pub mod params;
pub mod public_key;
pub mod sig_reader;
pub mod tweakable_hash;
pub mod verifier;
pub mod wots;

#[cfg(all(test, feature = "sha3"))]
mod roundtrip_tests;

pub use error::VerificationError;
pub use public_key::{PackedPublicKey, PublicKey};
pub use verifier::{
    SphincsParameters, signature_bytes, verify, verify_slice, verify_slice_with_keccak,
    verify_slice_with_packed_key, verify_with_keccak, verify_with_packed_key,
};
