//! Naive backend over the `sha3` crate.

use super::{
    KeccakImplementation, KeccakReusableHasher, KeccakReusableHasherDirtyState, KeccakTranscript,
};
use sha3::{Digest, Keccak256};

#[derive(Clone, Copy, Debug)]
pub struct Sha3Keccak;

#[derive(Debug)]
#[repr(transparent)]
pub struct Sha3Hasher(Keccak256);

#[derive(Debug)]
#[repr(transparent)]
pub struct Sha3HasherDirtyState(Keccak256);

#[derive(Debug)]
pub struct Sha3Transcript(Keccak256);

impl KeccakImplementation for Sha3Keccak {
    type KeccakTranscript = Sha3Transcript;
    type KeccakReusableHasher = Sha3Hasher;

    fn new_transcript() -> Self::KeccakTranscript {
        Sha3Transcript(Keccak256::new())
    }

    fn new_hasher() -> Self::KeccakReusableHasher {
        Sha3Hasher(Keccak256::new())
    }
}

fn truncate_into<const N: usize>(hasher: &mut Keccak256, destination: &mut [u8; N]) {
    const { assert!(N > 0) };
    const { assert!(N <= 32) };

    let full = hasher.finalize_reset();
    destination.copy_from_slice(&full[..N]);
}

impl KeccakTranscript for Sha3Transcript {
    fn absorb(&mut self, input: &[u8]) {
        self.0.update(input);
    }

    fn finalize_reset_into<const N: usize>(&mut self, destination: &mut [u8; N]) {
        truncate_into(&mut self.0, destination);
    }
}

impl KeccakReusableHasher for Sha3Hasher {
    type KeccakReusableHasherDirtyState = Sha3HasherDirtyState;

    fn update(&mut self, input: &[u8]) -> &mut Self::KeccakReusableHasherDirtyState {
        self.0.update(input);
        // SAFETY: both types are `repr(transparent)` over `Keccak256`.
        #[allow(unsafe_code)]
        unsafe {
            &mut *(self as *mut Self as *mut Sha3HasherDirtyState)
        }
    }
}

impl KeccakReusableHasherDirtyState<Sha3Hasher> for Sha3HasherDirtyState {
    fn update(&mut self, input: &[u8]) {
        self.0.update(input);
    }

    fn finalize_reset_into<const N: usize>(
        &mut self,
        destination: &mut [u8; N],
    ) -> &mut Sha3Hasher {
        truncate_into(&mut self.0, destination);
        // SAFETY: both types are `repr(transparent)` over `Keccak256`.
        #[allow(unsafe_code)]
        unsafe {
            &mut *(self as *mut Self as *mut Sha3Hasher)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EMPTY: [u8; 32] = [
        0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03,
        0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85,
        0xa4, 0x70,
    ];

    #[test]
    fn hasher_variants_agree() {
        let mut hasher = Sha3Keccak::new_hasher();
        let (_, empty) = hasher.digest::<32>(&[]);
        assert_eq!(empty, EMPTY);

        let (_, by_value) = hasher.digest::<20>(b"leanSPHINCS");
        let mut one_shot = [0u8; 20];
        hasher
            .digest_into(b"leanSPHINCS", &mut one_shot)
            .ensure_clean();
        let mut gradual = [0u8; 20];
        let state = hasher.update(b"lean");
        state.update(b"SPHINCS");
        state.finalize_reset_into(&mut gradual).ensure_clean();
        assert_eq!(one_shot, by_value);
        assert_eq!(gradual, by_value);

        let (_, full) = hasher.digest::<32>(b"leanSPHINCS");
        assert_eq!(by_value, full[..20]);
    }

    #[test]
    fn transcript_variants_agree() {
        let mut transcript = Sha3Keccak::new_transcript();
        assert_eq!(transcript.finalize_reset::<32>(), EMPTY);

        transcript.absorb(b"lean");
        transcript.absorb(b"SPHINCS");
        let by_value = transcript.finalize_reset::<18>();
        transcript.absorb(b"leanSPHINCS");
        let mut into = [0u8; 18];
        transcript.finalize_reset_into(&mut into);
        assert_eq!(into, by_value);

        let (_, hashed) = Sha3Keccak::new_hasher().digest::<18>(b"leanSPHINCS");
        assert_eq!(by_value, hashed);
    }
}
