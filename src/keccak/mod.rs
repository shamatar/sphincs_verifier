#[cfg(feature = "sha3")]
pub mod sha3_backend;

/// Marker trait (there is no point for implementation of it to be not-ZST),
/// that allows to declare two types: one for a transcript, another one for stateless
/// hashing. Keeping hasher's state outside of any frame is good as it's large,
/// and re-creation is a huge memzero. We also force it to be passed by-pointer everywhere
pub trait KeccakImplementation: 'static + Send + Sync + Clone + core::fmt::Debug {
    type KeccakTranscript: KeccakTranscript;
    type KeccakReusableHasher: KeccakReusableHasher;

    fn new_transcript() -> Self::KeccakTranscript;
    fn new_hasher() -> Self::KeccakReusableHasher;
}

/// Long-running absorption that stays open while the reusable hasher keeps
/// producing the values to absorb.
pub trait KeccakTranscript: 'static + Sized + Send + Sync + core::fmt::Debug {
    fn absorb(&mut self, input: &[u8]);
    // Potentially truncating finalization, implementations should use const assert on 0 < N <= 32
    fn finalize_reset_into<const N: usize>(&mut self, destination: &mut [u8; N]);
    fn finalize_reset<const N: usize>(&mut self) -> [u8; N] {
        const { assert!(N > 0) };
        const { assert!(N <= 32) };

        let mut output = [0u8; N];
        self.finalize_reset_into(&mut output);
        output
    }
}

/// Even though we do call it "stateless", we allow gradual updates
pub trait KeccakReusableHasher: 'static + Sized + Send + Sync + core::fmt::Debug {
    type KeccakReusableHasherDirtyState: KeccakReusableHasherDirtyState<CleanState = Self>;

    fn update(&mut self, input: &[u8]) -> &mut Self::KeccakReusableHasherDirtyState;
    fn digest<const N: usize>(&mut self, input: &[u8]) -> (&mut Self, [u8; N]) {
        const { assert!(N > 0) };
        const { assert!(N <= 32) };

        let state = self.update(input);
        state.finalize_reset::<N>()
    }
    fn digest_into<const N: usize>(
        &mut self,
        input: &[u8],
        destination: &mut [u8; N],
    ) -> &mut Self {
        const { assert!(N > 0) };
        const { assert!(N <= 32) };

        let state = self.update(input);
        state.finalize_reset_into(destination)
    }
}

pub trait KeccakReusableHasherDirtyState: 'static + Sized + Send + Sync + core::fmt::Debug {
    type CleanState: KeccakReusableHasher;
    fn update(&mut self, input: &[u8]);
    // Potentially truncating finalization, implementations should use const assert on 0 < N <= 32
    fn finalize_reset_into<const N: usize>(
        &mut self,
        destination: &mut [u8; N],
    ) -> &mut Self::CleanState;
    fn finalize_reset<const N: usize>(&mut self) -> (&mut Self::CleanState, [u8; N]) {
        const { assert!(N > 0) };
        const { assert!(N <= 32) };

        let mut output = [0u8; N];
        let clean = self.finalize_reset_into(&mut output);
        (clean, output)
    }
}
