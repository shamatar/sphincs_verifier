pub fn verify_ethereum<H: keccak::KeccakReusableHasher, T: keccak::KeccakTranscript>(
    pk: &PublicKey<<params::LeanSphincs as SphincsParameters>::Hash>,
    message: &[u8; 36],
    signature: &[u8],
    hasher: &mut H,
    transcript: &mut T,
) -> Result<(), VerificationError> {
    verify_slice::<params::LeanSphincs, H, T>(pk, message, signature, hasher, transcript)
}
