#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationError {
    SignatureTooShort,
    SignatureTooLong,
    WotsTargetSumMismatch,
    RootMismatch,
}

impl core::fmt::Display for VerificationError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let description = match self {
            Self::SignatureTooShort => "signature is too short",
            Self::SignatureTooLong => "signature is too long",
            Self::WotsTargetSumMismatch => "WOTS+C codeword does not have the target sum",
            Self::RootMismatch => "recovered root does not match the public key",
        };
        f.write_str(description)
    }
}

impl core::error::Error for VerificationError {}
