use crate::address::{Address, AddressLayout};
use crate::error::VerificationError;
use crate::fors::{self, Fors};
use crate::hypertree::{self, Hypertree};
use crate::keccak::{KeccakImplementation, KeccakReusableHasher, KeccakTranscript};
use crate::message_digest::MessageDigest;
use crate::public_key::{PackedPublicKey, PackedPublicKeyHash, PublicKey};
use crate::sig_reader::{BasicSignatureReader, SignatureReader};
use crate::tweakable_hash::TweakableHash;

pub trait SphincsParameters: 'static + Send + Sync + Copy + core::fmt::Debug {
    type AddressLayout: AddressLayout;
    type Hash: TweakableHash<AddressLayout = Self::AddressLayout>;
    type Fors: Fors<Hash = Self::Hash>;
    type Hypertree: Hypertree<Hash = Self::Hash>;
    type Message;
    type MessageDigest: MessageDigest<
            Hash = Self::Hash,
            Fors = Self::Fors,
            Hypertree = Self::Hypertree,
            Message = Self::Message,
        >;
}

/// `randomizer || FORS signature || hypertree signature`
pub const fn signature_bytes<P: SphincsParameters>() -> usize {
    <P::MessageDigest as MessageDigest>::RANDOMIZER_BYTES
        + fors::signature_bytes::<P::Fors>()
        + hypertree::signature_bytes::<P::Hypertree>()
}

pub fn verify<P, R, H, T>(
    public_key: &PublicKey<P::Hash>,
    message: &P::Message,
    signature: &mut R,
    hasher: &mut H,
    transcript: &mut T,
) -> Result<(), VerificationError>
where
    P: SphincsParameters,
    R: SignatureReader,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    let randomizer =
        P::MessageDigest::read_randomizer(signature).ok_or(VerificationError::SignatureTooShort)?;
    let digest = P::MessageDigest::hash_message(&randomizer, public_key, message, hasher);

    let leaf_index = P::MessageDigest::hypertree_leaf_index(&digest);
    let bottom = P::Hypertree::position(leaf_index, 0);
    let fors_key_pair = Address::new()
        .layer(0)
        .tree(bottom.tree)
        .fors_key_pair(bottom.leaf);

    let fors_public_key = fors::recover_public_key::<P::Fors, _, _, _>(
        &public_key.seed,
        fors_key_pair,
        |tree| P::MessageDigest::fors_leaf_index(&digest, tree),
        signature,
        hasher,
        transcript,
    )?;
    let root = hypertree::recover_root::<P::Hypertree, _, _, _>(
        &public_key.seed,
        leaf_index,
        fors_public_key,
        signature,
        hasher,
        transcript,
    )?;

    if !signature.is_empty() {
        return Err(VerificationError::SignatureTooLong);
    }
    if root != public_key.root {
        return Err(VerificationError::RootMismatch);
    }
    Ok(())
}

/// [`verify`] over a freshly created hasher and transcript.
pub fn verify_with_keccak<P, K, R>(
    public_key: &PublicKey<P::Hash>,
    message: &P::Message,
    signature: &mut R,
) -> Result<(), VerificationError>
where
    P: SphincsParameters,
    K: KeccakImplementation,
    R: SignatureReader,
{
    let mut hasher = K::new_hasher();
    let mut transcript = K::new_transcript();
    verify::<P, _, _, _>(public_key, message, signature, &mut hasher, &mut transcript)
}

fn check_signature_length(actual: usize, expected: usize) -> Result<(), VerificationError> {
    match actual.cmp(&expected) {
        core::cmp::Ordering::Less => Err(VerificationError::SignatureTooShort),
        core::cmp::Ordering::Equal => Ok(()),
        core::cmp::Ordering::Greater => Err(VerificationError::SignatureTooLong),
    }
}

pub fn verify_slice<P, H, T>(
    public_key: &PublicKey<P::Hash>,
    message: &P::Message,
    signature: &[u8],
    hasher: &mut H,
    transcript: &mut T,
) -> Result<(), VerificationError>
where
    P: SphincsParameters,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    check_signature_length(signature.len(), const { signature_bytes::<P>() })?;
    verify::<P, _, _, _>(
        public_key,
        message,
        &mut BasicSignatureReader::new(signature),
        hasher,
        transcript,
    )
}

/// [`verify_slice`] over a freshly created hasher and transcript.
pub fn verify_slice_with_keccak<P, K>(
    public_key: &PublicKey<P::Hash>,
    message: &P::Message,
    signature: &[u8],
) -> Result<(), VerificationError>
where
    P: SphincsParameters,
    K: KeccakImplementation,
{
    let mut hasher = K::new_hasher();
    let mut transcript = K::new_transcript();
    verify_slice::<P, _, _>(public_key, message, signature, &mut hasher, &mut transcript)
}

/// [`verify_with_keccak`] under a public key given as `seed || root`.
pub fn verify_with_packed_key<P, K, R>(
    public_key: &PackedPublicKey,
    message: &P::Message,
    signature: &mut R,
) -> Result<(), VerificationError>
where
    P: SphincsParameters<Hash = PackedPublicKeyHash>,
    K: KeccakImplementation,
    R: SignatureReader,
{
    verify_with_keccak::<P, K, R>(&public_key.into(), message, signature)
}

/// [`verify_slice_with_keccak`] under a public key given as `seed || root`.
pub fn verify_slice_with_packed_key<P, K>(
    public_key: &PackedPublicKey,
    message: &P::Message,
    signature: &[u8],
) -> Result<(), VerificationError>
where
    P: SphincsParameters<Hash = PackedPublicKeyHash>,
    K: KeccakImplementation,
{
    verify_slice_with_keccak::<P, K>(&public_key.into(), message, signature)
}
