use core::marker::PhantomData;

use crate::address::{Address, ForsKeyPair};
use crate::error::VerificationError;
use crate::keccak::{KeccakReusableHasher, KeccakTranscript};
use crate::merkle;
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::{NodeSequenceHash, TweakableHash};

pub trait Fors: 'static + Send + Sync + Copy + core::fmt::Debug {
    type Hash: TweakableHash;

    const TREES: u32;
    const HEIGHT: u32;
}

pub const fn signature_bytes<F: Fors>() -> usize {
    F::TREES as usize * (F::HEIGHT as usize + 1) * <F::Hash as TweakableHash>::NODE_BYTES
}

pub(crate) struct Parameters<F>(PhantomData<F>);

impl<F: Fors> Parameters<F> {
    pub(crate) const ARE_VALID: () = {
        assert!(F::TREES > 0);
        assert!(F::HEIGHT > 0);
        // Node indexes count across all the trees.
        assert!(F::HEIGHT < u32::BITS);
        assert!((F::TREES as u64) << F::HEIGHT <= 1 << u32::BITS);
    };
}

/// Reads `secret value || authentication path` per tree and recomputes the public key.
/// `leaf_index(tree)` is the leaf opened in the given tree.
pub(crate) fn recover_public_key<F, R, H, T>(
    public_seed: &<F::Hash as TweakableHash>::PublicSeed,
    key_pair: Address<ForsKeyPair, <F::Hash as TweakableHash>::AddressLayout>,
    leaf_index: impl Fn(u32) -> u32,
    reader: &mut R,
    hasher: &mut H,
    transcript: &mut T,
) -> Result<<F::Hash as TweakableHash>::Node, VerificationError>
where
    F: Fors,
    R: SignatureReader,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    let () = Parameters::<F>::ARE_VALID;
    // Holds for the digests of this crate, where the index is a field of `HEIGHT` bits.
    // Checked before the sequence opens, a panic must not find it open.
    debug_assert!((0..F::TREES).all(|tree| leaf_index(tree) >> F::HEIGHT == 0));

    let mut roots =
        NodeSequenceHash::<F::Hash, T>::begin(public_seed, &key_pair.roots(), F::TREES, transcript);
    let absorbed = absorb_roots::<F, _, _, _>(
        public_seed,
        key_pair,
        leaf_index,
        reader,
        hasher,
        &mut roots,
    );
    match absorbed {
        Ok(()) => Ok(roots.finish()),
        Err(cause) => {
            roots.abandon();
            Err(cause)
        }
    }
}

fn absorb_roots<F, R, H, T>(
    public_seed: &<F::Hash as TweakableHash>::PublicSeed,
    key_pair: Address<ForsKeyPair, <F::Hash as TweakableHash>::AddressLayout>,
    leaf_index: impl Fn(u32) -> u32,
    reader: &mut R,
    hasher: &mut H,
    roots: &mut NodeSequenceHash<'_, F::Hash, T>,
) -> Result<(), VerificationError>
where
    F: Fors,
    R: SignatureReader,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    let mut secret = <F::Hash as TweakableHash>::Node::default();
    for tree in 0..F::TREES {
        let leaf_index = (tree << F::HEIGHT) | leaf_index(tree);

        F::Hash::read_node_into(reader, &mut secret).ok_or(VerificationError::SignatureTooShort)?;
        let leaf = F::Hash::th_single(public_seed, &key_pair.leaf(leaf_index), &secret, hasher);
        let root = merkle::recover_root::<F::Hash, _, _, _>(
            public_seed,
            |height, index| key_pair.node(height, index),
            F::HEIGHT,
            leaf_index,
            leaf,
            reader,
            hasher,
        )?;
        roots.absorb(&root);
    }
    Ok(())
}

#[cfg(all(test, feature = "sha3", debug_assertions))]
mod tests {
    use super::*;
    use crate::keccak::KeccakImplementation;
    use crate::keccak::sha3_backend::Sha3Keccak;
    use crate::params::LeanSphincsEthLib;
    use crate::sig_reader::BasicSignatureReader;

    // A second panic while unwinding would abort instead.
    #[test]
    #[should_panic(expected = "leaf_index(tree) >> F::HEIGHT == 0")]
    fn leaf_index_out_of_range_panics_once() {
        let _ = recover_public_key::<LeanSphincsEthLib, _, _, _>(
            &[0u8; 16].into(),
            Address::new().layer(0).tree(0).fors_key_pair(0),
            |tree| {
                if tree == 3 {
                    1 << LeanSphincsEthLib::HEIGHT
                } else {
                    0
                }
            },
            &mut BasicSignatureReader::new(&[]),
            &mut Sha3Keccak::new_hasher(),
            &mut Sha3Keccak::new_transcript(),
        );
    }
}
