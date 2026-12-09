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

struct Parameters<F>(PhantomData<F>);

impl<F: Fors> Parameters<F> {
    const ARE_VALID: () = {
        assert!(F::TREES > 0);
        assert!(F::HEIGHT > 0);
        // Node indexes count across all the trees.
        assert!(F::HEIGHT < u32::BITS);
        assert!((F::TREES as u64) << F::HEIGHT <= 1 << u32::BITS);
    };
}

/// Reads `secret value || authentication path` per tree and recomputes the public key.
/// `leaf_index(tree)` is the leaf opened in the given tree.
pub fn recover_public_key<F, R, H, T>(
    public_seed: &<F::Hash as TweakableHash>::PublicSeed,
    key_pair: Address<ForsKeyPair>,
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

    let mut roots =
        NodeSequenceHash::<F::Hash, T>::begin(public_seed, &key_pair.roots(), F::TREES, transcript);
    let mut secret = <F::Hash as TweakableHash>::Node::default();
    for tree in 0..F::TREES {
        let leaf_index = leaf_index(tree);
        assert!(leaf_index >> F::HEIGHT == 0);
        let leaf_index = (tree << F::HEIGHT) | leaf_index;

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
    Ok(roots.finish())
}
