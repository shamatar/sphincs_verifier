use core::marker::PhantomData;

use crate::bits::read_bits_be;
use crate::fors::Fors;
use crate::hypertree::{self, Hypertree};
use crate::keccak::{KeccakReusableHasher, KeccakReusableHasherDirtyState};
use crate::public_key::PublicKey;
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::{KeccakTweakableHash, TweakableHash};

pub const MESSAGE_BYTES: usize = 32;
pub type Message = [u8; MESSAGE_BYTES];

/// `H_msg` together with the split of its output into the indexes it selects.
pub trait MessageDigest: 'static + Send + Sync + Copy + core::fmt::Debug {
    type Hash: TweakableHash;
    type Fors: Fors<Hash = Self::Hash>;
    type Hypertree: Hypertree<Hash = Self::Hash>;
    type Randomizer;
    type Digest;

    const RANDOMIZER_BYTES: usize;

    fn read_randomizer<R: SignatureReader>(reader: &mut R) -> Option<Self::Randomizer>;

    fn hash_message<H: KeccakReusableHasher>(
        randomizer: &Self::Randomizer,
        public_key: &PublicKey<Self::Hash>,
        message: &Message,
        hasher: &mut H,
    ) -> Self::Digest;

    /// Leaf opened in the given FORS tree, below `2^HEIGHT`.
    fn fors_leaf_index(digest: &Self::Digest, tree: u32) -> u32;

    /// Bottom leaf of the hypertree, counted across all the bottom trees.
    fn hypertree_leaf_index(digest: &Self::Digest) -> u64;
}

const KECCAK256_BYTES: usize = 32;
const MAX_DIGEST_BYTES: usize = 2 * KECCAK256_BYTES;

/// `Keccak256(R || PK.seed || PK.root || message || block counter)` in counter mode,
/// split as in FIPS 205: byte aligned FORS indexes, then tree index, then leaf index.
#[derive(Clone, Copy, Debug)]
pub struct KeccakMessageDigest<const N: usize, F, T>(PhantomData<(F, T)>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Randomizer<const N: usize>([u8; N]);

#[derive(Clone, Copy, Debug)]
pub struct Digest([u8; MAX_DIGEST_BYTES]);

impl<const N: usize, F: Fors, T: Hypertree> KeccakMessageDigest<N, F, T> {
    const FORS_BITS: usize = F::TREES as usize * F::HEIGHT as usize;
    const LEAF_BITS: usize = T::LAYER_HEIGHTS[0] as usize;
    const TREE_BITS: usize = hypertree::total_height::<T>() as usize - Self::LEAF_BITS;

    const FORS_BYTES: usize = Self::FORS_BITS.div_ceil(8);
    const TREE_BYTES: usize = Self::TREE_BITS.div_ceil(8);
    const LEAF_BYTES: usize = Self::LEAF_BITS.div_ceil(8);

    const DIGEST_BYTES: usize = {
        let total = Self::FORS_BYTES + Self::TREE_BYTES + Self::LEAF_BYTES;
        assert!(total <= MAX_DIGEST_BYTES);
        assert!(F::HEIGHT <= u32::BITS);
        assert!(hypertree::total_height::<T>() <= u64::BITS);
        total
    };
}

impl<const N: usize, F, T> MessageDigest for KeccakMessageDigest<N, F, T>
where
    F: Fors<Hash = KeccakTweakableHash<N>>,
    T: Hypertree<Hash = KeccakTweakableHash<N>>,
{
    type Hash = KeccakTweakableHash<N>;
    type Fors = F;
    type Hypertree = T;
    type Randomizer = Randomizer<N>;
    type Digest = Digest;

    const RANDOMIZER_BYTES: usize = N;

    fn read_randomizer<R: SignatureReader>(reader: &mut R) -> Option<Self::Randomizer> {
        let mut randomizer = Randomizer([0u8; N]);
        reader.read_into(&mut randomizer.0)?;
        Some(randomizer)
    }

    fn hash_message<H: KeccakReusableHasher>(
        randomizer: &Self::Randomizer,
        public_key: &PublicKey<Self::Hash>,
        message: &Message,
        hasher: &mut H,
    ) -> Self::Digest {
        let mut digest = [0u8; MAX_DIGEST_BYTES];
        let (blocks, _) = digest.as_chunks_mut::<KECCAK256_BYTES>();
        let block_count = Self::DIGEST_BYTES.div_ceil(KECCAK256_BYTES);
        for (counter, block) in (0u32..).zip(blocks.iter_mut().take(block_count)) {
            let state = hasher.update(&randomizer.0);
            state.update(public_key.seed.as_bytes());
            state.update(public_key.root.as_bytes());
            state.update(message);
            state.update(&counter.to_be_bytes());
            state.finalize_reset_into(block);
        }
        Digest(digest)
    }

    fn fors_leaf_index(digest: &Self::Digest, tree: u32) -> u32 {
        assert!(tree < F::TREES);
        let bit_offset = tree as usize * F::HEIGHT as usize;
        read_bits_be(&digest.0[..Self::FORS_BYTES], bit_offset, F::HEIGHT) as u32
    }

    fn hypertree_leaf_index(digest: &Self::Digest) -> u64 {
        // Each index is the low bits of a big endian integer of whole bytes.
        let tree_end = 8 * (Self::FORS_BYTES + Self::TREE_BYTES);
        let leaf_end = 8 * Self::DIGEST_BYTES;
        let tree = read_bits_be(
            &digest.0,
            tree_end - Self::TREE_BITS,
            Self::TREE_BITS as u32,
        );
        let leaf = read_bits_be(
            &digest.0,
            leaf_end - Self::LEAF_BITS,
            Self::LEAF_BITS as u32,
        );
        (tree << Self::LEAF_BITS) | leaf
    }
}
