use core::marker::PhantomData;

use crate::bits::read_bits_be;
use crate::fors::Fors;
use crate::hypertree::{self, Hypertree};
use crate::keccak::{KeccakReusableHasher, KeccakReusableHasherDirtyState};
use crate::public_key::PublicKey;
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::{KeccakTweakableHash, Node, PublicSeed, TweakableHash};

pub const MESSAGE_BYTES: usize = 32;
/// Message of [`KeccakMessageDigest`].
pub type Message = [u8; MESSAGE_BYTES];

/// `H_msg` together with the split of its output into the indexes it selects.
pub trait MessageDigest: 'static + Send + Sync + Copy + core::fmt::Debug {
    type Hash: TweakableHash;
    type Fors: Fors<Hash = Self::Hash>;
    type Hypertree: Hypertree<Hash = Self::Hash>;
    type Message;
    type Randomizer;
    type Digest;

    const RANDOMIZER_BYTES: usize;

    fn read_randomizer<R: SignatureReader>(reader: &mut R) -> Option<Self::Randomizer>;

    fn hash_message<H: KeccakReusableHasher>(
        randomizer: &Self::Randomizer,
        public_key: &PublicKey<Self::Hash>,
        message: &Self::Message,
        hasher: &mut H,
    ) -> Self::Digest;

    /// Leaf opened in the given FORS tree, below `2^HEIGHT`.
    fn fors_leaf_index(digest: &Self::Digest, tree: u32) -> u32;

    /// Bottom leaf of the hypertree, counted across all the bottom trees.
    fn hypertree_leaf_index(digest: &Self::Digest) -> u64;
}

const KECCAK256_BYTES: usize = 32;
const MAX_DIGEST_BYTES: usize = 2 * KECCAK256_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Randomizer<const N: usize>([u8; N]);

impl<const N: usize> Randomizer<N> {
    fn read<R: SignatureReader>(reader: &mut R) -> Option<Self> {
        let mut randomizer = Self([0u8; N]);
        reader.read_into(&mut randomizer.0)?;
        Some(randomizer)
    }
}

/// Split of a digest as in FIPS 205: byte aligned FORS indexes, then tree index, then leaf index.
struct DigestSplit<F, T>(PhantomData<(F, T)>);

impl<F: Fors, T: Hypertree> DigestSplit<F, T> {
    const FORS_BITS: usize = F::TREES as usize * F::HEIGHT as usize;
    const LEAF_BITS: usize = T::LAYER_HEIGHTS[0] as usize;
    const TREE_BITS: usize = hypertree::total_height::<T>() as usize - Self::LEAF_BITS;

    const FORS_BYTES: usize = Self::FORS_BITS.div_ceil(8);
    const TREE_BYTES: usize = Self::TREE_BITS.div_ceil(8);
    const LEAF_BYTES: usize = Self::LEAF_BITS.div_ceil(8);

    const DIGEST_BYTES: usize = {
        assert!(F::HEIGHT <= u32::BITS);
        assert!(hypertree::total_height::<T>() <= u64::BITS);
        Self::FORS_BYTES + Self::TREE_BYTES + Self::LEAF_BYTES
    };

    fn fors_leaf_index(digest: &[u8], tree: u32) -> u32 {
        // Both hold for the callers in this crate: digests have a fixed size that is checked
        // against `DIGEST_BYTES` at compile time, and FORS walks the trees `0..TREES`.
        debug_assert!(digest.len() >= Self::DIGEST_BYTES);
        debug_assert!(tree < F::TREES);
        let bit_offset = tree as usize * F::HEIGHT as usize;
        read_bits_be(&digest[..Self::FORS_BYTES], bit_offset, F::HEIGHT) as u32
    }

    fn hypertree_leaf_index(digest: &[u8]) -> u64 {
        // Holds for the digests of this crate, see `fors_leaf_index`.
        debug_assert!(digest.len() >= Self::DIGEST_BYTES);
        // Each index is the low bits of a big endian integer of whole bytes.
        let tree_end = 8 * (Self::FORS_BYTES + Self::TREE_BYTES);
        let leaf_end = 8 * Self::DIGEST_BYTES;
        let tree = read_bits_be(digest, tree_end - Self::TREE_BITS, Self::TREE_BITS as u32);
        let leaf = read_bits_be(digest, leaf_end - Self::LEAF_BITS, Self::LEAF_BITS as u32);
        (tree << Self::LEAF_BITS) | leaf
    }
}

/// `Keccak256(R || PK.seed || PK.root || message || block counter)` in counter mode,
/// split as in FIPS 205.
#[derive(Clone, Copy, Debug)]
pub struct KeccakMessageDigest<const N: usize, F, T>(PhantomData<(F, T)>);

#[derive(Clone, Copy, Debug)]
pub struct Digest([u8; MAX_DIGEST_BYTES]);

impl<const N: usize, F: Fors, T: Hypertree> KeccakMessageDigest<N, F, T> {
    const BLOCKS: usize = {
        assert!(DigestSplit::<F, T>::DIGEST_BYTES <= MAX_DIGEST_BYTES);
        DigestSplit::<F, T>::DIGEST_BYTES.div_ceil(KECCAK256_BYTES)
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
    type Message = Message;
    type Randomizer = Randomizer<N>;
    type Digest = Digest;

    const RANDOMIZER_BYTES: usize = N;

    fn read_randomizer<R: SignatureReader>(reader: &mut R) -> Option<Self::Randomizer> {
        Randomizer::read(reader)
    }

    fn hash_message<H: KeccakReusableHasher>(
        randomizer: &Self::Randomizer,
        public_key: &PublicKey<Self::Hash>,
        message: &Self::Message,
        hasher: &mut H,
    ) -> Self::Digest {
        let mut digest = [0u8; MAX_DIGEST_BYTES];
        let (blocks, _) = digest.as_chunks_mut::<KECCAK256_BYTES>();
        for (counter, block) in (0u32..).zip(blocks.iter_mut().take(Self::BLOCKS)) {
            let state = hasher.update(&randomizer.0);
            state.update(public_key.seed.as_bytes());
            state.update(public_key.root.as_bytes());
            state.update(message);
            state.update(&counter.to_be_bytes());
            H::ensure_clean(state.finalize_reset_into(block));
        }
        Digest(digest)
    }

    fn fors_leaf_index(digest: &Self::Digest, tree: u32) -> u32 {
        DigestSplit::<F, T>::fors_leaf_index(&digest.0, tree)
    }

    fn hypertree_leaf_index(digest: &Self::Digest) -> u64 {
        DigestSplit::<F, T>::hypertree_leaf_index(&digest.0)
    }
}

/// Context string that separates a parameter set from any other use of its hash.
pub trait MessageContext: 'static + Send + Sync + Copy + core::fmt::Debug {
    /// At most 255 bytes.
    const CONTEXT: &'static [u8];
}

/// `Keccak256(R || PK.seed || PK.root || 0x00 || len(context) || context || message)`
/// over a message of `M` bytes: the framing of FIPS 205 under the context of `C`.
/// A single block, split as in FIPS 205.
#[derive(Clone, Copy, Debug)]
pub struct FramedKeccakMessageDigest<const N: usize, const M: usize, F, T, C>(
    PhantomData<(F, T, C)>,
);

#[derive(Clone, Copy, Debug)]
pub struct FramedDigest([u8; KECCAK256_BYTES]);

impl<const N: usize, const M: usize, F, T, C> FramedKeccakMessageDigest<N, M, F, T, C>
where
    F: Fors,
    T: Hypertree,
    C: MessageContext,
{
    const FRAME: [u8; 2] = {
        assert!(DigestSplit::<F, T>::DIGEST_BYTES <= KECCAK256_BYTES);
        assert!(C::CONTEXT.len() <= u8::MAX as usize);
        [0, C::CONTEXT.len() as u8]
    };
}

impl<const N: usize, const M: usize, F, T, C> MessageDigest
    for FramedKeccakMessageDigest<N, M, F, T, C>
where
    F: Fors,
    F::Hash: TweakableHash<PublicSeed = PublicSeed<N>, Node = Node<N>>,
    T: Hypertree<Hash = F::Hash>,
    C: MessageContext,
{
    type Hash = F::Hash;
    type Fors = F;
    type Hypertree = T;
    type Message = [u8; M];
    type Randomizer = Randomizer<N>;
    type Digest = FramedDigest;

    const RANDOMIZER_BYTES: usize = N;

    fn read_randomizer<R: SignatureReader>(reader: &mut R) -> Option<Self::Randomizer> {
        Randomizer::read(reader)
    }

    fn hash_message<H: KeccakReusableHasher>(
        randomizer: &Self::Randomizer,
        public_key: &PublicKey<Self::Hash>,
        message: &Self::Message,
        hasher: &mut H,
    ) -> Self::Digest {
        let mut digest = FramedDigest([0u8; KECCAK256_BYTES]);
        let state = hasher.update(&randomizer.0);
        state.update(public_key.seed.as_bytes());
        state.update(public_key.root.as_bytes());
        state.update(&Self::FRAME);
        state.update(C::CONTEXT);
        state.update(message);
        H::ensure_clean(state.finalize_reset_into(&mut digest.0));
        digest
    }

    fn fors_leaf_index(digest: &Self::Digest, tree: u32) -> u32 {
        DigestSplit::<F, T>::fors_leaf_index(&digest.0, tree)
    }

    fn hypertree_leaf_index(digest: &Self::Digest) -> u64 {
        DigestSplit::<F, T>::hypertree_leaf_index(&digest.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{LeanSphincs, LeanSphincsEthLib};
    use crate::wots::WotsPlusC;

    type Hash = KeccakTweakableHash<16>;

    macro_rules! shapes {
        ($($name:ident: fors $trees:literal x $height:literal, layers $layers:expr;)+) => {
            $(
                #[derive(Clone, Copy, Debug)]
                struct $name;

                impl WotsPlusC for $name {
                    type Hash = Hash;

                    const CHAINS: u32 = 1;
                    const CHAIN_LENGTH: u32 = 2;
                    const TARGET_SUM: u32 = 0;
                }

                impl Fors for $name {
                    type Hash = Hash;

                    const TREES: u32 = $trees;
                    const HEIGHT: u32 = $height;
                }

                impl Hypertree for $name {
                    type Hash = Hash;
                    type Wots = Self;

                    const LAYER_HEIGHTS: &'static [u32] = &$layers;
                }
            )+
        };
    }

    shapes! {
        Smallest: fors 1 x 1, layers [1];
        TallestForsTree: fors 1 x 31, layers [32];
        WidestForsIndex: fors 2 x 31, layers [32, 32];
        Unaligned: fors 33 x 7, layers [3, 32, 29];
        ManyTrees: fors 255 x 1, layers [1; 64];
        WideFors: fors 13 x 28, layers [27];
        FullDigest: fors 62 x 8, layers [1, 7];
    }

    type Pattern = [u8; MAX_DIGEST_BYTES];

    fn for_each_pattern(mut check: impl FnMut(&Pattern)) {
        check(&[0x00; MAX_DIGEST_BYTES]);
        check(&[0xff; MAX_DIGEST_BYTES]);
        for bit in 0..8 * MAX_DIGEST_BYTES {
            let mut set = [0x00; MAX_DIGEST_BYTES];
            set[bit / 8] |= 0x80 >> (bit % 8);
            check(&set);
            let mut cleared = [0xff; MAX_DIGEST_BYTES];
            cleared[bit / 8] &= !(0x80 >> (bit % 8));
            check(&cleared);
        }
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..2000 {
            let mut random = [0u8; MAX_DIGEST_BYTES];
            for byte in random.iter_mut() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                *byte = state as u8;
            }
            check(&random);
        }
    }

    fn below(value: u64, bits: u32) -> bool {
        value.checked_shr(bits).unwrap_or(0) == 0
    }

    fn indexes_stay_in_range<S: Fors + Hypertree>() {
        // Only shapes that the verifier accepts at compile time.
        let () = crate::fors::Parameters::<S>::ARE_VALID;
        let () = crate::hypertree::Parameters::<S>::ARE_VALID;
        assert!(DigestSplit::<S, S>::DIGEST_BYTES <= MAX_DIGEST_BYTES);
        let total_height = hypertree::total_height::<S>();
        let top = S::LAYER_HEIGHTS.len() - 1;

        for_each_pattern(|digest| {
            for tree in 0..S::TREES {
                let leaf = DigestSplit::<S, S>::fors_leaf_index(digest, tree);
                assert!(below(leaf.into(), S::HEIGHT));
                // The index across all the trees fits its address field.
                assert!((u64::from(tree) << S::HEIGHT) | u64::from(leaf) <= u32::MAX.into());
            }

            let leaf_index = DigestSplit::<S, S>::hypertree_leaf_index(digest);
            assert!(below(leaf_index, total_height));
            for (layer, &height) in S::LAYER_HEIGHTS.iter().enumerate() {
                assert!(below(S::position(leaf_index, layer).leaf.into(), height));
            }
            assert_eq!(S::position(leaf_index, top).tree, 0);
        });

        // The ranges are exact: a digest of ones reaches the last leaf of each of them.
        let ones = [0xff; MAX_DIGEST_BYTES];
        for tree in 0..S::TREES {
            let leaf = DigestSplit::<S, S>::fors_leaf_index(&ones, tree);
            assert_eq!(u64::from(leaf) + 1, 1 << S::HEIGHT);
        }
        assert_eq!(
            DigestSplit::<S, S>::hypertree_leaf_index(&ones),
            u64::MAX >> (u64::BITS - total_height)
        );
    }

    #[test]
    fn indexes_stay_in_range_for_every_shape() {
        indexes_stay_in_range::<LeanSphincs>();
        indexes_stay_in_range::<LeanSphincsEthLib>();
        indexes_stay_in_range::<Smallest>();
        indexes_stay_in_range::<TallestForsTree>();
        indexes_stay_in_range::<WidestForsIndex>();
        indexes_stay_in_range::<Unaligned>();
        indexes_stay_in_range::<ManyTrees>();
        indexes_stay_in_range::<WideFors>();
        indexes_stay_in_range::<FullDigest>();
    }
}
