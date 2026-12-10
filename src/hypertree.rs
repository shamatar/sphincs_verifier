use core::marker::PhantomData;

use crate::address::{Address, AddressLayout};
use crate::error::VerificationError;
use crate::keccak::{KeccakReusableHasher, KeccakTranscript};
use crate::merkle;
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::TweakableHash;
use crate::wots::{self, WotsPlusC};

/// A leaf of one of the trees of a layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreePosition {
    pub tree: u64,
    pub leaf: u32,
}

pub trait Hypertree: 'static + Send + Sync + Copy + core::fmt::Debug {
    type Hash: TweakableHash;
    type Wots: WotsPlusC<Hash = Self::Hash>;

    /// Bottom layer first.
    const LAYER_HEIGHTS: &'static [u32];

    /// Position, within `layer`, on the path from the given bottom leaf to the root.
    fn position(leaf_index: u64, layer: usize) -> TreePosition {
        position_in_layers(Self::LAYER_HEIGHTS, leaf_index, layer)
    }
}

fn position_in_layers(heights: &[u32], leaf_index: u64, layer: usize) -> TreePosition {
    let mut tree = leaf_index;
    let mut leaf = 0;
    #[expect(
        clippy::needless_range_loop,
        reason = "keep checked indexing in the Aeneas model"
    )]
    for level in 0..=layer {
        let height = heights[level];
        leaf = (tree & ((1 << height) - 1)) as u32;
        tree >>= height;
    }
    TreePosition { tree, leaf }
}

pub const fn total_height<T: Hypertree>() -> u32 {
    let mut total = 0;
    let mut layer = 0;
    while layer < T::LAYER_HEIGHTS.len() {
        total += T::LAYER_HEIGHTS[layer];
        layer += 1;
    }
    total
}

pub const fn signature_bytes<T: Hypertree>() -> usize {
    T::LAYER_HEIGHTS.len() * wots::signature_bytes::<T::Wots>()
        + total_height::<T>() as usize * <T::Hash as TweakableHash>::NODE_BYTES
}

pub(crate) struct Parameters<T>(PhantomData<T>);

impl<T: Hypertree> Parameters<T> {
    pub(crate) const ARE_VALID: () = {
        assert!(!T::LAYER_HEIGHTS.is_empty());
        assert!(T::LAYER_HEIGHTS.len() <= u32::MAX as usize);
        // Every layer number has to fit the layer field of the address.
        let layer_field = <<T::Hash as TweakableHash>::AddressLayout as AddressLayout>::LAYER;
        let layer_bytes = layer_field.end - layer_field.start;
        assert!(layer_bytes >= 4 || T::LAYER_HEIGHTS.len() <= 1 << (8 * layer_bytes));
        let mut layer = 0;
        while layer < T::LAYER_HEIGHTS.len() {
            assert!(T::LAYER_HEIGHTS[layer] > 0);
            assert!(T::LAYER_HEIGHTS[layer] <= u32::BITS);
            layer += 1;
        }
        assert!(total_height::<T>() <= u64::BITS);
    };
}

/// Reads `WOTS+C signature || authentication path` per layer and recomputes the root
/// above the given bottom leaf, whose WOTS+C key signs `message`.
pub(crate) fn recover_root<T, R, H, K>(
    public_seed: &<T::Hash as TweakableHash>::PublicSeed,
    leaf_index: u64,
    message: <T::Hash as TweakableHash>::Node,
    reader: &mut R,
    hasher: &mut H,
    transcript: &mut K,
) -> Result<<T::Hash as TweakableHash>::Node, VerificationError>
where
    T: Hypertree,
    R: SignatureReader,
    H: KeccakReusableHasher,
    K: KeccakTranscript,
{
    let () = Parameters::<T>::ARE_VALID;
    // Holds for the digests of this crate, where the index is a field of as many bits
    // as the hypertree is high.
    debug_assert!(leaf_index.checked_shr(total_height::<T>()).unwrap_or(0) == 0);

    recover_layers::<T::Wots, _, _, _>(
        public_seed,
        message,
        T::LAYER_HEIGHTS,
        |layer| T::position(leaf_index, layer),
        reader,
        hasher,
        transcript,
    )
}

fn recover_layers<W, R, H, K>(
    public_seed: &<W::Hash as TweakableHash>::PublicSeed,
    message: <W::Hash as TweakableHash>::Node,
    heights: &[u32],
    position_at: impl Fn(usize) -> TreePosition,
    reader: &mut R,
    hasher: &mut H,
    transcript: &mut K,
) -> Result<<W::Hash as TweakableHash>::Node, VerificationError>
where
    W: WotsPlusC,
    R: SignatureReader,
    H: KeccakReusableHasher,
    K: KeccakTranscript,
{
    let mut node = message;
    for (layer, &height) in heights.iter().enumerate() {
        let position = position_at(layer);
        let tree = Address::new().layer(layer as u32).tree(position.tree);

        let leaf = wots::recover_public_key::<W, _, _, _>(
            public_seed,
            tree.wots_key_pair(position.leaf),
            &node,
            reader,
            hasher,
            transcript,
        )?;
        node = merkle::recover_root::<W::Hash, _, _, _>(
            public_seed,
            |height, index| tree.hypertree_node(height, index),
            height,
            position.leaf,
            leaf,
            reader,
            hasher,
        )?;
    }
    Ok(node)
}
