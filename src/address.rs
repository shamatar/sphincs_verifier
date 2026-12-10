//! Hash address of FIPS 205, with the fields
//! `layer || tree || type || key pair || chain or height || step or index`
//! placed by an [`AddressLayout`].
//!
//! Fields can only be assigned in that order, and only a complete address exposes its bytes.
//! Addresses are built by this crate only.

use core::marker::PhantomData;
use core::ops::Range;

pub const ADDRESS_BYTES: usize = 32;
pub const COMPRESSED_ADDRESS_BYTES: usize = 22;

const TYPE_WOTS_CHAIN: u32 = 0;
const TYPE_WOTS_PUBLIC_KEY: u32 = 1;
const TYPE_HYPERTREE: u32 = 2;
const TYPE_FORS_TREE: u32 = 3;
const TYPE_FORS_ROOTS: u32 = 4;
const TYPE_WOTS_ENCODING: u32 = 7;
const TYPE_MAX: u32 = TYPE_WOTS_ENCODING;

/// Storage for the byte encoding of an address.
pub trait AddressBytes:
    'static + Send + Sync + Copy + Eq + core::fmt::Debug + AsRef<[u8]> + AsMut<[u8]>
{
}

impl<T> AddressBytes for T where
    T: 'static + Send + Sync + Copy + Eq + core::fmt::Debug + AsRef<[u8]> + AsMut<[u8]>
{
}

/// Bytes of an address and the place of every field in them. Fields are big endian.
/// Sealed: [`FullAddress`] and [`CompressedAddress`] are the only layouts.
pub trait AddressLayout:
    sealed::Sealed + 'static + Send + Sync + Copy + Eq + core::fmt::Debug
{
    type Bytes: AddressBytes;

    const BLANK: Self::Bytes;

    const LAYER: Range<usize>;
    const TREE: Range<usize>;
    const TYPE: Range<usize>;
    const KEY_PAIR: Range<usize>;
    const CHAIN_OR_HEIGHT: Range<usize>;
    const STEP_OR_INDEX: Range<usize>;
}

/// FIPS 205 `ADRS`:
/// `layer (4) || tree (12) || type (4) || key pair (4) || chain or height (4) || step or index (4)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FullAddress;

/// FIPS 205 `ADRSc`:
/// `layer (1) || tree (8) || type (1) || key pair (4) || chain or height (4) || step or index (4)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompressedAddress;

impl sealed::Sealed for FullAddress {}

impl AddressLayout for FullAddress {
    type Bytes = [u8; ADDRESS_BYTES];

    const BLANK: Self::Bytes = [0u8; ADDRESS_BYTES];

    const LAYER: Range<usize> = 0..4;
    const TREE: Range<usize> = 4..16;
    const TYPE: Range<usize> = 16..20;
    const KEY_PAIR: Range<usize> = 20..24;
    const CHAIN_OR_HEIGHT: Range<usize> = 24..28;
    const STEP_OR_INDEX: Range<usize> = 28..32;
}

impl sealed::Sealed for CompressedAddress {}

impl AddressLayout for CompressedAddress {
    type Bytes = [u8; COMPRESSED_ADDRESS_BYTES];

    const BLANK: Self::Bytes = [0u8; COMPRESSED_ADDRESS_BYTES];

    const LAYER: Range<usize> = 0..1;
    const TREE: Range<usize> = 1..9;
    const TYPE: Range<usize> = 9..10;
    const KEY_PAIR: Range<usize> = 10..14;
    const CHAIN_OR_HEIGHT: Range<usize> = 14..18;
    const STEP_OR_INDEX: Range<usize> = 18..22;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address<State, L: AddressLayout = FullAddress> {
    bytes: L::Bytes,
    _state: PhantomData<State>,
}

macro_rules! states {
    ($($(#[$attribute:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$attribute])*
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub struct $name;
        )+
    };
}

states! {
    Blank,
    LayerSet,
    TreeSet,
    WotsKeyPair,
    ForsKeyPair,
    WotsChainStep,
    WotsPublicKey,
    WotsEncoding,
    HypertreeNode,
    ForsLeaf,
    ForsNode,
    ForsRoots,
}

mod sealed {
    pub trait Sealed {}
}

/// Complete address, usable as a tweak.
pub trait Tweak: sealed::Sealed + 'static + Send + Sync + Copy + core::fmt::Debug {}

/// Tweak of a hash over one node.
pub trait SingleNodeTweak: Tweak {}

/// Tweak of a hash over an ordered pair of nodes.
pub trait NodePairTweak: Tweak {}

/// Tweak of a hash over a sequence of nodes.
pub trait NodeSequenceTweak: Tweak {}

macro_rules! tweaks {
    ($($arity:ident: $($state:ident),+;)+) => {
        $($(
            impl sealed::Sealed for $state {}
            impl Tweak for $state {}
            impl $arity for $state {}
        )+)+
    };
}

tweaks! {
    SingleNodeTweak: WotsChainStep, ForsLeaf;
    NodePairTweak: HypertreeNode, ForsNode;
    NodeSequenceTweak: WotsPublicKey, ForsRoots;
}

impl sealed::Sealed for WotsEncoding {}
impl Tweak for WotsEncoding {}

struct Layout<L>(PhantomData<L>);

impl<L: AddressLayout> Layout<L> {
    /// Fields follow one another and hold every value they can be given, except for the
    /// layer: its number is checked by the hypertree.
    const IS_VALID: () = {
        assert!(width(&L::LAYER) >= 1);
        assert!(L::LAYER.end <= L::TREE.start);
        assert!(width(&L::TREE) >= size_of::<u64>());
        assert!(L::TREE.end <= L::TYPE.start);
        assert!(width(&L::TYPE) >= 1);
        assert!(L::TYPE.end <= L::KEY_PAIR.start);
        assert!(width(&L::KEY_PAIR) >= size_of::<u32>());
        assert!(L::KEY_PAIR.end <= L::CHAIN_OR_HEIGHT.start);
        assert!(width(&L::CHAIN_OR_HEIGHT) >= size_of::<u32>());
        assert!(L::CHAIN_OR_HEIGHT.end <= L::STEP_OR_INDEX.start);
        assert!(width(&L::STEP_OR_INDEX) >= size_of::<u32>());
        assert!(L::STEP_OR_INDEX.end <= size_of::<L::Bytes>());
        assert!(TYPE_MAX <= u8::MAX as u32);
    };
}

// The sealed layouts are validated even when no address of that layout is constructed.
const _: () = Layout::<FullAddress>::IS_VALID;
const _: () = Layout::<CompressedAddress>::IS_VALID;

const fn width(field: &Range<usize>) -> usize {
    assert!(field.start <= field.end);
    field.end - field.start
}

fn all_zero(bytes: &[u8]) -> bool {
    bytes.iter().all(|byte| *byte == 0)
}

impl<State, L: AddressLayout> Address<State, L> {
    fn set(mut self, field: Range<usize>, value: impl Into<u64>) -> Self {
        let field = &mut self.bytes.as_mut()[field];
        let value = value.into().to_be_bytes();
        if field.len() >= value.len() {
            let (padding, low) = field.split_at_mut(field.len() - value.len());
            padding.fill(0);
            low.copy_from_slice(&value);
        } else {
            let (high, low) = value.split_at(value.len() - field.len());
            // Holds for the callers in this crate: the layout is checked to hold every value
            // but the layer, and the hypertree checks its layers, both at compile time.
            debug_assert!(all_zero(high));
            field.copy_from_slice(low);
        }
        self
    }

    fn into_state<Next>(self) -> Address<Next, L> {
        Address {
            bytes: self.bytes,
            _state: PhantomData,
        }
    }
}

impl<L: AddressLayout> Address<Blank, L> {
    pub(crate) const fn new() -> Self {
        Self {
            bytes: L::BLANK,
            _state: PhantomData,
        }
    }

    pub(crate) fn layer(self, layer: u32) -> Address<LayerSet, L> {
        self.set(L::LAYER, layer).into_state()
    }
}

impl<L: AddressLayout> Address<LayerSet, L> {
    pub(crate) fn tree(self, tree: u64) -> Address<TreeSet, L> {
        self.set(L::TREE, tree).into_state()
    }
}

impl<L: AddressLayout> Address<TreeSet, L> {
    pub(crate) fn wots_key_pair(self, key_pair: u32) -> Address<WotsKeyPair, L> {
        self.set(L::KEY_PAIR, key_pair).into_state()
    }

    pub(crate) fn fors_key_pair(self, key_pair: u32) -> Address<ForsKeyPair, L> {
        self.set(L::KEY_PAIR, key_pair).into_state()
    }

    pub(crate) fn hypertree_node(self, height: u32, index: u32) -> Address<HypertreeNode, L> {
        // Holds for the caller: `merkle::recover_root` addresses parents only.
        debug_assert!(height > 0);
        self.set(L::TYPE, TYPE_HYPERTREE)
            .set(L::CHAIN_OR_HEIGHT, height)
            .set(L::STEP_OR_INDEX, index)
            .into_state()
    }
}

impl<L: AddressLayout> Address<WotsKeyPair, L> {
    pub(crate) fn encoding(self) -> Address<WotsEncoding, L> {
        self.set(L::TYPE, TYPE_WOTS_ENCODING).into_state()
    }

    pub(crate) fn public_key(self) -> Address<WotsPublicKey, L> {
        self.set(L::TYPE, TYPE_WOTS_PUBLIC_KEY).into_state()
    }

    pub(crate) fn chain_step(self, chain: u32, step: u32) -> Address<WotsChainStep, L> {
        self.set(L::TYPE, TYPE_WOTS_CHAIN)
            .set(L::CHAIN_OR_HEIGHT, chain)
            .set(L::STEP_OR_INDEX, step)
            .into_state()
    }
}

impl<L: AddressLayout> Address<ForsKeyPair, L> {
    pub(crate) fn roots(self) -> Address<ForsRoots, L> {
        self.set(L::TYPE, TYPE_FORS_ROOTS).into_state()
    }

    /// `index` counts leaves across all the trees of the instance.
    pub(crate) fn leaf(self, index: u32) -> Address<ForsLeaf, L> {
        self.set(L::TYPE, TYPE_FORS_TREE)
            .set(L::STEP_OR_INDEX, index)
            .into_state()
    }

    /// `index` counts nodes of this height across all the trees of the instance.
    pub(crate) fn node(self, height: u32, index: u32) -> Address<ForsNode, L> {
        // Holds for the caller: `merkle::recover_root` addresses parents only.
        debug_assert!(height > 0);
        self.set(L::TYPE, TYPE_FORS_TREE)
            .set(L::CHAIN_OR_HEIGHT, height)
            .set(L::STEP_OR_INDEX, index)
            .into_state()
    }
}

impl<State: Tweak, L: AddressLayout> Address<State, L> {
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chain_step<L: AddressLayout>() -> Address<WotsChainStep, L> {
        Address::new()
            .layer(0x01)
            .tree(0x0203_0405_0607_0809)
            .wots_key_pair(0x0a0b_0c0d)
            .chain_step(0x0e0f_1011, 0x1213_1415)
    }

    #[test]
    fn full_layout() {
        let expected = [
            0, 0, 0, 0x01, 0, 0, 0, 0, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0, 0, 0, 0,
            0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15,
        ];
        assert_eq!(chain_step::<FullAddress>().as_bytes(), expected);
    }

    #[test]
    fn compressed_layout() {
        let expected = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
            0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15,
        ];
        assert_eq!(chain_step::<CompressedAddress>().as_bytes(), expected);
    }

    #[test]
    fn types_land_in_their_field() {
        fn encoding<L: AddressLayout>() -> Address<WotsEncoding, L> {
            Address::new().layer(2).tree(0).wots_key_pair(5).encoding()
        }
        assert_eq!(encoding::<FullAddress>().as_bytes()[16..20], [0, 0, 0, 7]);
        assert_eq!(encoding::<CompressedAddress>().as_bytes()[9], 7);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic]
    fn compressed_layout_refuses_a_wide_layer() {
        let _ = Address::<_, CompressedAddress>::new().layer(256);
    }
}
