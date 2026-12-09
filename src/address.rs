//! Hash address with the FIPS 205 layout:
//! `layer (4) || tree (12) || type (4) || key pair (4) || chain or height (4) || step or index (4)`.
//!
//! Fields can only be assigned in that order, and only a complete address exposes its bytes.

use core::marker::PhantomData;
use core::ops::Range;

pub const ADDRESS_BYTES: usize = 32;

const LAYER: Range<usize> = 0..4;
const TREE_HIGH: Range<usize> = 4..8;
const TREE_LOW: Range<usize> = 8..16;
const TYPE: Range<usize> = 16..20;
const KEY_PAIR: Range<usize> = 20..24;
const CHAIN_OR_HEIGHT: Range<usize> = 24..28;
const STEP_OR_INDEX: Range<usize> = 28..32;

const TYPE_WOTS_CHAIN: u32 = 0;
const TYPE_WOTS_PUBLIC_KEY: u32 = 1;
const TYPE_HYPERTREE: u32 = 2;
const TYPE_FORS_TREE: u32 = 3;
const TYPE_FORS_ROOTS: u32 = 4;
const TYPE_WOTS_ENCODING: u32 = 7;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address<State> {
    bytes: [u8; ADDRESS_BYTES],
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

impl<State> Address<State> {
    fn set(mut self, field: Range<usize>, value: u32) -> Self {
        self.bytes[field].copy_from_slice(&value.to_be_bytes());
        self
    }

    fn into_state<Next>(self) -> Address<Next> {
        Address {
            bytes: self.bytes,
            _state: PhantomData,
        }
    }
}

impl Address<Blank> {
    pub const fn new() -> Self {
        Self {
            bytes: [0u8; ADDRESS_BYTES],
            _state: PhantomData,
        }
    }

    pub fn layer(self, layer: u32) -> Address<LayerSet> {
        self.set(LAYER, layer).into_state()
    }
}

impl Default for Address<Blank> {
    fn default() -> Self {
        Self::new()
    }
}

impl Address<LayerSet> {
    pub fn tree(mut self, tree: u64) -> Address<TreeSet> {
        self.bytes[TREE_HIGH].fill(0);
        self.bytes[TREE_LOW].copy_from_slice(&tree.to_be_bytes());
        self.into_state()
    }
}

impl Address<TreeSet> {
    pub fn wots_key_pair(self, key_pair: u32) -> Address<WotsKeyPair> {
        self.set(KEY_PAIR, key_pair).into_state()
    }

    pub fn fors_key_pair(self, key_pair: u32) -> Address<ForsKeyPair> {
        self.set(KEY_PAIR, key_pair).into_state()
    }

    pub fn hypertree_node(self, height: u32, index: u32) -> Address<HypertreeNode> {
        assert!(height > 0);
        self.set(TYPE, TYPE_HYPERTREE)
            .set(CHAIN_OR_HEIGHT, height)
            .set(STEP_OR_INDEX, index)
            .into_state()
    }
}

impl Address<WotsKeyPair> {
    pub fn encoding(self) -> Address<WotsEncoding> {
        self.set(TYPE, TYPE_WOTS_ENCODING).into_state()
    }

    pub fn public_key(self) -> Address<WotsPublicKey> {
        self.set(TYPE, TYPE_WOTS_PUBLIC_KEY).into_state()
    }

    pub fn chain_step(self, chain: u32, step: u32) -> Address<WotsChainStep> {
        self.set(TYPE, TYPE_WOTS_CHAIN)
            .set(CHAIN_OR_HEIGHT, chain)
            .set(STEP_OR_INDEX, step)
            .into_state()
    }
}

impl Address<ForsKeyPair> {
    pub fn roots(self) -> Address<ForsRoots> {
        self.set(TYPE, TYPE_FORS_ROOTS).into_state()
    }

    /// `index` counts leaves across all the trees of the instance.
    pub fn leaf(self, index: u32) -> Address<ForsLeaf> {
        self.set(TYPE, TYPE_FORS_TREE)
            .set(STEP_OR_INDEX, index)
            .into_state()
    }

    /// `index` counts nodes of this height across all the trees of the instance.
    pub fn node(self, height: u32, index: u32) -> Address<ForsNode> {
        assert!(height > 0);
        self.set(TYPE, TYPE_FORS_TREE)
            .set(CHAIN_OR_HEIGHT, height)
            .set(STEP_OR_INDEX, index)
            .into_state()
    }
}

impl<State: Tweak> Address<State> {
    pub const fn as_bytes(&self) -> &[u8; ADDRESS_BYTES] {
        &self.bytes
    }
}
