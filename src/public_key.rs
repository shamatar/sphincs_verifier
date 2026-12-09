use crate::address::AddressLayout;
use crate::tweakable_hash::{KeccakTweakableHash, TweakableHash};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey<TH: TweakableHash> {
    pub seed: TH::PublicSeed,
    pub root: TH::Node,
}

impl<const N: usize, L: AddressLayout> PublicKey<KeccakTweakableHash<N, L>> {
    /// Parses `seed || root`.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        let (seed, bytes) = bytes.split_first_chunk::<N>()?;
        let (root, bytes) = bytes.split_first_chunk::<N>()?;
        if !bytes.is_empty() {
            return None;
        }
        Some(Self {
            seed: (*seed).into(),
            root: (*root).into(),
        })
    }
}

pub const PACKED_PUBLIC_KEY_BYTES: usize = 32;
const PACKED_NODE_BYTES: usize = PACKED_PUBLIC_KEY_BYTES / 2;

/// `seed || root` of the parameter sets with 16-byte nodes.
pub type PackedPublicKey = [u8; PACKED_PUBLIC_KEY_BYTES];
pub type PackedPublicKeyHash = KeccakTweakableHash<PACKED_NODE_BYTES>;

impl From<&PackedPublicKey> for PublicKey<PackedPublicKeyHash> {
    fn from(bytes: &PackedPublicKey) -> Self {
        let ([seed, root], []) = bytes.as_chunks::<PACKED_NODE_BYTES>() else {
            unreachable!("two nodes")
        };
        Self {
            seed: (*seed).into(),
            root: (*root).into(),
        }
    }
}
