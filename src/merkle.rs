use crate::address::{Address, NodePairTweak};
use crate::error::VerificationError;
use crate::keccak::KeccakReusableHasher;
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::TweakableHash;

/// Recomputes the root from a leaf and its authentication path, read bottom up.
/// `node_address(height, index)` addresses the node `index` of the given height.
pub(crate) fn recover_root<TH, A, R, H>(
    public_seed: &TH::PublicSeed,
    node_address: impl Fn(u32, u32) -> Address<A, TH::AddressLayout>,
    height: u32,
    leaf_index: u32,
    leaf: TH::Node,
    reader: &mut R,
    hasher: &mut H,
) -> Result<TH::Node, VerificationError>
where
    TH: TweakableHash,
    A: NodePairTweak,
    R: SignatureReader,
    H: KeccakReusableHasher,
{
    // The node and its parent trade places instead of being copied.
    let mut node = leaf;
    let mut parent = TH::Node::default();
    let (mut node, mut parent) = (&mut node, &mut parent);
    let mut index = leaf_index;
    let mut sibling = TH::Node::default();
    for level in 1..=height {
        TH::read_node_into(reader, &mut sibling).ok_or(VerificationError::SignatureTooShort)?;
        let (left, right) = if index & 1 == 0 {
            (&*node, &sibling)
        } else {
            (&sibling, &*node)
        };
        index >>= 1;
        TH::th_pair_into(
            public_seed,
            &node_address(level, index),
            left,
            right,
            hasher,
            parent,
        );
        core::mem::swap(&mut node, &mut parent);
    }
    Ok(*node)
}
