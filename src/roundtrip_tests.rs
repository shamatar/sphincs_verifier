//! Round trips over small parameter sets, with a test-only signer.
//! Secret values are derived ad hoc: only self-consistency is checked here.

use core::marker::PhantomData;

use crate::address::{Address, AddressLayout, NodePairTweak, WotsKeyPair};
use crate::fors::Fors;
use crate::hypertree::Hypertree;
use crate::keccak::sha3_backend::{Sha3Hasher, Sha3Keccak, Sha3Transcript};
use crate::keccak::{KeccakImplementation, KeccakReusableHasher};
use crate::message_digest::MessageDigest;
use crate::sig_reader::BasicSignatureReader;
use crate::tweakable_hash::{Node, NodeSequenceHash, PublicSeed, TweakableHash};
use crate::wots::{Counter, WotsPlusC};
use crate::{
    PublicKey, SphincsParameters, VerificationError, keccak_parameter_set,
    keccak_parameter_set_with_context, signature_bytes, verify_slice,
};

keccak_parameter_set! {
    struct ToyHypertree {
        node_bytes: 18,
        layer_heights: [2, 3, 3],
        fors_trees: 5,
        fors_height: 3,
        wots_chains: 12,
        wots_chain_length: 8,
        wots_target_sum: 42,
        signature_bytes: 1182,
    }
}

keccak_parameter_set! {
    struct ToySingleTree {
        node_bytes: 20,
        layer_heights: [5],
        fors_trees: 3,
        fors_height: 4,
        wots_chains: 9,
        wots_chain_length: 16,
        wots_target_sum: 67,
        signature_bytes: 604,
    }
}

// More WOTS+C digit bits than node bits, and a message digest longer than one Keccak output.
keccak_parameter_set! {
    struct ToyWideCodeword {
        node_bytes: 16,
        layer_heights: [3, 3, 3],
        fors_trees: 41,
        fors_height: 6,
        wots_chains: 43,
        wots_chain_length: 8,
        wots_target_sum: 150,
        signature_bytes: 6828,
    }
}

// 22-byte addresses and a framed message, in the shape of `ToyHypertree`.
keccak_parameter_set_with_context! {
    struct ToyWithContext {
        node_bytes: 18,
        message_bytes: 36,
        context: b"toy context",
        layer_heights: [2, 3, 3],
        fors_trees: 5,
        fors_height: 3,
        wots_chains: 12,
        wots_chain_length: 8,
        wots_target_sum: 42,
        signature_bytes: 1182,
    }
}

struct Signer<const N: usize, P> {
    seed: [u8; 32],
    public_seed: PublicSeed<N>,
    hasher: Sha3Hasher,
    transcript: Sha3Transcript,
    _parameters: PhantomData<P>,
}

type Wots<P> = <<P as SphincsParameters>::Hypertree as Hypertree>::Wots;

impl<const N: usize, P> Signer<N, P>
where
    P: SphincsParameters,
    P::Hash: TweakableHash<PublicSeed = PublicSeed<N>, Node = Node<N>>,
{
    fn new(seed: [u8; 32]) -> Self {
        let mut signer = Self {
            seed,
            public_seed: [0u8; N].into(),
            hasher: Sha3Keccak::new_hasher(),
            transcript: Sha3Keccak::new_transcript(),
            _parameters: PhantomData,
        };
        signer.public_seed = (*signer.derive("public seed", &[]).as_bytes()).into();
        signer
    }

    fn derive(&mut self, label: &str, path: &[u64]) -> Node<N> {
        let mut input = self.seed.to_vec();
        input.extend_from_slice(label.as_bytes());
        for word in path {
            input.extend_from_slice(&word.to_be_bytes());
        }
        let (_, output) = self.hasher.digest::<N>(&input);
        output.into()
    }

    fn merkle_tree<A: NodePairTweak>(
        &mut self,
        leaves: Vec<Node<N>>,
        node_address: impl Fn(u32, u32) -> Address<A, P::AddressLayout>,
        opened: u32,
    ) -> (Node<N>, Vec<Node<N>>) {
        let mut level = leaves;
        let mut index = opened as usize;
        let mut path = Vec::new();
        let mut height = 0;
        while level.len() > 1 {
            height += 1;
            path.push(level[index ^ 1]);
            index >>= 1;
            let mut parents = Vec::new();
            for (parent, [left, right]) in (0u32..).zip(level.as_chunks::<2>().0) {
                parents.push(P::Hash::th_pair(
                    &self.public_seed,
                    &node_address(height, parent),
                    left,
                    right,
                    &mut self.hasher,
                ));
            }
            level = parents;
        }
        (level[0], path)
    }

    fn wots_chain(
        &mut self,
        layer: u32,
        tree: u64,
        key_pair: u32,
        chain: u32,
        end: u32,
    ) -> Node<N> {
        let address = wots_address(layer, tree, key_pair);
        let mut node = self.derive("wots", &[layer.into(), tree, key_pair.into(), chain.into()]);
        for step in 0..end {
            node = P::Hash::th_single(
                &self.public_seed,
                &address.chain_step(chain, step),
                &node,
                &mut self.hasher,
            );
        }
        node
    }

    fn wots_public_key(&mut self, layer: u32, tree: u64, key_pair: u32) -> Node<N> {
        let chains = Wots::<P>::CHAINS;
        let ends: Vec<_> = (0..chains)
            .map(|chain| self.wots_chain(layer, tree, key_pair, chain, Wots::<P>::CHAIN_LENGTH - 1))
            .collect();
        let mut sequence = NodeSequenceHash::<P::Hash, _>::begin(
            &self.public_seed,
            &wots_address(layer, tree, key_pair).public_key(),
            chains,
            &mut self.transcript,
        );
        for end in &ends {
            sequence.absorb(end);
        }
        sequence.finish()
    }

    fn wots_sign(
        &mut self,
        layer: u32,
        tree: u64,
        key_pair: u32,
        message: &Node<N>,
        signature: &mut Vec<u8>,
    ) {
        let address = wots_address(layer, tree, key_pair).encoding();
        let (counter, codeword) = (0u32..)
            .map(|counter| {
                let counter = Counter::from(counter.to_be_bytes());
                let codeword = P::Hash::th_codeword(
                    &self.public_seed,
                    &address,
                    message,
                    &counter,
                    &mut self.hasher,
                );
                (counter, codeword)
            })
            .find(|(_, codeword)| {
                let sum: u32 = (0..Wots::<P>::CHAINS)
                    .map(|chain| Wots::<P>::digit(codeword, chain))
                    .sum();
                sum == Wots::<P>::TARGET_SUM
            })
            .expect("counter");

        signature.extend_from_slice(counter.as_bytes());
        for chain in 0..Wots::<P>::CHAINS {
            let digit = Wots::<P>::digit(&codeword, chain);
            let value = self.wots_chain(layer, tree, key_pair, chain, digit);
            signature.extend_from_slice(value.as_bytes());
        }
    }

    fn xmss_tree(&mut self, layer: u32, tree: u64, opened: u32) -> (Node<N>, Vec<Node<N>>) {
        let height = P::Hypertree::LAYER_HEIGHTS[layer as usize];
        let leaves = (0..1u32 << height)
            .map(|leaf| self.wots_public_key(layer, tree, leaf))
            .collect();
        let address = Address::new().layer(layer).tree(tree);
        self.merkle_tree(
            leaves,
            |height, index| address.hypertree_node(height, index),
            opened,
        )
    }

    fn public_key(&mut self) -> PublicKey<P::Hash> {
        let top = P::Hypertree::LAYER_HEIGHTS.len() as u32 - 1;
        let (root, _) = self.xmss_tree(top, 0, 0);
        PublicKey {
            seed: self.public_seed,
            root,
        }
    }

    fn sign<const M: usize>(&mut self, message: &[u8; M]) -> Vec<u8>
    where
        P: SphincsParameters<Message = [u8; M]>,
    {
        let public_key = self.public_key();

        let randomizer = self.derive(
            "randomizer",
            &[u64::from_be_bytes(message[..8].try_into().unwrap())],
        );
        let mut signature = randomizer.as_bytes().to_vec();
        let randomizer =
            P::MessageDigest::read_randomizer(&mut BasicSignatureReader::new(&signature))
                .expect("randomizer");
        let digest =
            P::MessageDigest::hash_message(&randomizer, &public_key, message, &mut self.hasher);
        let leaf_index = P::MessageDigest::hypertree_leaf_index(&digest);

        let bottom = P::Hypertree::position(leaf_index, 0);
        let fors = Address::new()
            .layer(0)
            .tree(bottom.tree)
            .fors_key_pair(bottom.leaf);
        let fors_height = <P::Fors as Fors>::HEIGHT;
        let mut roots = Vec::new();
        for tree in 0..<P::Fors as Fors>::TREES {
            let opened = P::MessageDigest::fors_leaf_index(&digest, tree);
            let mut secrets = Vec::new();
            let mut leaves = Vec::new();
            for leaf in 0..1u32 << fors_height {
                let secret = self.derive(
                    "fors",
                    &[bottom.tree, bottom.leaf.into(), tree.into(), leaf.into()],
                );
                leaves.push(P::Hash::th_single(
                    &self.public_seed,
                    &fors.leaf((tree << fors_height) | leaf),
                    &secret,
                    &mut self.hasher,
                ));
                secrets.push(secret);
            }
            let (root, path) = self.merkle_tree(
                leaves,
                |height, index| fors.node(height, (tree << (fors_height - height)) | index),
                opened,
            );
            signature.extend_from_slice(secrets[opened as usize].as_bytes());
            for sibling in &path {
                signature.extend_from_slice(sibling.as_bytes());
            }
            roots.push(root);
        }
        let mut sequence = NodeSequenceHash::<P::Hash, _>::begin(
            &self.public_seed,
            &fors.roots(),
            <P::Fors as Fors>::TREES,
            &mut self.transcript,
        );
        for root in &roots {
            sequence.absorb(root);
        }
        let mut node = sequence.finish();

        for layer in 0..P::Hypertree::LAYER_HEIGHTS.len() {
            let position = P::Hypertree::position(leaf_index, layer);
            let layer = layer as u32;
            self.wots_sign(layer, position.tree, position.leaf, &node, &mut signature);
            let (root, path) = self.xmss_tree(layer, position.tree, position.leaf);
            for sibling in &path {
                signature.extend_from_slice(sibling.as_bytes());
            }
            node = root;
        }
        assert_eq!(node, public_key.root);
        signature
    }
}

fn wots_address<L: AddressLayout>(layer: u32, tree: u64, key_pair: u32) -> Address<WotsKeyPair, L> {
    Address::new()
        .layer(layer)
        .tree(tree)
        .wots_key_pair(key_pair)
}

fn round_trip<const N: usize, const M: usize, P>()
where
    P: SphincsParameters<Message = [u8; M]>,
    P::Hash: TweakableHash<PublicSeed = PublicSeed<N>, Node = Node<N>>,
{
    let mut signer = Signer::<N, P>::new([7u8; 32]);
    let public_key = signer.public_key();
    let mut hasher = Sha3Keccak::new_hasher();
    let mut transcript = Sha3Keccak::new_transcript();
    let mut check = |public_key: &PublicKey<P::Hash>, message: &[u8; M], signature: &[u8]| {
        verify_slice::<P, _, _>(public_key, message, signature, &mut hasher, &mut transcript)
    };

    for tag in 0..8u8 {
        let message = [tag; M];
        let mut signature = signer.sign(&message);
        assert_eq!(signature.len(), signature_bytes::<P>());
        assert_eq!(check(&public_key, &message, &signature), Ok(()));

        let mut other_message = message;
        other_message[M - 1] ^= 1;
        assert!(check(&public_key, &other_message, &signature).is_err());

        let flipped = if tag == 0 { signature.len() } else { 0 };
        for offset in 0..flipped {
            signature[offset] ^= 0x80;
            assert!(
                check(&public_key, &message, &signature).is_err(),
                "signature byte {offset}"
            );
            signature[offset] ^= 0x80;
        }

        assert_eq!(
            check(&public_key, &message, &signature[1..]),
            Err(VerificationError::SignatureTooShort)
        );
    }
}

#[test]
fn toy_hypertree() {
    round_trip::<18, 32, ToyHypertree>();
}

#[test]
fn toy_single_tree() {
    round_trip::<20, 32, ToySingleTree>();
}

#[test]
fn toy_wide_codeword() {
    round_trip::<16, 32, ToyWideCodeword>();
}

#[test]
fn toy_with_context() {
    round_trip::<18, 36, ToyWithContext>();
}
