use core::marker::PhantomData;

use crate::address::{Address, NodePairTweak, NodeSequenceTweak, SingleNodeTweak, WotsEncoding};
use crate::keccak::{KeccakReusableHasher, KeccakReusableHasherDirtyState, KeccakTranscript};
use crate::sig_reader::SignatureReader;
use crate::wots::Counter;

/// `Th(P, ADRS, M)`, split by the shape of `M`.
pub trait TweakableHash: 'static + Send + Sync + Copy + core::fmt::Debug {
    const NODE_BYTES: usize;
    const CODEWORD_BITS: usize;

    type PublicSeed: 'static + Send + Sync + Copy + core::fmt::Debug;
    type Node: 'static + Send + Sync + Copy + Eq + Default + core::fmt::Debug;
    type Codeword: AsRef<[u8]> + Default;

    /// On `None` the content of `node` is unspecified.
    fn read_node_into<R: SignatureReader>(reader: &mut R, node: &mut Self::Node) -> Option<()>;

    fn th_single_into<A: SingleNodeTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        node: &Self::Node,
        hasher: &mut H,
        destination: &mut Self::Node,
    );
    fn th_single<A: SingleNodeTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        node: &Self::Node,
        hasher: &mut H,
    ) -> Self::Node {
        let mut output = Self::Node::default();
        Self::th_single_into(public_seed, address, node, hasher, &mut output);
        output
    }

    fn th_pair_into<A: NodePairTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        left: &Self::Node,
        right: &Self::Node,
        hasher: &mut H,
        destination: &mut Self::Node,
    );
    fn th_pair<A: NodePairTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        left: &Self::Node,
        right: &Self::Node,
        hasher: &mut H,
    ) -> Self::Node {
        let mut output = Self::Node::default();
        Self::th_pair_into(public_seed, address, left, right, hasher, &mut output);
        output
    }

    fn th_codeword_into<H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<WotsEncoding>,
        message: &Self::Node,
        counter: &Counter,
        hasher: &mut H,
        destination: &mut Self::Codeword,
    );
    fn th_codeword<H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<WotsEncoding>,
        message: &Self::Node,
        counter: &Counter,
        hasher: &mut H,
    ) -> Self::Codeword {
        let mut codeword = Self::Codeword::default();
        Self::th_codeword_into(
            public_seed,
            address,
            message,
            counter,
            hasher,
            &mut codeword,
        );
        codeword
    }

    /// Use through [`NodeSequenceHash`].
    fn th_sequence_begin<A: NodeSequenceTweak, T: KeccakTranscript>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        transcript: &mut T,
    );
    fn th_sequence_absorb<T: KeccakTranscript>(node: &Self::Node, transcript: &mut T);
    fn th_sequence_finish_into<T: KeccakTranscript>(
        transcript: &mut T,
        destination: &mut Self::Node,
    );
    fn th_sequence_finish<T: KeccakTranscript>(transcript: &mut T) -> Self::Node {
        let mut output = Self::Node::default();
        Self::th_sequence_finish_into(transcript, &mut output);
        output
    }
}

/// `Th` over a sequence of nodes that are produced one at a time.
pub struct NodeSequenceHash<'a, TH: TweakableHash, T: KeccakTranscript> {
    transcript: &'a mut T,
    remaining: u32,
    finished: bool,
    _hash: PhantomData<TH>,
}

impl<'a, TH: TweakableHash, T: KeccakTranscript> NodeSequenceHash<'a, TH, T> {
    pub fn begin<A: NodeSequenceTweak>(
        public_seed: &TH::PublicSeed,
        address: &Address<A>,
        length: u32,
        transcript: &'a mut T,
    ) -> Self {
        TH::th_sequence_begin(public_seed, address, transcript);
        Self {
            transcript,
            remaining: length,
            finished: false,
            _hash: PhantomData,
        }
    }

    pub fn absorb(&mut self, node: &TH::Node) {
        assert!(self.remaining > 0);
        self.remaining -= 1;
        TH::th_sequence_absorb(node, self.transcript);
    }

    pub fn finish_into(mut self, destination: &mut TH::Node) {
        assert!(self.remaining == 0);
        self.finished = true;
        TH::th_sequence_finish_into(self.transcript, destination);
    }

    pub fn finish(self) -> TH::Node {
        let mut output = TH::Node::default();
        self.finish_into(&mut output);
        output
    }
}

impl<TH: TweakableHash, T: KeccakTranscript> Drop for NodeSequenceHash<'_, TH, T> {
    fn drop(&mut self) {
        // An abandoned sequence must not leak into the next use of the transcript.
        if !self.finished {
            let _ = TH::th_sequence_finish(self.transcript);
        }
    }
}

const KECCAK256_BYTES: usize = 32;

/// `Keccak256(P || ADRS || M)` truncated to `N` bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakTweakableHash<const N: usize>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicSeed<const N: usize>([u8; N]);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node<const N: usize>([u8; N]);

#[derive(Clone, Copy, Debug, Default)]
pub struct Codeword([u8; KECCAK256_BYTES]);

impl<const N: usize> From<[u8; N]> for PublicSeed<N> {
    fn from(bytes: [u8; N]) -> Self {
        Self(bytes)
    }
}

impl<const N: usize> PublicSeed<N> {
    pub const fn as_bytes(&self) -> &[u8; N] {
        &self.0
    }
}

impl<const N: usize> Default for Node<N> {
    fn default() -> Self {
        Self([0u8; N])
    }
}

impl<const N: usize> From<[u8; N]> for Node<N> {
    fn from(bytes: [u8; N]) -> Self {
        Self(bytes)
    }
}

impl<const N: usize> Node<N> {
    pub const fn as_bytes(&self) -> &[u8; N] {
        &self.0
    }
}

impl AsRef<[u8]> for Codeword {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl<const N: usize> KeccakTweakableHash<N> {
    const NODE_BYTES_ARE_VALID: () = assert!(N > 0 && N <= KECCAK256_BYTES);
}

impl<const N: usize> TweakableHash for KeccakTweakableHash<N> {
    const NODE_BYTES: usize = N;
    const CODEWORD_BITS: usize = 8 * KECCAK256_BYTES;

    type PublicSeed = PublicSeed<N>;
    type Node = Node<N>;
    type Codeword = Codeword;

    fn read_node_into<R: SignatureReader>(reader: &mut R, node: &mut Self::Node) -> Option<()> {
        reader.read_into(&mut node.0)
    }

    fn th_single_into<A: SingleNodeTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        node: &Self::Node,
        hasher: &mut H,
        destination: &mut Self::Node,
    ) {
        let () = Self::NODE_BYTES_ARE_VALID;

        let state = hasher.update(&public_seed.0);
        state.update(address.as_bytes());
        state.update(&node.0);
        state.finalize_reset_into(&mut destination.0);
    }

    fn th_pair_into<A: NodePairTweak, H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        left: &Self::Node,
        right: &Self::Node,
        hasher: &mut H,
        destination: &mut Self::Node,
    ) {
        let () = Self::NODE_BYTES_ARE_VALID;

        let state = hasher.update(&public_seed.0);
        state.update(address.as_bytes());
        state.update(&left.0);
        state.update(&right.0);
        state.finalize_reset_into(&mut destination.0);
    }

    fn th_codeword_into<H: KeccakReusableHasher>(
        public_seed: &Self::PublicSeed,
        address: &Address<WotsEncoding>,
        message: &Self::Node,
        counter: &Counter,
        hasher: &mut H,
        destination: &mut Self::Codeword,
    ) {
        let state = hasher.update(&public_seed.0);
        state.update(address.as_bytes());
        state.update(&message.0);
        state.update(counter.as_bytes());
        state.finalize_reset_into(&mut destination.0);
    }

    fn th_sequence_begin<A: NodeSequenceTweak, T: KeccakTranscript>(
        public_seed: &Self::PublicSeed,
        address: &Address<A>,
        transcript: &mut T,
    ) {
        transcript.absorb(&public_seed.0);
        transcript.absorb(address.as_bytes());
    }

    fn th_sequence_absorb<T: KeccakTranscript>(node: &Self::Node, transcript: &mut T) {
        transcript.absorb(&node.0);
    }

    fn th_sequence_finish_into<T: KeccakTranscript>(
        transcript: &mut T,
        destination: &mut Self::Node,
    ) {
        let () = Self::NODE_BYTES_ARE_VALID;

        transcript.finalize_reset_into(&mut destination.0);
    }
}

#[cfg(all(test, feature = "sha3"))]
mod tests {
    use super::*;
    use crate::keccak::KeccakImplementation;
    use crate::keccak::sha3_backend::Sha3Keccak;

    type Hash = KeccakTweakableHash<18>;

    #[test]
    fn into_variants_agree() {
        let mut hasher = Sha3Keccak::new_hasher();
        let mut transcript = Sha3Keccak::new_transcript();
        let seed = PublicSeed::from([1u8; 18]);
        let left = Node::from([2u8; 18]);
        let right = Node::from([3u8; 18]);
        let key_pair = Address::new().layer(1).tree(2).wots_key_pair(3);
        // Stale destination content must not survive.
        let stale = Node::from([0xff; 18]);

        let chain_step = key_pair.chain_step(4, 5);
        let mut single = stale;
        Hash::th_single_into(&seed, &chain_step, &left, &mut hasher, &mut single);
        assert_eq!(
            single,
            Hash::th_single(&seed, &chain_step, &left, &mut hasher)
        );
        assert_ne!(single, stale);

        let tree_node = Address::new().layer(1).tree(2).hypertree_node(1, 0);
        let mut pair = stale;
        Hash::th_pair_into(&seed, &tree_node, &left, &right, &mut hasher, &mut pair);
        assert_eq!(
            pair,
            Hash::th_pair(&seed, &tree_node, &left, &right, &mut hasher)
        );
        assert_ne!(
            pair,
            Hash::th_pair(&seed, &tree_node, &right, &left, &mut hasher)
        );

        let counter = Counter::from([0, 0, 0, 7]);
        let mut codeword = Codeword([0xff; KECCAK256_BYTES]);
        Hash::th_codeword_into(
            &seed,
            &key_pair.encoding(),
            &left,
            &counter,
            &mut hasher,
            &mut codeword,
        );
        let by_value = Hash::th_codeword(&seed, &key_pair.encoding(), &left, &counter, &mut hasher);
        assert_eq!(codeword.as_ref(), by_value.as_ref());

        let public_key = key_pair.public_key();
        let mut finished = stale;
        let mut sequence =
            NodeSequenceHash::<Hash, _>::begin(&seed, &public_key, 2, &mut transcript);
        sequence.absorb(&left);
        sequence.absorb(&right);
        sequence.finish_into(&mut finished);

        let mut sequence =
            NodeSequenceHash::<Hash, _>::begin(&seed, &public_key, 2, &mut transcript);
        sequence.absorb(&left);
        sequence.absorb(&right);
        assert_eq!(finished, sequence.finish());
        assert_ne!(finished, stale);
    }
}
