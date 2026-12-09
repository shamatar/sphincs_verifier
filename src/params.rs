//! Keccak parameter sets.
//!
//! All of them share the hash conventions of the pinned EthLib leanSPHINCS
//! configuration; only [`LeanSphincsEthLib`] is checked against reference vectors.

/// Declares a parameter set over [`KeccakTweakableHash`](crate::tweakable_hash::KeccakTweakableHash)
/// and [`KeccakMessageDigest`](crate::message_digest::KeccakMessageDigest).
/// `layer_heights` are bottom layer first, `signature_bytes` is checked at compile time.
#[macro_export]
macro_rules! keccak_parameter_set {
    (
        $(#[$attribute:meta])*
        $visibility:vis struct $name:ident {
            node_bytes: $node_bytes:expr,
            layer_heights: $layer_heights:expr,
            fors_trees: $fors_trees:expr,
            fors_height: $fors_height:expr,
            wots_chains: $wots_chains:expr,
            wots_chain_length: $wots_chain_length:expr,
            wots_target_sum: $wots_target_sum:expr,
            signature_bytes: $signature_bytes:expr $(,)?
        }
    ) => {
        $(#[$attribute])*
        #[derive(Clone, Copy, Debug)]
        $visibility struct $name;

        impl $crate::wots::WotsPlusC for $name {
            type Hash = $crate::tweakable_hash::KeccakTweakableHash<{ $node_bytes }>;

            const CHAINS: u32 = $wots_chains;
            const CHAIN_LENGTH: u32 = $wots_chain_length;
            const TARGET_SUM: u32 = $wots_target_sum;
        }

        impl $crate::fors::Fors for $name {
            type Hash = $crate::tweakable_hash::KeccakTweakableHash<{ $node_bytes }>;

            const TREES: u32 = $fors_trees;
            const HEIGHT: u32 = $fors_height;
        }

        impl $crate::hypertree::Hypertree for $name {
            type Hash = $crate::tweakable_hash::KeccakTweakableHash<{ $node_bytes }>;
            type Wots = Self;

            const LAYER_HEIGHTS: &'static [u32] = &$layer_heights;
        }

        impl $crate::verifier::SphincsParameters for $name {
            type Hash = $crate::tweakable_hash::KeccakTweakableHash<{ $node_bytes }>;
            type Fors = Self;
            type Hypertree = Self;
            type MessageDigest =
                $crate::message_digest::KeccakMessageDigest<{ $node_bytes }, Self, Self>;
        }

        const _: () = assert!($crate::verifier::signature_bytes::<$name>() == $signature_bytes);
    };
}

keccak_parameter_set! {
    /// EthLib leanSPHINCS at `03547dd83f298a63e6dcceff0a0b75f6142490aa`.
    pub struct LeanSphincsEthLib {
        node_bytes: 16,
        layer_heights: [8, 8, 10],
        fors_trees: 24,
        fors_height: 10,
        wots_chains: 64,
        wots_chain_length: 4,
        wots_target_sum: 128,
        signature_bytes: 7740,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 128-bit digests, hypertree.
    pub struct Lean128Hypertree {
        node_bytes: 16,
        layer_heights: [6, 6, 22],
        fors_trees: 16,
        fors_height: 9,
        wots_chains: 32,
        wots_chain_length: 16,
        wots_target_sum: 300,
        signature_bytes: 4668,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 128-bit digests, single tree.
    pub struct Lean128SingleTree {
        node_bytes: 16,
        layer_heights: [27],
        fors_trees: 18,
        fors_height: 11,
        wots_chains: 43,
        wots_chain_length: 8,
        wots_target_sum: 180,
        signature_bytes: 4596,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 144-bit digests, hypertree.
    pub struct Lean144Hypertree {
        node_bytes: 18,
        layer_heights: [6, 6, 22],
        fors_trees: 18,
        fors_height: 9,
        wots_chains: 36,
        wots_chain_length: 16,
        wots_target_sum: 340,
        signature_bytes: 5826,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 144-bit digests, single tree.
    pub struct Lean144SingleTree {
        node_bytes: 18,
        layer_heights: [27],
        fors_trees: 18,
        fors_height: 11,
        wots_chains: 48,
        wots_chain_length: 8,
        wots_target_sum: 205,
        signature_bytes: 5260,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 160-bit digests, hypertree.
    pub struct Lean160Hypertree {
        node_bytes: 20,
        layer_heights: [6, 6, 22],
        fors_trees: 18,
        fors_height: 9,
        wots_chains: 40,
        wots_chain_length: 16,
        wots_target_sum: 376,
        signature_bytes: 6712,
    }
}

keccak_parameter_set! {
    /// sphincs.art, 160-bit digests, single tree.
    pub struct Lean160SingleTree {
        node_bytes: 20,
        layer_heights: [27],
        fors_trees: 17,
        fors_height: 11,
        wots_chains: 54,
        wots_chain_length: 8,
        wots_target_sum: 232,
        signature_bytes: 5724,
    }
}
