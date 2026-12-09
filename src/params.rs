//! Keccak parameter sets.
//!
//! [`LeanSphincs`] follows `ethereum/lean-sphincs` and [`LeanSphincsEthLib`] the earlier EthLib
//! configuration; both are checked against reference vectors.

/// Declares a parameter set over [`KeccakTweakableHash`](crate::tweakable_hash::KeccakTweakableHash)
/// with [`FullAddress`](crate::address::FullAddress) and [`KeccakMessageDigest`](crate::message_digest::KeccakMessageDigest).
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
        $crate::__parameter_set_parts! {
            $(#[$attribute])*
            $visibility struct $name {
                node_bytes: $node_bytes,
                address_layout: $crate::address::FullAddress,
                message: $crate::message_digest::Message,
                message_digest:
                    $crate::message_digest::KeccakMessageDigest<{ $node_bytes }, Self, Self>,
                layer_heights: $layer_heights,
                fors_trees: $fors_trees,
                fors_height: $fors_height,
                wots_chains: $wots_chains,
                wots_chain_length: $wots_chain_length,
                wots_target_sum: $wots_target_sum,
                signature_bytes: $signature_bytes,
            }
        }
    };
}

/// Declares a parameter set over [`KeccakTweakableHash`](crate::tweakable_hash::KeccakTweakableHash)
/// with [`CompressedAddress`](crate::address::CompressedAddress) and
/// [`FramedKeccakMessageDigest`](crate::message_digest::FramedKeccakMessageDigest) under `context`.
/// `layer_heights` are bottom layer first, `signature_bytes` is checked at compile time.
#[macro_export]
macro_rules! keccak_parameter_set_with_context {
    (
        $(#[$attribute:meta])*
        $visibility:vis struct $name:ident {
            node_bytes: $node_bytes:expr,
            message_bytes: $message_bytes:expr,
            context: $context:expr,
            layer_heights: $layer_heights:expr,
            fors_trees: $fors_trees:expr,
            fors_height: $fors_height:expr,
            wots_chains: $wots_chains:expr,
            wots_chain_length: $wots_chain_length:expr,
            wots_target_sum: $wots_target_sum:expr,
            signature_bytes: $signature_bytes:expr $(,)?
        }
    ) => {
        $crate::__parameter_set_parts! {
            $(#[$attribute])*
            $visibility struct $name {
                node_bytes: $node_bytes,
                address_layout: $crate::address::CompressedAddress,
                message: [u8; $message_bytes],
                message_digest: $crate::message_digest::FramedKeccakMessageDigest<
                    { $node_bytes },
                    { $message_bytes },
                    Self,
                    Self,
                    Self,
                >,
                layer_heights: $layer_heights,
                fors_trees: $fors_trees,
                fors_height: $fors_height,
                wots_chains: $wots_chains,
                wots_chain_length: $wots_chain_length,
                wots_target_sum: $wots_target_sum,
                signature_bytes: $signature_bytes,
            }
        }

        impl $crate::message_digest::MessageContext for $name {
            const CONTEXT: &'static [u8] = $context;
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __parameter_set_parts {
    (
        $(#[$attribute:meta])*
        $visibility:vis struct $name:ident {
            node_bytes: $node_bytes:expr,
            address_layout: $address_layout:ty,
            message: $message:ty,
            message_digest: $message_digest:ty,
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
            type Hash = <Self as $crate::verifier::SphincsParameters>::Hash;

            const CHAINS: u32 = $wots_chains;
            const CHAIN_LENGTH: u32 = $wots_chain_length;
            const TARGET_SUM: u32 = $wots_target_sum;
        }

        impl $crate::fors::Fors for $name {
            type Hash = <Self as $crate::verifier::SphincsParameters>::Hash;

            const TREES: u32 = $fors_trees;
            const HEIGHT: u32 = $fors_height;
        }

        impl $crate::hypertree::Hypertree for $name {
            type Hash = <Self as $crate::verifier::SphincsParameters>::Hash;
            type Wots = Self;

            const LAYER_HEIGHTS: &'static [u32] = &$layer_heights;
        }

        impl $crate::verifier::SphincsParameters for $name {
            type AddressLayout = $address_layout;
            type Hash = $crate::tweakable_hash::KeccakTweakableHash<
                { $node_bytes },
                Self::AddressLayout,
            >;
            type Fors = Self;
            type Hypertree = Self;
            type Message = $message;
            type MessageDigest = $message_digest;
        }

        const _: () = assert!($crate::verifier::signature_bytes::<$name>() == $signature_bytes);
    };
}

keccak_parameter_set_with_context! {
    /// leanSPHINCS of `ethereum/lean-sphincs` at `b57b139f5e52a7ee0cdefe1283176fd9b898ced9`.
    pub struct LeanSphincs {
        node_bytes: 18,
        message_bytes: 36,
        context: b"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340",
        layer_heights: [5, 5, 18],
        fors_trees: 16,
        fors_height: 10,
        wots_chains: 36,
        wots_chain_length: 16,
        wots_target_sum: 340,
        signature_bytes: 5646,
    }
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
