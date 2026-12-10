//! Concrete observations of the crate's compile-time parameters.
#![no_std]

use sphincs_verifier::{
    fors::Fors,
    hypertree::Hypertree,
    message_digest::MessageContext,
    params::{LeanSphincs, LeanSphincsEthLib},
    signature_bytes,
    tweakable_hash::TweakableHash,
    verifier::SphincsParameters,
    wots::WotsPlusC,
};

pub fn ethereum_signature_bytes() -> usize {
    const { signature_bytes::<LeanSphincs>() }
}

pub fn ethlib_signature_bytes() -> usize {
    const { signature_bytes::<LeanSphincsEthLib>() }
}

pub fn ethereum_parameters() -> [usize; 11] {
    const {
        [
            <LeanSphincs as SphincsParameters>::Hash::NODE_BYTES,
            core::mem::size_of::<<LeanSphincs as SphincsParameters>::Message>(),
            LeanSphincs::TREES as usize,
            LeanSphincs::HEIGHT as usize,
            LeanSphincs::CHAINS as usize,
            LeanSphincs::CHAIN_LENGTH as usize,
            LeanSphincs::TARGET_SUM as usize,
            LeanSphincs::LAYER_HEIGHTS.len(),
            LeanSphincs::LAYER_HEIGHTS[0] as usize,
            LeanSphincs::LAYER_HEIGHTS[1] as usize,
            LeanSphincs::LAYER_HEIGHTS[2] as usize,
        ]
    }
}

pub fn ethereum_context() -> [u8; LeanSphincs::CONTEXT.len()] {
    const {
        let mut out = [0; LeanSphincs::CONTEXT.len()];
        out.copy_from_slice(LeanSphincs::CONTEXT);
        out
    }
}
