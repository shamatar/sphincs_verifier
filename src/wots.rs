//! WOTS+C: checksum-free WOTS+ whose codeword is ground to a fixed digit sum.

use core::marker::PhantomData;

use crate::address::{Address, WotsKeyPair};
use crate::bits::read_bits_be;
use crate::error::VerificationError;
use crate::keccak::{KeccakReusableHasher, KeccakTranscript};
use crate::sig_reader::SignatureReader;
use crate::tweakable_hash::{NodeSequenceHash, TweakableHash};

pub const COUNTER_BYTES: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counter([u8; COUNTER_BYTES]);

impl From<[u8; COUNTER_BYTES]> for Counter {
    fn from(bytes: [u8; COUNTER_BYTES]) -> Self {
        Self(bytes)
    }
}

impl Counter {
    pub const fn as_bytes(&self) -> &[u8; COUNTER_BYTES] {
        &self.0
    }

    pub fn read<R: SignatureReader>(reader: &mut R) -> Option<Self> {
        let mut counter = Self([0u8; COUNTER_BYTES]);
        reader.read_into(&mut counter.0)?;
        Some(counter)
    }
}

pub trait WotsPlusC: 'static + Send + Sync + Copy + core::fmt::Debug {
    type Hash: TweakableHash;

    const CHAINS: u32;
    /// Number of positions in a chain, a power of two.
    const CHAIN_LENGTH: u32;
    const TARGET_SUM: u32;

    /// Position at which the signature reveals the given chain.
    fn digit(codeword: &<Self::Hash as TweakableHash>::Codeword, chain: u32) -> u32 {
        let digit_bits = Self::CHAIN_LENGTH.ilog2();
        let bit_offset = chain as usize * digit_bits as usize;
        read_bits_be(codeword.as_ref(), bit_offset, digit_bits) as u32
    }
}

pub const fn signature_bytes<W: WotsPlusC>() -> usize {
    COUNTER_BYTES + W::CHAINS as usize * <W::Hash as TweakableHash>::NODE_BYTES
}

struct Parameters<W>(PhantomData<W>);

impl<W: WotsPlusC> Parameters<W> {
    const ARE_VALID: () = {
        assert!(W::CHAINS > 0);
        assert!(W::CHAIN_LENGTH >= 2 && W::CHAIN_LENGTH.is_power_of_two());
        assert!(
            W::CHAINS as usize * W::CHAIN_LENGTH.ilog2() as usize
                <= <W::Hash as TweakableHash>::CODEWORD_BITS
        );
        assert!(W::TARGET_SUM as u64 <= W::CHAINS as u64 * (W::CHAIN_LENGTH as u64 - 1));
        assert!(W::CHAINS as u64 * (W::CHAIN_LENGTH as u64 - 1) <= u32::MAX as u64);
    };
}

/// Reads `counter || chain values` and recomputes the public key that signed `message`.
pub(crate) fn recover_public_key<W, R, H, T>(
    public_seed: &<W::Hash as TweakableHash>::PublicSeed,
    key_pair: Address<WotsKeyPair, <W::Hash as TweakableHash>::AddressLayout>,
    message: &<W::Hash as TweakableHash>::Node,
    reader: &mut R,
    hasher: &mut H,
    transcript: &mut T,
) -> Result<<W::Hash as TweakableHash>::Node, VerificationError>
where
    W: WotsPlusC,
    R: SignatureReader,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    let () = Parameters::<W>::ARE_VALID;

    let counter = Counter::read(reader).ok_or(VerificationError::SignatureTooShort)?;
    let mut codeword = <W::Hash as TweakableHash>::Codeword::default();
    W::Hash::th_codeword_into(
        public_seed,
        &key_pair.encoding(),
        message,
        &counter,
        hasher,
        &mut codeword,
    );

    let mut sum = 0u32;
    for chain in 0..W::CHAINS {
        let digit = W::digit(&codeword, chain);
        // Holds for the provided `digit`, a field of `log2(CHAIN_LENGTH)` bits.
        debug_assert!(digit < W::CHAIN_LENGTH);
        sum += digit;
    }
    if sum != W::TARGET_SUM {
        return Err(VerificationError::WotsTargetSumMismatch);
    }

    let mut chain_ends = NodeSequenceHash::<W::Hash, T>::begin(
        public_seed,
        &key_pair.public_key(),
        W::CHAINS,
        transcript,
    );
    let absorbed = absorb_chain_ends::<W, _, _, _>(
        public_seed,
        key_pair,
        &codeword,
        reader,
        hasher,
        &mut chain_ends,
    );
    match absorbed {
        Ok(()) => Ok(chain_ends.finish()),
        Err(error) => {
            chain_ends.abandon();
            Err(error)
        }
    }
}

fn absorb_chain_ends<W, R, H, T>(
    public_seed: &<W::Hash as TweakableHash>::PublicSeed,
    key_pair: Address<WotsKeyPair, <W::Hash as TweakableHash>::AddressLayout>,
    codeword: &<W::Hash as TweakableHash>::Codeword,
    reader: &mut R,
    hasher: &mut H,
    chain_ends: &mut NodeSequenceHash<'_, W::Hash, T>,
) -> Result<(), VerificationError>
where
    W: WotsPlusC,
    R: SignatureReader,
    H: KeccakReusableHasher,
    T: KeccakTranscript,
{
    // The node and its successor trade places instead of being copied.
    let mut node = <W::Hash as TweakableHash>::Node::default();
    let mut next = <W::Hash as TweakableHash>::Node::default();
    let (mut node, mut next) = (&mut node, &mut next);
    for chain in 0..W::CHAINS {
        W::Hash::read_node_into(reader, node).ok_or(VerificationError::SignatureTooShort)?;
        for step in W::digit(codeword, chain)..W::CHAIN_LENGTH - 1 {
            W::Hash::th_single_into(
                public_seed,
                &key_pair.chain_step(chain, step),
                node,
                hasher,
                next,
            );
            core::mem::swap(&mut node, &mut next);
        }
        chain_ends.absorb(node);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{LeanSphincs, LeanSphincsEthLib};
    use crate::tweakable_hash::{Codeword, KeccakTweakableHash};

    macro_rules! shapes {
        ($($name:ident: $chains:literal chains of $length:expr;)+) => {
            $(
                #[derive(Clone, Copy, Debug)]
                struct $name;

                impl WotsPlusC for $name {
                    type Hash = KeccakTweakableHash<16>;

                    const CHAINS: u32 = $chains;
                    const CHAIN_LENGTH: u32 = $length;
                    const TARGET_SUM: u32 = 0;
                }
            )+
        };
    }

    shapes! {
        Bits: 256 chains of 2;
        Bytes: 32 chains of 256;
        Unaligned: 51 chains of 32;
        OddWidth: 17 chains of 1 << 15;
        LongestChains: 2 chains of 1 << 31;
        SingleChain: 1 chains of 2;
    }

    fn digits_stay_in_range<W>()
    where
        W: WotsPlusC,
        <W::Hash as TweakableHash>::Codeword: From<[u8; 32]>,
    {
        let () = Parameters::<W>::ARE_VALID;

        let check = |bytes: [u8; 32]| {
            let codeword = bytes.into();
            let mut sum = 0u32;
            for chain in 0..W::CHAINS {
                let digit = W::digit(&codeword, chain);
                assert!(digit < W::CHAIN_LENGTH);
                sum = sum.checked_add(digit).expect("sum fits");
            }
            sum
        };

        assert_eq!(check([0x00; 32]), 0);
        // The range is exact: a codeword of ones puts every chain at its end.
        assert_eq!(check([0xff; 32]), W::CHAINS * (W::CHAIN_LENGTH - 1));
        for bit in 0..256 {
            let mut set = [0x00; 32];
            set[bit / 8] |= 0x80 >> (bit % 8);
            check(set);
            let mut cleared = [0xff; 32];
            cleared[bit / 8] &= !(0x80 >> (bit % 8));
            check(cleared);
        }
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for _ in 0..2000 {
            let mut random = [0u8; 32];
            for byte in random.iter_mut() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                *byte = state as u8;
            }
            check(random);
        }
    }

    #[test]
    fn digits_stay_in_range_for_every_shape() {
        let _: Codeword = [0u8; 32].into();
        digits_stay_in_range::<LeanSphincs>();
        digits_stay_in_range::<LeanSphincsEthLib>();
        digits_stay_in_range::<Bits>();
        digits_stay_in_range::<Bytes>();
        digits_stay_in_range::<Unaligned>();
        digits_stay_in_range::<OddWidth>();
        digits_stay_in_range::<LongestChains>();
        digits_stay_in_range::<SingleChain>();
    }
}
