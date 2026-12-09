/// Reads `bit_count` bits starting `bit_offset` bits into `bytes`, most significant bit first.
pub(crate) fn read_bits_be(bytes: &[u8], bit_offset: usize, bit_count: u32) -> u64 {
    // Holds for the callers in this crate: the widths of WOTS+C digits and of digest
    // indexes are checked at compile time.
    debug_assert!(bit_count <= u64::BITS);

    let mut value = 0u64;
    for position in bit_offset..bit_offset + bit_count as usize {
        let bit = (bytes[position / 8] >> (7 - position % 8)) & 1;
        value = (value << 1) | u64::from(bit);
    }
    value
}

#[cfg(test)]
mod tests {
    use super::read_bits_be;

    #[test]
    fn reads_unaligned_fields() {
        let bytes = [0b1010_0101, 0b1100_0011, 0xff];
        assert_eq!(read_bits_be(&bytes, 0, 0), 0);
        assert_eq!(read_bits_be(&bytes, 0, 4), 0b1010);
        assert_eq!(read_bits_be(&bytes, 4, 8), 0b0101_1100);
        assert_eq!(read_bits_be(&bytes, 6, 3), 0b011);
        assert_eq!(read_bits_be(&bytes, 0, 24), 0xa5c3ff);
    }
}
