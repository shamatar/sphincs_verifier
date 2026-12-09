/// Signature parser, that feeds fixed chunks of the input slice.
/// Constructor is beyond the scope of the trait. One can make it for on the fly decode,
/// or overaligned data (so all copies are machine word direct copies instead of memcpy),
/// or use a baseline implementation below
pub trait SignatureReader: Send + Sync + core::fmt::Debug {
    /// On `None` the content of `buffer` is unspecified.
    fn read_into<const N: usize>(&mut self, buffer: &mut [u8; N]) -> Option<()>;

    fn read<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut buffer = [0u8; N];
        self.read_into(&mut buffer)?;
        Some(buffer)
    }

    fn is_empty(&self) -> bool;
}

#[derive(Debug)]
pub struct BasicSignatureReader<'a>(&'a [u8]);

impl<'a> BasicSignatureReader<'a> {
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }
}

impl SignatureReader for BasicSignatureReader<'_> {
    fn read_into<const N: usize>(&mut self, buffer: &mut [u8; N]) -> Option<()> {
        let (field, remaining) = self.0.split_first_chunk::<N>()?;
        *buffer = *field;
        self.0 = remaining;
        Some(())
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}
