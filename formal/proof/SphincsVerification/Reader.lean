import Generated.Verifier.Funs

open Aeneas Aeneas.Std WP
open SphincsRust.sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader

namespace SphincsVerification

/-- Includes zero-byte reads. A successful read consumes exactly the prefix copied out. -/
theorem read_into_success (n : Usize) (s : Slice U8) (buffer : Std.Array U8 n)
    (h : n.val ≤ s.val.length) :
    read_into s buffer ⦃ tag rest field =>
      tag = some () ∧ rest.val = s.val.drop n.val ∧ field.val = s.val.take n.val ⦄ := by
  simp [read_into, core.slice.Slice.split_first_chunk, h,
    SphincsRust.core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem read_into_short (n : Usize) (s : Slice U8) (buffer : Std.Array U8 n)
    (h : s.val.length < n.val) :
    read_into s buffer = .ok (none, s, buffer) := by
  simp [read_into, core.slice.Slice.split_first_chunk, Nat.not_le_of_lt h,
    SphincsRust.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    SphincsRust.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    core.intrinsics.assume, massert, read_discriminant]

end SphincsVerification
