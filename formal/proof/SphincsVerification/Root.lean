import Verifier

open Aeneas Aeneas.Std WP SphincsRust

namespace SphincsVerification

/-- The comparison immediately before acceptance tests every byte of the recovered root.
It terminates for any two root buffers, independently of how the candidate was recovered. -/
theorem root_mismatch {n : Usize} (candidate expected : Std.Array U8 n) :
    core.cmp.PartialEq.ne.trait_default (tweakable_hash.Node.Insts.CoreCmpPartialEqNode n)
      candidate expected ⦃ mismatch => mismatch ↔ candidate.val ≠ expected.val ⦄ := by
  have byteNe : ∀ x y : U8, core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
    intro x y
    change Result.ok (decide (x ≠ y)) ⦃ _ => _ ⦄
    simp
  have slices := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    candidate.to_slice expected.to_slice byteNe
  have equal : (tweakable_hash.Node.Insts.CoreCmpPartialEqNode n).eq candidate expected
      ⦃ b => b ↔ candidate = expected ⦄ := by
    change core.array.equality.PartialEqArray.eq _ _ _ ⦃ _ => _ ⦄
    simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.from_val, Slice.eq_iff, Array.eq_iff, Slice.length, Array.length] using slices
  apply spec_mono (core.cmp.PartialEq.ne.trait_default.spec _ candidate expected equal)
  intro b hb
  exact hb.trans (not_congr (Array.eq_iff candidate expected))

end SphincsVerification
