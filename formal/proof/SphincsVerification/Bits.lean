import Generated.Verifier.Funs

open Aeneas Aeneas.Std Aeneas.Std.Result
open SphincsRust Aeneas.Std.WP

namespace SphincsVerification

/-- Append the bits from the requested range, most significant bit first.
    The accumulator has the same width as the returned Rust integer. -/
def readField (bytes : List U8) (start : Nat) (acc : BitVec 64) : Nat → BitVec 64
  | 0 => acc
  | n + 1 =>
    let byte := (bytes[start / 8]?.getD 0#u8).bv
    let bit := (byte >>> (7 - start % 8)) &&& 1
    readField bytes (start + 1) ((acc <<< 1) ||| bit.zeroExtend 64) n

theorem read_bits_loop_correct (r : core.ops.range.Range Usize) (bytes : Slice U8) (v : U64)
    (bound : r.end.val ≤ 8 * bytes.val.length) :
    bits.read_bits_be_loop r bytes v
      ⦃ out => out.bv = readField bytes.val r.start.val v.bv (r.end.val - r.start.val) ⦄ := by
  rw [bits.read_bits_be_loop]
  by_cases h : r.start.val < r.end.val
  · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r h)
    rintro ⟨o, rest⟩ ⟨rfl, hs, he⟩
    have hi : r.start.val / 8 < bytes.val.length := by omega
    iterate 7 step
    simp only [lift, bind_ok]
    apply spec_mono (read_bits_loop_correct rest bytes _ (he ▸ bound))
    intro result post
    rw [post]
    have len : r.end.val - r.start.val = (rest.end.val - rest.start.val) + 1 := by
      rw [he, hs]; omega
    rw [len, readField, hs]
    congr 1
    simp [i5_post1, bit_post1, i4_post1, i3_post, i2_post, i1_post, out_post,
      List.getElem?_eq_getElem hi]
  · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    rintro ⟨o, rest⟩ ⟨rfl, rfl⟩
    simp [Nat.sub_eq_zero_of_le (by omega : rest.end.val ≤ rest.start.val), readField]

termination_by r.end.val - r.start.val
decreasing_by rw [he, hs]; omega

/-- Every in-bounds field of at most 64 bits terminates and yields its big-endian value. -/
theorem read_bits_correct (bytes : Slice U8) (start : Usize) (width : U32)
    (hw : width.val ≤ 64) (hsize : start.val + width.val ≤ Usize.max)
    (hb : start.val + width.val ≤ 8 * bytes.val.length) :
    bits.read_bits_be bytes start width
      ⦃ out => out.bv = readField bytes.val start.val 0 width.val ⦄ := by
  unfold bits.read_bits_be
  have hw32 : width.val ≤ Usize.max := by omega
  step
  step
  step
  apply spec_mono (read_bits_loop_correct _ _ _ (by scalar_tac))
  intro result post
  simp only at post
  have hi : i.val = width.val := by scalar_tac
  simpa [i1_post, hi] using post

end SphincsVerification
