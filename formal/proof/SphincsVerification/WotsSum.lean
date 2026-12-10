import SphincsVerification.Wots

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

/-- Ethereum's digit expression applied to the full hash of a WOTS+C encoding. -/
def codewordDigit (codeword : Std.Array U8 32#usize) (i : Nat) :=
  Spec.toNat (codeword.val.map fun b => UInt8.ofBitVec b.bv) /
    2 ^ (256 - 4 * (i + 1)) % 16

private theorem sum_loop (r : core.ops.range.Range U32) (word : Std.Array U8 32#usize)
    (sum : U32) (stop : r.end.val ≤ Spec.V) (small : sum.val ≤ 15 * r.start.val)
    (ordered : r.start.val ≤ r.end.val) :
    wots.recover_public_key_loop ethereumWots r word sum ⦃ out => out.val = sum.val +
      ((List.range' r.start.val (r.end.val - r.start.val)).map (codewordDigit word)).sum ⦄ := by
  rw [wots.recover_public_key_loop]
  by_cases live : r.start.val < r.end.val
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_some_spec r live)
    rintro ⟨o, rest⟩ ⟨rfl, hs, he⟩
    apply spec_bind (ethereum_wots_digit word r.start (by omega))
    intro digit hd
    have cap : digit.val < 16 := hd ▸ Nat.mod_lt _ (by decide)
    have chainLength : ethereumWots.CHAIN_LENGTH = .ok 16#u32 := by
      change Result.ok _ = _
      simp [global_simps]
    rw [chainLength, bind_ok]
    have digitBound : digit < 16#u32 := cap
    simp only [massert, digitBound, ↓reduceIte, bind_ok]
    have maxChain : r.end.val ≤ 36 := stop
    step
    apply spec_mono (sum_loop rest word sum1 (he ▸ stop) (by omega) (by rw [he, hs]; omega))
    intro out post
    have len : r.end.val - r.start.val = (rest.end.val - rest.start.val) + 1 := by rw [hs, he]; omega
    rw [post, len, List.range'_succ, List.map_cons, List.sum_cons, hs, sum1_post]
    change digit.val = codewordDigit word r.start.val at hd
    omega
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    rintro ⟨o, rest⟩ ⟨rfl, rfl⟩
    simp [Nat.sub_eq_zero_of_le (by omega : rest.end.val ≤ rest.start.val)]
termination_by r.end.val - r.start.val
decreasing_by rw [he, hs]; omega

/-- The checked sum tested against T in the Rust verifier is exactly the reference sum. -/
theorem ethereum_wots_sum (word : Std.Array U8 32#usize) :
    wots.recover_public_key_loop ethereumWots ⟨0#u32, 36#u32⟩ word 0#u32 ⦃ out =>
      out.val = ((List.range Spec.V).map (codewordDigit word)).sum ⦄ := by
  apply spec_mono (sum_loop ⟨0#u32, 36#u32⟩ word 0#u32 (by decide) (by decide) (by decide))
  intro out h
  simpa [Spec.V, List.range_eq_range'] using h

end SphincsVerification
