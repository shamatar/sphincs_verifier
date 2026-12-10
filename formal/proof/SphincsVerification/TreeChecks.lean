import SphincsVerification.Constants

open Aeneas Aeneas.Std SphincsRust

namespace SphincsVerification

private abbrev hs := Std.Array.to_slice (Std.Array.make 3#usize [5#u32,5#u32,18#u32])

private theorem valid_heights : hypertree.Parameters.ARE_VALID_loop hs 0#usize = .ok () := by
  have advance (i j : Usize) (v : U32) (lt : i < hs.len) (access : hs.index_usize i = .ok v)
      (lo : v > 0#u32) (hi : v ≤ core.num.U32.BITS) (inc : i.val+1 = j.val) :
      hypertree.Parameters.ARE_VALID_loop hs i = hypertree.Parameters.ARE_VALID_loop hs j := by
    rw [hypertree.Parameters.ARE_VALID_loop]
    simp only [lt,↓reduceIte,access,bind_ok,massert,lo,hi,checked_add i 1#usize j inc]
  rw [advance 0#usize 1#usize 5#u32 (by decide) rfl (by decide) (by decide) rfl,
    advance 1#usize 2#usize 5#u32 (by decide) rfl (by decide) (by decide) rfl,
    advance 2#usize 3#usize 18#u32 (by decide) rfl (by decide) (by decide) rfl,
    hypertree.Parameters.ARE_VALID_loop]
  have stop : ¬ 3#usize < hs.len := by decide
  simp [stop]

theorem tree_valid : hypertree.Parameters.ARE_VALID treeParams = .ok () := by
  unfold hypertree.Parameters.ARE_VALID
  rw [layer_heights,bind_ok]
  have empty : core.slice.Slice.is_empty hs = .ok false := rfl
  have bound : hs.len ≤ UScalar.cast .Usize core.num.U32.MAX := by
    change 3 ≤ (UScalar.cast .Usize core.num.U32.MAX).val
    rw [U32.cast_Usize_val_eq]
    decide +kernel
  rw [empty,bind_ok]
  simp only [lift,massert,bound,bind_ok,Bool.false_eq_true,not_false_eq_true,↓reduceIte]
  have diff : (1#usize - 0#usize : Result Usize) = .ok 1#usize := by
    change UScalar.sub _ _ = _
    simp [UScalar.sub]
    apply UScalar.val_eq_imp
    change 1 % 2 ^ System.Platform.numBits = 1
    cases System.Platform.numBits_eq <;> simp_all
  have mul := checked_mul 8#usize 1#usize 8#usize rfl
  have shift : (1#usize <<< 8#usize : Result Usize) = .ok 256#usize := by
    have post : (1#usize <<< 8#usize : Result Usize) ⦃ x => x = 256#usize ⦄ := by
      have lt : (8#usize).val < System.Platform.numBits := by
        change 8 < System.Platform.numBits
        cases System.Platform.numBits_eq <;> omega
      step as ⟨x,h,_⟩
      apply UScalar.val_eq_imp
      rw [h,Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt]
      · rfl
      · simp only [Usize.size,Usize.numBits,UScalarTy.Usize_numBits_eq]
        cases System.Platform.numBits_eq <;> simp_all
    cases eq : (1#usize <<< 8#usize : Result Usize) <;> simp_all
  simp [global_simps,diff,mul,shift,valid_heights,total_height]

end SphincsVerification
