import Generated.Verifier.Funs

open Aeneas Aeneas.Std SphincsRust

namespace SphincsVerification

abbrev forsParams := params.LeanSphincs.Insts.Sphincs_verifierForsForsKeccakTweakableHashCompressedAddress18CompressedAddressPublicSeed18Node18CodewordArrayU822
abbrev treeParams := params.LeanSphincs.Insts.Sphincs_verifierHypertreeHypertreeKeccakTweakableHashCompressedAddress18LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822

private theorem checked_val (z : UScalar ty) :
    UScalar.tryMk ty z.val = .ok z := by
  have bound : z.val < 2^ty.numBits := z.bv.isLt
  simp only [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, bound, decide_true, ↓reduceDIte,
    Result.ofOption]
  congr 1

theorem checked_add (x y z : UScalar ty) (h : x.val + y.val = z.val) :
    (x + y : Result (UScalar ty)) = Result.ok z := by
  change UScalar.tryMk ty _ = _
  rw [h, checked_val]

theorem checked_mul (x y z : UScalar ty) (h : x.val * y.val = z.val) :
    (x * y : Result (UScalar ty)) = Result.ok z := by
  change UScalar.tryMk ty _ = _
  rw [h, checked_val]

private abbrev heights := Std.Array.to_slice (Std.Array.make 3#usize [5#u32, 5#u32, 18#u32])

theorem layer_heights : treeParams.LAYER_HEIGHTS = .ok heights := by
  change Result.ok params.LeanSphincs.Insts.Sphincs_verifierHypertreeHypertreeKeccakTweakableHashCompressedAddress18LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822.LAYER_HEIGHTS = _
  simp [global_simps, heights]

theorem total_height : hypertree.total_height treeParams = .ok 28#u32 := by
  unfold hypertree.total_height
  have advance (sum h next : U32) (i j : Usize) (inside : i.val < 3)
      (height : heights.val[i.val]? = some h)
      (add : sum.val + h.val = next.val) (inc : i.val + 1 = j.val) :
      hypertree.total_height_loop treeParams sum i = hypertree.total_height_loop treeParams next j := by
    rw [hypertree.total_height_loop, layer_heights, bind_ok]
    have cmp : i < heights.len := by change i.val < 3; exact inside
    simp only [ite_eq_left cmp]
    have access : heights.index_usize i = .ok h := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, height]
    rw [access, bind_ok, checked_add _ _ _ add, bind_ok, checked_add i 1#usize j inc, bind_ok]
  rw [advance 0#u32 5#u32 5#u32 0#usize 1#usize (by decide) (by rfl) rfl rfl,
      advance 5#u32 5#u32 10#u32 1#usize 2#usize (by decide) (by rfl) rfl rfl,
      advance 10#u32 18#u32 28#u32 2#usize 3#usize (by decide) (by rfl) rfl rfl,
      hypertree.total_height_loop, layer_heights, bind_ok]
  have stop : ¬ 3#usize < heights.len := by decide
  simp [stop]

theorem fors_height : forsParams.HEIGHT = .ok 10#u32 := by
  change Result.ok _ = _
  simp [global_simps]

theorem fors_trees : forsParams.TREES = .ok 16#u32 := by
  change Result.ok _ = _
  simp [global_simps]

theorem fors_bytes : message_digest.DigestSplit.FORS_BYTES forsParams treeParams = .ok 20#usize := by
  unfold message_digest.DigestSplit.FORS_BYTES message_digest.DigestSplit.FORS_BITS
  rw [fors_trees, bind_ok, fors_height]
  simp only [lift, bind_ok]
  rw [checked_mul _ _ 160#usize (by scalar_tac), bind_ok]
  simp [core.num.Usize.div_ceil, UScalar.div_ceil]
  rfl

theorem leaf_bits : message_digest.DigestSplit.LEAF_BITS forsParams treeParams = .ok 5#usize := by
  unfold message_digest.DigestSplit.LEAF_BITS
  rw [layer_heights, bind_ok]
  have index : heights.index_usize 0#usize = .ok 5#u32 := by
    simp [Slice.index_usize, heights, Std.Array.to_slice, Std.Array.make]
  rw [index, bind_ok]
  congr 1
  scalar_tac

theorem tree_bits : message_digest.DigestSplit.TREE_BITS forsParams treeParams = .ok 23#usize := by
  unfold message_digest.DigestSplit.TREE_BITS
  rw [total_height, bind_ok]
  simp only [lift, bind_ok, leaf_bits]
  change UScalar.sub _ _ = _
  simp [UScalar.sub]
  apply UScalar.val_eq_imp
  change 23 % 2 ^ System.Platform.numBits = 23
  cases System.Platform.numBits_eq <;> simp_all

theorem tree_bytes : message_digest.DigestSplit.TREE_BYTES forsParams treeParams = .ok 3#usize := by
  unfold message_digest.DigestSplit.TREE_BYTES
  rw [tree_bits, bind_ok]
  simp [core.num.Usize.div_ceil, UScalar.div_ceil]
  rfl

theorem leaf_bytes : message_digest.DigestSplit.LEAF_BYTES forsParams treeParams = .ok 1#usize := by
  unfold message_digest.DigestSplit.LEAF_BYTES
  rw [leaf_bits, bind_ok]
  simp [core.num.Usize.div_ceil, UScalar.div_ceil]
  rfl

theorem digest_bytes : message_digest.DigestSplit.DIGEST_BYTES forsParams treeParams = .ok 24#usize := by
  unfold message_digest.DigestSplit.DIGEST_BYTES
  rw [fors_height, bind_ok]
  simp only [massert, show 10#u32 ≤ core.num.U32.BITS by decide, ↓reduceIte, bind_ok, total_height,
    show 28#u32 ≤ core.num.U64.BITS by decide, fors_bytes, tree_bytes, leaf_bytes]
  rw [checked_add _ _ 23#usize rfl, bind_ok, checked_add _ _ 24#usize rfl]

end SphincsVerification
