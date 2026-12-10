import SphincsVerification.Digest

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private theorem tree_field (bs : Spec.Bytes) (length : bs.length = 32) :
    Spec.toNat bs / 2^72 % 2^23 = Spec.toNat ((bs.drop 20).take 3) % 2^23 := by
  have top := Spec.sign_toNat_take bs 23
  rw [length] at top
  have split := Spec.sign_toNat_append ((bs.take 23).take 20) ((bs.take 23).drop 20)
  rw [List.take_append_drop, List.drop_take] at split
  have size : ((bs.drop 20).take 3).length = 3 := by simp [length]
  change Spec.toNat (bs.take 23) = _ * 256 ^ ((bs.drop 20).take 3).length + _ at split
  rw [size, top] at split
  norm_num at split
  omega

private theorem leaf_field (bs : Spec.Bytes) (length : bs.length = 32) :
    Spec.toNat bs / 2^64 % 32 = (bs.getD 23 0).toNat % 32 := by
  have idx : 23 < bs.length := by omega
  have b := byte_of_word bs 23 idx
  rw [length] at b
  rw [List.getD_eq_getElem _ _ idx, ← b]
  omega

/-- The index computed by both bit reads is the 28-bit index in Ethereum's digest. -/
theorem hypertree_leaf_index (d : Slice U8) (len : d.val.length = 32) :
    message_digest.DigestSplit.hypertree_leaf_index forsParams treeParams d ⦃ out =>
      out.val = Spec.toNat (((RustModel.bytes d.val).drop 20).take 3) % 2^23 * 2^5 +
        ((RustModel.bytes d.val).getD 23 0).toNat % 2^5 ⦄ := by
  have enough : d.len ≥ 24#usize := by change 24 ≤ d.val.length; omega
  unfold message_digest.DigestSplit.hypertree_leaf_index
  simp only [digest_bytes, bind_ok, massert, enough, ↓reduceIte, fors_bytes, tree_bytes, tree_bits, leaf_bits, lift]
  iterate 4 step
  have width23 : UScalar.cast .U32 23#usize = 23#u32 := by scalar_tac
  have width5 : UScalar.cast .U32 5#usize = 5#u32 := by scalar_tac
  rw [width23, width5]
  have tstart : i6.val = 161 := by omega
  apply spec_bind (read_bits_word d i6 23#u32 (by decide) (by scalar_tac) (by
    change i6.val + 23 ≤ 8 * d.val.length
    omega))
  intro tree ht
  step
  have lstart : i9.val = 187 := by omega
  apply spec_bind (read_bits_word d i9 5#u32 (by decide) (by scalar_tac) (by
    change i9.val + 5 ≤ 8 * d.val.length
    omega))
  intro leaf hl
  simp only [len, tstart, lstart] at ht hl
  let bs := RustModel.bytes d.val
  have hbs : bs.length = 32 := by simp [bs, RustModel.bytes, len]
  change tree.val = Spec.toNat bs / 2^72 % 2^23 at ht
  change leaf.val = Spec.toNat bs / 2^64 % 32 at hl
  have smallTree : tree.val < 2^23 := ht ▸ Nat.mod_lt _ (by decide)
  have smallLeaf : leaf.val < 2^5 := hl ▸ Nat.mod_lt _ (by decide)
  step
  change (i11.val ||| leaf.val) = _
  have fits : tree.val <<< 5 < U64.size := by
    simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    rw [Nat.shiftLeft_eq]
    omega
  rw [i11_post, Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt smallLeaf,
    Nat.shiftLeft_eq, ht, hl, tree_field bs hbs, leaf_field bs hbs]
  rfl

end SphincsVerification
