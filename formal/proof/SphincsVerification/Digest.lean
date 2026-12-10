import SphincsVerification.BigEndian
import SphincsVerification.Constants
import Verifier

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

/-- The Rust digest splitter agrees with the index assigned to tree `c` by `Spec.digest`. -/
theorem fors_leaf_index (d : Slice U8) (c : U32) (len : d.val.length = 32) (valid : c.val < Spec.K) :
    message_digest.DigestSplit.fors_leaf_index forsParams treeParams d c ⦃ out =>
      out.val = Spec.toNat ((RustModel.bytes d.val).take 20) /
        2 ^ (160 - Spec.A * (c.val + 1)) % 2 ^ Spec.A ⦄ := by
  have trees : c < 16#u32 := valid
  have enough : d.len ≥ 24#usize := by change 24 ≤ d.val.length; omega
  unfold message_digest.DigestSplit.fors_leaf_index
  rw [digest_bytes, bind_ok]
  simp only [massert, enough, ↓reduceIte, bind_ok]
  simp only [global_simps, trees, ↓reduceIte, bind_ok, lift, fors_bytes]
  have h1 : (UScalar.cast .Usize c).val = c.val := by scalar_tac
  have h2 : (UScalar.cast .Usize 10#u32).val = 10 := by scalar_tac
  step
  rw [h1, h2] at bit_offset_post
  step
  have sl : s.val.length = 20 := s_post1
  have hc : c.val < 16 := valid
  apply spec_bind (read_bits_word s bit_offset 10#u32 (by decide) (by scalar_tac) (by
    change bit_offset.val + 10 ≤ 8 * s.val.length
    omega))
  intro index h
  simp only [spec_ok]
  have bounded : index.val < 1024 := h ▸ Nat.mod_lt _ (by decide)
  have castEq : (UScalar.cast .U32 index).val = index.val := by scalar_tac
  rw [castEq, h, sl, bit_offset_post, s_post]
  simp [Spec.A, List.slice, RustModel.bytes, Nat.mul_add, Nat.mul_comm]

end SphincsVerification
