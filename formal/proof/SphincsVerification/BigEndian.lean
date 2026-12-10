import SphincsVerification.Bits
import Proof.Spec.BridgeSign

open Aeneas Aeneas.Std WP leanSphincs

namespace SphincsVerification

private def streamBit (bs : List U8) (p : Nat) :=
  (bs[p / 8]?.getD 0#u8).bv.getLsbD (7 - p % 8)

private theorem push_bit (a : BitVec 64) (b : BitVec 8) (shift i : Nat) (hs : shift < 8) (hi : i < 64) :
    ((a <<< 1) ||| ((b >>> shift) &&& 1).zeroExtend 64).getLsbD i =
      if i = 0 then b.getLsbD shift else a.getLsbD (i - 1) := by
  cases i with
  | zero => simp; omega
  | succ i => simp [hi, BitVec.getLsbD_eq_getElem (by omega : i < 64)]

private theorem readField_bit (bs : List U8) (start : Nat) (a : BitVec 64)
    (width i : Nat) (hi : i < 64) :
    (readField bs start a width).getLsbD i =
      if i < width then streamBit bs (start + (width - 1 - i)) else a.getLsbD (i - width) := by
  induction width generalizing start a with
  | zero => simp [readField]
  | succ w ih =>
    rw [readField, ih]
    by_cases less : i < w
    · have more : i < w + 1 := by omega
      simp only [ite_eq_left less, ite_eq_left more]
      congr 1
      omega
    · simp only [ite_eq_right less]
      rw [push_bit _ _ _ _ (by omega) (by omega)]
      by_cases eq : i = w
      · subst i; simp [streamBit]
      · have gt : ¬ i < w + 1 := by omega
        have nz : i - w ≠ 0 := by omega
        simp only [ite_eq_right nz, ite_eq_right gt]
        congr 1

theorem byte_of_word (bs : Spec.Bytes) (j : Nat) (h : j < bs.length) :
    (Spec.toNat bs / 256 ^ (bs.length - (j + 1))) % 256 = bs[j].toNat := by
  rw [← Spec.sign_toNat_take, List.take_succ_eq_append_getElem h, Spec.sign_toNat_append]
  simp only [List.length_singleton, pow_one]
  have single : Spec.toNat [bs[j]] = bs[j].toNat := by simp [Spec.toNat]
  rw [single]
  have := bs[j].toNat_lt
  omega

private theorem streamBit_word (bs : List U8) (pos : Nat) (bound : pos < 8 * bs.length) :
    streamBit bs pos =
      (Spec.toNat (bs.map fun b => UInt8.ofBitVec b.bv)).testBit (8 * bs.length - 1 - pos) := by
  let bytes := bs.map fun b => UInt8.ofBitVec b.bv
  let j := pos / 8
  have h : j < bs.length := by dsimp [j]; omega
  have in_bytes : j < bytes.length := by simp [bytes, h]
  have hb := byte_of_word bytes j in_bytes
  have hv : bytes[j].toNat = bs[j].val := by simp only [bytes, List.getElem_map]; rfl
  rw [hv] at hb
  unfold streamBit
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  change bs[j].val.testBit (7 - pos % 8) = (Spec.toNat bytes).testBit _
  rw [← hb, ← Spec.sign_two_pow_mul]
  change ((_ % 2^8).testBit _) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have hbit : 7 - pos % 8 < 8 := by omega
  simp only [hbit, decide_true, Bool.true_and]
  congr 1
  simp [bytes, j]
  omega

/-- Every in-bounds Rust field equals division and reduction of the reference's
big-endian integer. The bound on the end offset discharges Rust pointer-width arithmetic. -/
theorem read_bits_word (s : Slice U8) (pos : Usize) (width : U32) (hw : width.val ≤ 64)
    (fits : pos.val + width.val ≤ Usize.max) (inside : pos.val + width.val ≤ 8 * s.val.length) :
    SphincsRust.bits.read_bits_be s pos width ⦃ out =>
      out.val = Spec.toNat (s.val.map fun b => UInt8.ofBitVec b.bv) /
        2 ^ (8 * s.val.length - (pos.val + width.val)) % 2 ^ width.val ⦄ := by
  apply spec_mono (read_bits_correct s pos width hw fits inside)
  intro out result
  apply Nat.eq_of_testBit_eq
  intro i
  change out.bv.getLsbD i = _
  rw [result, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases small : i < 64
  · rw [readField_bit _ _ _ _ _ small]
    by_cases live : i < width.val
    · simp [live]
      rw [streamBit_word _ _ (by omega)]
      congr 1
      omega
    · simp [live]
  · have past : ¬ i < width.val := by omega
    simp [past, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i)]

end SphincsVerification
