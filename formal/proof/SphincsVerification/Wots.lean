import SphincsVerification.BigEndian

open Aeneas Aeneas.Std WP leanSphincs

namespace SphincsVerification

/-- The four-bit slice read at chain `chain` yields exactly Ethereum's arithmetic
digit of the 256-bit codeword (the expression in `Spec.digits`). -/
theorem wots_digit_agrees (bytes : Slice U8) (chain : Nat) (pos : Usize)
    (length : bytes.val.length = 32) (valid : chain < Spec.V) (offset : pos.val = chain * 4) :
    SphincsRust.bits.read_bits_be bytes pos 4#u32 ⦃ out =>
      out.val = Spec.toNat (bytes.val.map fun b => UInt8.ofBitVec b.bv) /
        2 ^ (256 - 4 * (chain + 1)) % 16 ⦄ := by
  have hc : chain < 36 := valid
  have spec := read_bits_word bytes pos 4#u32 (by decide) (by scalar_tac) (by
    change pos.val + 4 ≤ 8 * bytes.val.length
    omega)
  apply spec_mono spec
  intro out equal
  rw [show 256 - 4 * (chain + 1) = 252 - chain * 4 by omega]
  simpa [length, offset] using equal

abbrev ethereumWots := SphincsRust.params.LeanSphincs.Insts.Sphincs_verifierWotsWotsPlusCKeccakTweakableHashCompressedAddress18CompressedAddressPublicSeed18Node18CodewordArrayU822

/-- The public Rust trait method for the Ethereum configuration returns the same digit
as Ethereum's specification for each chain of an arbitrary Keccak codeword. -/
theorem ethereum_wots_digit (codeword : Std.Array U8 32#usize) (chain : U32)
    (valid : chain.val < Spec.V) :
    ethereumWots.digit codeword chain ⦃ out =>
      out.val = Spec.toNat (codeword.val.map fun b => UInt8.ofBitVec b.bv) /
        2 ^ (256 - 4 * (chain.val + 1)) % 16 ⦄ := by
  change SphincsRust.wots.WotsPlusC.digit.default ethereumWots _ _ ⦃ _ => _ ⦄
  unfold SphincsRust.wots.WotsPlusC.digit.default
  have len : ethereumWots.CHAIN_LENGTH = .ok 16#u32 := by
    change Result.ok _ = _
    simp [global_simps]
  rw [len, bind_ok]
  have log : core.num.U32.ilog2 16#u32 = .ok 4#u32 := by
    simp [core.num.U32.ilog2, massert]
    rfl
  rw [log, bind_ok]
  simp only [lift, bind_ok]
  have hc : chain.val < 36 := valid
  have h1 : (UScalar.cast .Usize chain).val = chain.val := by scalar_tac
  have h2 : (UScalar.cast .Usize 4#u32).val = 4 := by scalar_tac
  step
  rw [h1, h2] at bit_offset_post
  simp only [SphincsRust.tweakable_hash.Codeword.Insts.CoreConvertAsRefSliceU8.as_ref, bind_ok]
  apply spec_bind (wots_digit_agrees (Std.Array.to_slice codeword) chain.val bit_offset
    (by simp [Std.Array.to_slice]) valid bit_offset_post)
  intro digit h
  simp only [WP.spec_ok]
  have bounded : digit.val < 16 := h ▸ Nat.mod_lt _ (by decide)
  have castEq : (UScalar.cast .U32 digit).val = digit.val := by scalar_tac
  rw [castEq]
  simpa [Std.Array.to_slice] using h

end SphincsVerification
