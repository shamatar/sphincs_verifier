import SphincsVerification.Constants
import SphincsVerification.Wots

open Aeneas Aeneas.Std WP SphincsRust

namespace SphincsVerification

theorem wots_valid : wots.Parameters.ARE_VALID ethereumWots = .ok () := by
  unfold wots.Parameters.ARE_VALID
  simp [global_simps, massert, core.num.U32.ilog2, lift, core.num.U32.is_power_of_two, UScalar.is_power_of_two]
  have power : Nat.isPowerOfTwo 16 := by decide +kernel
  simp only [power, ↓reduceIte,bind_ok]
  have small : (UScalar.cast .Usize 36#u32 * UScalar.cast .Usize (⟨4#32⟩ : U32) : Result Usize) = .ok 144#usize := by
    apply checked_mul
    rw [U32.cast_Usize_val_eq,U32.cast_Usize_val_eq]
    rfl
  have total : (8#usize * 32#usize : Result Usize) = .ok 256#usize := checked_mul _ _ _ rfl
  rw [small,bind_ok,total,bind_ok]
  have fit : (144#usize).val ≤ (256#usize).val := by decide
  simp only [fit,↓reduceIte,bind_ok]
  have minus : (UScalar.cast .U64 16#u32 - 1#u64 : Result U64) = .ok 15#u64 := by rfl
  have times : (UScalar.cast .U64 36#u32 * 15#u64 : Result U64) = .ok 540#u64 := by
    apply checked_mul
    rw [U32.cast_U64_val_eq]
    rfl
  simp [minus,times,U32.rMax]

theorem fors_valid : fors.Parameters.ARE_VALID forsParams = .ok () := by
  unfold fors.Parameters.ARE_VALID
  simp [global_simps, massert, lift]
  have sh : (UScalar.cast .U64 16#u32 <<< 10#u32 : Result U64) = .ok 16384#u64 := by rfl
  have sh2 : (1#u64 <<< core.num.U32.BITS : Result U64) = .ok 4294967296#u64 := by rfl
  simp [sh,sh2]

end SphincsVerification
