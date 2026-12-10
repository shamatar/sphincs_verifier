import SphincsVerification.Interpret
import Proof.Spec.BridgeVerify

open Aeneas Aeneas.Std leanSphincs

namespace SphincsVerification

/-- Decompose the exact prefix consumed by a loop into equally sized fields. -/
theorem split_blocks (width count : Nat) (data : List α) (enough : count*width ≤ data.length) :
    ∃ blocks : List (List α), blocks.length = count ∧ (∀ b ∈ blocks, b.length = width) ∧
      blocks.flatten = data.take (count*width) := by
  induction count generalizing data with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    have live : width ≤ data.length := by rw [Nat.succ_mul] at enough; omega
    obtain ⟨rest,len,sizes,flat⟩ := ih (data.drop width) (by rw [List.length_drop]; rw [Nat.succ_mul] at enough; omega)
    refine ⟨data.take width :: rest,by simp [len],?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hr
      · simp [live]
      · exact sizes b hr
    · rw [List.flatten_cons, flat, List.take_drop, ← List.take_append_drop width (data.take ((n+1)*width))]
      simp [List.take_take, Nat.succ_mul, List.drop_take]

theorem reference_chunks (blocks : List (List U8)) (n : Nat) (pos : 0 < n)
    (sizes : ∀ b ∈ blocks, b.length = n) :
    Spec.chunks (RustModel.bytes blocks.flatten) n = blocks.map RustModel.bytes := by
  have mapped : RustModel.bytes blocks.flatten = (blocks.map RustModel.bytes).flatten := by
    simp [RustModel.bytes,List.map_flatten]
    rfl
  rw [mapped,Spec.chunks,Spec.toChunks_flatten pos]
  intro b hb
  obtain ⟨b',hm,rfl⟩ := List.mem_map.mp hb
  simpa [RustModel.bytes] using sizes _ hm

end SphincsVerification
