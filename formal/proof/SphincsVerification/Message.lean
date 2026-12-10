import SphincsVerification.Framing
import SphincsVerification.TreeIndex

open Aeneas Aeneas.Std WP SphincsRust leanSphincs OracleComp OracleSpec

namespace SphincsVerification

/-- The complete message-hash phase, including the hypertree index and every
FORS index, agrees with the interpreted result of Ethereum's `Spec.digest`. -/
theorem message_digest_agrees (r : Std.Array U8 18#usize) (pk : RustModel.Key) (msg : Std.Array U8 36#usize) :
    hashMessage r pk msg [] ⦃ d state =>
      let ref := Id.run (simulateQ EthereumModel.keccak (Spec.digest (RustModel.bytes r.val)
        (RustModel.bytes pk.seed.val) (RustModel.bytes pk.root.val) (RustModel.bytes msg.val)))
      state = [] ∧
      (message_digest.DigestSplit.hypertree_leaf_index forsParams treeParams d.to_slice ⦃ i => i.val = ref.1 ⦄) ∧
      ∀ c : U32, c.val < Spec.K →
        message_digest.DigestSplit.fors_leaf_index forsParams treeParams d.to_slice c ⦃ j => j.val = ref.2.getD c.val 0 ⦄ ⦄ := by
  apply spec_mono (hash_message r pk msg)
  rintro ⟨d,state⟩ ⟨hash, reset⟩
  simp only [uncurry'_pair]
  have length : d.to_slice.val.length = 32 := by simp [Std.Array.to_slice]
  let input := RustModel.bytes r.val ++ RustModel.bytes pk.seed.val ++
    RustModel.bytes pk.root.val ++ Spec.FRAME ++ RustModel.bytes msg.val
  have eq : RustModel.bytes d.val = RustModel.hash256 input := by
    simpa [input, RustModel.keyBytes, List.append_assoc] using hash
  have split : Id.run (simulateQ EthereumModel.keccak (Spec.digest (RustModel.bytes r.val)
      (RustModel.bytes pk.seed.val) (RustModel.bytes pk.root.val) (RustModel.bytes msg.val))) =
      (Spec.toNat (((RustModel.bytes d.val).drop 20).take 3) % 2^23 * 2^5 + ((RustModel.bytes d.val).getD 23 0).toNat % 2^5,
       (List.range Spec.K).map fun c => Spec.toNat ((RustModel.bytes d.val).take 20) / 2^(160-Spec.A*(c+1)) % 2^Spec.A) := by
    rw [eq]
    simp [Spec.digest, RustModel.hash256, input]
  rw [split]
  refine ⟨reset, ?_, ?_⟩
  · simpa [Std.Array.to_slice] using hypertree_leaf_index d.to_slice length
  intro c valid
  apply spec_mono (fors_leaf_index d.to_slice c length valid)
  intro j hj
  have inside : c.val < (List.range Spec.K).length := by simpa using valid
  simpa [List.getD, List.getElem?_eq_getElem inside, Std.Array.to_slice] using hj

end SphincsVerification
