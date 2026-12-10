import SphincsVerification.Message
import SphincsVerification.ForsRecovery

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev profile := params.LeanSphincs.Insts.Sphincs_verifierVerifierSphincsParametersCompressedAddressKeccakTweakableHashCompressedAddress18LeanSphincsLeanSphincsArrayU836FramedKeccakMessageDigestLeanSphincsLeanSphincsLeanSphincs1836ArrayU822PublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822Randomizer18FramedDigestCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822
abbrev selectIndex := verifier.verify.closure.Insts.CoreOpsFunctionFnTupleU32U32 profile sliceReader RustModel.hasher RustModel.transcript
abbrev referenceDigest (r : Node18) (pk : RustModel.Key) (msg : Std.Array U8 36#usize) :=
  runSpec (Spec.digest (RustModel.bytes r.val) (RustModel.bytes pk.seed.val)
    (RustModel.bytes pk.root.val) (RustModel.bytes msg.val))

theorem digest_bounds (r : Node18) (pk : RustModel.Key) (msg : Std.Array U8 36#usize) :
    let ref := referenceDigest r pk msg
    ref.1 < 2^28 ∧ ref.2 = (List.range Spec.K).map (fun c => ref.2.getD c 0) ∧
      ∀ c < Spec.K, ref.2.getD c 0 < 2^Spec.A := by
  dsimp only
  unfold referenceDigest Spec.digest
  rw [run_bind]
  simp only [runSpec,simulateQ_pure,Id.run_pure]
  refine ⟨?_,?_,?_⟩
  · omega
  · apply List.ext_getElem
    · simp
    · intro i h _
      simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ h]
  · intro c hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc),List.getElem_map]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem entry_indices (d : message_digest.FramedDigest) (indices : List Nat)
    (eqs : ∀ c : U32, c.val < Spec.K →
      message_digest.DigestSplit.fors_leaf_index forsParams treeParams d.to_slice c ⦃ i => i.val = indices.getD c.val 0 ⦄)
    (small : ∀ c < Spec.K, indices.getD c 0 < 2^Spec.A) :
    ForsIndices selectIndex d (fun c => indices.getD c 0) := by
  intro c hc
  have operation : selectIndex.call d c = message_digest.DigestSplit.fors_leaf_index forsParams treeParams d.to_slice c := by
    change (Std.bind (lift d.to_slice) _) = _
    simp [lift]
  rw [operation]
  apply spec_mono (eqs c hc)
  intro i eq
  exact ⟨eq,eq ▸ small _ hc⟩

theorem randomizer_read (reader : Slice U8) (enough : 18 ≤ reader.val.length) :
    message_digest.Randomizer.read 18#usize sliceReader reader ⦃ opt rest => ∃ r, opt = some r ∧
      r.val = reader.val.take 18 ∧ rest.val = reader.val.drop 18 ⦄ := by
  unfold message_digest.Randomizer.read
  apply spec_bind (read_into_success 18#usize reader _ enough)
  rintro ⟨_,rest,field⟩ ⟨rfl,hr,hf⟩
  dsimp! only [Prod.casesOn, SphincsRust.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  simp [hr,hf]

theorem index_fits (index : U64) (small : index.val < 2^28) :
    core.num.U64.checked_shr index 28#u32 = .ok (some 0#u64) := by
  unfold core.num.U64.checked_shr
  simp only [show (28#u32).val < 64 by decide,↓reduceIte]
  congr 2
  apply UScalar.val_eq_imp
  change index.val >>> 28 = 0
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt small]

end SphincsVerification
