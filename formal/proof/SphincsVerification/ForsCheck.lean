import SphincsVerification.ForsPath

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev indexPredicate (fn : core.ops.function.Fn α U32 U32) :=
  fors.recover_public_key.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool forsParams sliceReader RustModel.hasher RustModel.transcript fn

theorem fors_index_check (fn : core.ops.function.Fn α U32 U32) (closure : α)
    (bounds : ∀ c : U32, c.val < Spec.K → fn.call closure c ⦃ i => i.val < 1024 ⦄)
    (r : core.ops.range.Range U32) (end_ : r.end.val ≤ Spec.K) :
    core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
      (indexPredicate fn) r closure ⦃ yes _ => yes = true ⦄ := by
  rw [core.iter.traits.iterator.Iterator.all.default]
  by_cases live : r.start.val < r.end.val
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_some_spec r live)
    rintro ⟨_,rest⟩ ⟨rfl,hs,he⟩
    have good : (indexPredicate fn).call_mut closure r.start = .ok (true,closure) := by
      change fors.recover_public_key.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool.call_mut forsParams sliceReader RustModel.hasher RustModel.transcript fn closure r.start = _
      unfold fors.recover_public_key.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool.call_mut
      obtain ⟨i,got,small⟩ := result_witness (bounds r.start (by omega))
      rw [got,bind_ok,fors_height,bind_ok]
      have shift : (i >>> 10#u32 : Result U32) ⦃ x => x = 0#u32 ⦄ := by
        step as ⟨x,h,_⟩
        apply UScalar.val_eq_imp
        rw [h,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt small]
        rfl
      obtain ⟨_,e,rfl⟩ := result_witness shift
      rw [e,bind_ok]
      rfl
    dsimp! only [Prod.casesOn]
    change fors.recover_public_key.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool.call_mut forsParams sliceReader RustModel.hasher RustModel.transcript fn closure r.start = _ at good
    rw [good,bind_ok]
    dsimp! only [Prod.casesOn]
    exact fors_index_check fn closure bounds rest (he ▸ end_)
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    rintro ⟨_,rest⟩ ⟨rfl,rfl⟩
    simp
termination_by r.end.val-r.start.val
decreasing_by rw [hs,he]; omega

theorem reference_fors (seed : Node18) (t k : Nat) (indexAt : Nat → Nat)
    (blocks : List (List U8)) (count : blocks.length = Spec.K) (sizes : ∀ v ∈ blocks, v.length = 198) :
    runSpec (Spec.forsPkFromSig (RustModel.bytes seed.val) t k ((List.range Spec.K).map indexAt)
        (RustModel.bytes blocks.flatten)) =
      (RustModel.hash256 (RustModel.bytes seed.val ++ Spec.adrs 0 t Spec.FORS_ROOTS k ++
        (blocks.zipIdx.flatMap (fun (v,c) => openingRoot seed t k c (indexAt c) v)))).take Spec.N := by
  unfold Spec.forsPkFromSig
  rw [run_bind,run_mapM,run_th,reference_chunks blocks ((Spec.A+1)*Spec.N) (by decide) sizes]
  congr 3
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [count]
  · intro i hi hj
    simp [openingRoot, List.getElem_zipIdx, List.getElem_zip,runSpec]

end SphincsVerification
