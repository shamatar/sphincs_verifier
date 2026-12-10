import SphincsVerification.LayerStep

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev profileHeights := Std.Array.to_slice (Std.Array.make 3#usize [5#u32,5#u32,18#u32])
private abbrev iterAt (n : Usize) : LayerIter := ⟨⟨profileHeights,n.val⟩,n⟩

private theorem iter_next (n m : Usize) (h : U32)
    (it : core.slice.iter.IteratorSliceIter.next (iterAt n).iter = .ok (some h,(iterAt m).iter))
    (inc : (n + 1#usize : Result Usize) = .ok m) :
    layerNext (iterAt n) = .ok (some (n,h),iterAt m) := by
  unfold layerNext core.iter.adapters.enumerate.IteratorEnumerate.next
  change (Std.bind (core.slice.iter.IteratorSliceIter.next (iterAt n).iter) _) = _
  rw [it,bind_ok]
  dsimp! only [Prod.casesOn]
  rw [inc,bind_ok]

abbrev LayerAgreement (verdict : Option Spec.Bytes) (tail_ : List U8) (res : LayerResult) : Prop :=
  res.2.2.1 = [] ∧ res.2.2.2 = [] ∧ match verdict with
  | none => res.1 = .Err .WotsTargetSumMismatch
  | some bytes => ∃ root, res.1 = .Ok root ∧ RustModel.bytes root.val = bytes ∧ res.2.1.val = tail_

private theorem layer_cons (seed msg : Node18) (index : U64) (level : Usize) (height : U32)
    (valid : level.val < Spec.LAYERS.length) (iter next : LayerIter)
    (advance : layerNext iter = .ok (some (level,height),next))
    (reader : Slice U8) (sig tail_ finalTail : List U8) (len : sig.length = 652 + height.val*18)
    (bytes : reader.val = sig ++ tail_) (later : Spec.Bytes → Option Spec.Bytes)
    (cont : ∀ root : Node18, ∀ rest : Slice U8, rest.val = tail_ →
      WP.spec (layerLoop next seed index rest [] [] root) (LayerAgreement (later (RustModel.bytes root.val)) finalTail)) :
    WP.spec (layerLoop iter seed index reader [] [] msg)
      (LayerAgreement ((layerVerdict seed index.val level.val (RustModel.bytes msg.val) sig).bind later) finalTail) := by
  apply layer_advance seed msg index level height valid iter next advance reader sig tail_ len bytes
  · intro h rest
    simp [LayerAgreement,h]
  · intro root rest h readerEq
    simpa [h] using cont root rest readerEq

def hypertreeVerdict (seed : Node18) (index : Nat) (msg : Spec.Bytes) (s0 s1 s2 : List U8) : Option Spec.Bytes := do
  let r0 ← layerVerdict seed index 0 msg s0
  let r1 ← layerVerdict seed index 1 r0 s1
  layerVerdict seed index 2 r1 s2

theorem recover_hypertree (seed msg : Node18) (index : U64) (reader : Slice U8)
    (s0 s1 s2 tail_ : List U8) (len0 : s0.length = 742) (len1 : s1.length = 742) (len2 : s2.length = 976)
    (input : reader.val = s0 ++ (s1 ++ (s2 ++ tail_))) :
    WP.spec (hypertree.recover_layers ethereumWots sliceReader RustModel.hasher RustModel.transcript positions
      seed msg profileHeights index reader [] [])
      (LayerAgreement (hypertreeVerdict seed index.val (RustModel.bytes msg.val) s0 s1 s2) tail_) := by
  unfold hypertree.recover_layers
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  unfold hypertreeVerdict
  apply layer_cons seed msg index 0#usize 5#u32 (by decide) (iterAt 0#usize) (iterAt 1#usize)
    (iter_next _ _ _ (by rfl) (checked_add _ _ _ rfl)) reader s0 _ tail_ len0 input
  intro m1 r1 h1
  apply layer_cons seed m1 index 1#usize 5#u32 (by decide) _ (iterAt 2#usize)
    (iter_next _ _ _ (by rfl) (checked_add _ _ _ rfl)) r1 s1 _ tail_ len1 h1
  intro m2 r2 h2
  have endEq : ∀ v : Option Spec.Bytes, v.bind some = v := by intro v; cases v <;> rfl
  rw [← endEq (layerVerdict seed index.val 2 (RustModel.bytes m2.val) s2)]
  apply layer_cons seed m2 index 2#usize 18#u32 (by decide) (iterAt 2#usize) (iterAt 3#usize)
    (iter_next _ _ _ (by rfl) (checked_add _ _ _ rfl)) r2 s2 tail_ tail_ (by simpa using len2) h2 some
  intro m3 r3 h3
  have stop : layerNext (iterAt 3#usize) = .ok (none,iterAt 3#usize) := by
    unfold layerNext core.iter.adapters.enumerate.IteratorEnumerate.next
    change Std.bind (core.slice.iter.IteratorSliceIter.next (iterAt 3#usize).iter) _ = _
    have done_ : core.slice.iter.IteratorSliceIter.next (iterAt 3#usize).iter = .ok (none,(iterAt 3#usize).iter) := rfl
    rw [done_,bind_ok]
    rfl
  unfold layerNext at stop
  unfold layerLoop
  rw [hypertree.recover_layers_loop,stop,bind_ok]
  simp [LayerAgreement,h3]

end SphincsVerification
