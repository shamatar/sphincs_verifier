import SphincsVerification.ForsRoots
import SphincsVerification.ForsCheck

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private theorem absorb_fors (seed : Node18) (key : Address22 address.ForsKeyPair) (t k : Nat)
    (rep : Represents key (keypairFields 0 t k))
    (fn : core.ops.function.Fn α U32 U32) (closure : α) (indexAt : Nat → Nat) (indices : ForsIndices fn closure indexAt)
    (blocks : List (List U8)) (size : ∀ v ∈ blocks, v.length = 198) (count : blocks.length = Spec.K)
    (reader : Slice U8) (tail_ : List U8) (input : reader.val = blocks.flatten ++ tail_) (s : Sequence)
    (todo_ : s.remaining.val = 16) :
    fors.absorb_roots forsParams sliceReader RustModel.hasher RustModel.transcript fn seed key closure reader [] s
      ⦃ tag rest st seq back => tag = .Ok () ∧ rest.val = tail_ ∧ st = [] ∧
        seq.transcript = s.transcript ++ openingRoots seed t k indexAt blocks 0 ∧ seq.remaining = 0#u32 ∧
        ∀ other, (back other).transcript = other.transcript ⦄ := by
  unfold fors.absorb_roots
  have zero : forsParams.tweakable_hashTweakableHashInst.HashNodeInst.coredefaultDefaultInst.default =
      .ok (Std.Array.repeat 18#usize 0#u8) := by rfl
  rw [zero,bind_ok,fors_trees,bind_ok]
  apply spec_bind (fors_roots seed _ key t k rep fn closure indexAt indices blocks size tail_ reader input s
    ⟨0#u32,16#u32⟩ (by decide) (by simpa [Spec.K] using count) (by simpa [Spec.K,count] using todo_) id)
  rintro ⟨tag,rest,st,data,i,b,pd,back⟩ ⟨rfl,hr,rfl,hd,rfl,hf,rfl⟩
  simp [hr,hd]

/-- The extracted FORS verifier consumes all 16 openings and returns the same
public key as Ethereum for the 16 selected indices. -/
theorem fors_slice (seed : Node18) (key : Address22 address.ForsKeyPair) (t k : Nat)
    (rep : Represents key (keypairFields 0 t k))
    (fn : core.ops.function.Fn α U32 U32) (closure : α) (indexAt : Nat → Nat) (indices : ForsIndices fn closure indexAt)
    (reader : Slice U8) (sig tail_ : List U8) (size : sig.length = 3168) (input : reader.val = sig ++ tail_) :
    fors.recover_public_key forsParams sliceReader RustModel.hasher RustModel.transcript fn seed key closure reader [] []
      ⦃ tag rest st trans => ∃ root, tag = .Ok root ∧ rest.val = tail_ ∧ st = [] ∧ trans = [] ∧
        RustModel.bytes root.val = runSpec (Spec.forsPkFromSig (RustModel.bytes seed.val) t k
          ((List.range Spec.K).map indexAt) (RustModel.bytes sig)) ⦄ := by
  obtain ⟨blocks,count,sizes,flat⟩ := split_blocks 198 16 sig (by omega)
  have contents : blocks.flatten = sig := by simpa [← size] using flat
  obtain ⟨⟨_,_⟩,checked,rfl⟩ := result_witness (fors_index_check fn closure
    (fun c hc => spec_mono (indices c hc) (fun _ h => h.2)) ⟨0#u32,16#u32⟩ (by decide))
  obtain ⟨ad,adEq,adRep⟩ := result_witness (address_fors_roots key _ rep)
  change RustModel.bytes ad.bytes.val = Spec.adrs 0 t Spec.FORS_ROOTS k at adRep
  let s : Sequence := ⟨RustModel.bytes seed.val ++ RustModel.bytes ad.bytes.val,16#u32,false,()⟩
  obtain ⟨⟨_,rest,_,seq,back⟩,absEq,rfl,hr,rfl,data,done_,restore⟩ := result_witness
    (absorb_fors seed key t k rep fn closure indexAt indices blocks sizes count reader tail_ (contents ▸ input) s rfl)
  obtain ⟨⟨out,reset⟩,finEq,hout,fresh⟩ := result_witness (sequence_finish seq done_)
  have refEq := reference_fors seed t k indexAt blocks count sizes
  rw [contents] at refEq
  unfold fors.recover_public_key
  rw [fors_valid,bind_ok,fors_trees,bind_ok,checked,bind_ok]
  simp only [adEq,massert,bind_ok,sequence_begin]
  dsimp! only [Prod.casesOn]
  rw [absEq,bind_ok]
  dsimp! only [Prod.casesOn]
  rw [finEq,bind_ok]
  simp [restore,fresh,hout,data,s,adRep,hr,refEq,openingRoots]

end SphincsVerification
