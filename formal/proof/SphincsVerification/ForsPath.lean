import SphincsVerification.ForsReference
import SphincsVerification.Addresses
import SphincsVerification.Chain
import SphincsVerification.Valid

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private abbrev single := address.ForsLeaf.Insts.Sphincs_verifierAddressSingleNodeTweak
abbrev forsPair := address.ForsNode.Insts.Sphincs_verifierAddressNodePairTweak

abbrev forsParent (fn : core.ops.function.Fn α U32 U32) :=
  fors.absorb_roots.closure.Insts.CoreOpsFunctionFnPairU32U32AddressForsNodeClause0_Clause4_AddressLayoutClause0_Clause4_Clause4_Bytes
    forsParams sliceReader RustModel.hasher RustModel.transcript fn

def openingRoot (seed : Node18) (t k c i : Nat) (opening : List U8) : Spec.Bytes :=
  let node := Spec.forsNode (RustModel.bytes seed.val) t k c
  runSpec (do
    let first ← node 0 i ((RustModel.bytes opening).take Spec.N)
    Spec.climb node first i (Spec.chunks ((RustModel.bytes opening).drop Spec.N) Spec.N))

theorem fors_leaf_hash (seed secret : Node18) (a : Address22 address.ForsLeaf) :
    hashParams.th_single single RustModel.hasher seed a secret [] ⦃ out state =>
      state = [] ∧ RustModel.bytes out.val = (RustModel.hash256
        (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes secret.val)).take Spec.N ⦄ := by
  change tweakable_hash.TweakableHash.th_single.default hashParams single RustModel.hasher seed a secret [] ⦃ _ => _ ⦄
  unfold tweakable_hash.TweakableHash.th_single.default
  have zero : hashParams.HashNodeInst.coredefaultDefaultInst.default = .ok (Std.Array.repeat 18#usize 0#u8) := by rfl
  rw [zero,bind_ok]
  apply spec_bind (hash_single single seed secret _ a)
  rintro ⟨_,out⟩ ⟨rfl,h⟩
  simp [h]

theorem fors_path (seed leafHash : Node18) (key : Address22 address.ForsKeyPair) (t k c localIdx : Nat)
    (rep : Represents key (keypairFields 0 t k)) (combined : U32) (combinedEq : combined.val = c*2^10+localIdx)
    (fn : core.ops.function.Fn α U32 U32) (reader : Slice U8) (opening tail_ : List U8)
    (len : opening.length = 198) (input : reader.val = opening.drop 18 ++ tail_)
    (first : RustModel.bytes leafHash.val = (RustModel.hash256 (RustModel.bytes seed.val ++
      Spec.adrs 0 t Spec.FORS_TREE k 0 combined.val ++ RustModel.bytes (opening.take 18))).take Spec.N) :
    merkle.recover_root hashParams forsPair sliceReader RustModel.hasher (forsParent fn)
      seed key 10#u32 combined leafHash reader [] ⦃ tag rest state => ∃ root, tag = .Ok root ∧
        state = [] ∧ rest.val = tail_ ∧ RustModel.bytes root.val = openingRoot seed t k c localIdx opening ⦄ := by
  have pathLen : (opening.drop 18).length = 180 := by simp [len]
  obtain ⟨blocks,count,size,concat⟩ := split_blocks 18 10 (opening.drop 18) (by omega)
  have flat : blocks.flatten = opening.drop 18 := by simpa [List.take_of_length_le (by omega : (opening.drop 18).length ≤ 180)] using concat
  have combinedInput : reader.val = blocks.flatten ++ tail_ := by rwa [flat]
  apply spec_mono (recover_path forsPair seed (forsParent fn) key (fun z i => Spec.adrs 0 t Spec.FORS_TREE k z i)
    10#u32 combined leafHash reader (fun z i pos _ => by
      change address.AddressForsKeyPairLClause0_Bytes.node compressed key z i ⦃ _ => _ ⦄
      apply spec_mono (address_fors_node key _ rep z i pos)
      intro a ha
      exact ha) (by simp [input,pathLen]))
  rintro ⟨tag,rest,state⟩ ⟨root,rfl,rfl,restEq,hash⟩
  refine ⟨root,rfl,rfl,?_,?_⟩
  · simpa [input,←pathLen] using restEq
  · rw [hash,combinedEq,combinedInput]
    have climb := fors_climb seed t k c localIdx (RustModel.bytes leafHash.val) blocks count size tail_
    rw [count] at climb
    rw [show (10#u32).val = 10 by rfl,climb]
    unfold openingRoot
    rw [run_bind]
    have chunks := reference_chunks blocks Spec.N (by decide) size
    rw [flat] at chunks
    have dropEq : RustModel.bytes (opening.drop 18) = (RustModel.bytes opening).drop Spec.N := by simp [RustModel.bytes,Spec.N]
    have takeEq : RustModel.bytes (opening.take 18) = (RustModel.bytes opening).take Spec.N := by simp [RustModel.bytes,Spec.N]
    rw [dropEq] at chunks
    rw [chunks]
    unfold Spec.forsNode
    rw [run_th,first,combinedEq,takeEq]
    rfl

end SphincsVerification
