import SphincsVerification.WotsRecovery
import SphincsVerification.MerkleReference

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev layerAddress := address.HypertreeNode.Insts.Sphincs_verifierAddressNodePairTweak
abbrev treeParent (fn : core.ops.function.Fn α Usize hypertree.TreePosition) :=
  hypertree.recover_layers.closure.Insts.CoreOpsFunctionFnPairU32U32AddressHypertreeNodeClause0_Clause4_AddressLayoutClause0_Clause4_Clause4_Bytes
    ethereumWots sliceReader RustModel.hasher RustModel.transcript fn

/-- A WOTS+C signature occupies the counter and the next 36 node-sized fields. -/
theorem wots_slice (seed message : Node18) (key : Address22 address.WotsKeyPair)
    (l t k : Nat) (rep : Represents key (keypairFields l t k)) (reader : Slice U8)
    (sig tail_ : List U8) (size : sig.length = 652) (input : reader.val = sig ++ tail_) :
    wots.recover_public_key ethereumWots sliceReader RustModel.hasher RustModel.transcript seed key message reader [] []
      ⦃ tag rest st trans => st = [] ∧ trans = [] ∧
        match runSpec (Spec.wotsPkFromSig (RustModel.bytes seed.val) l t k (RustModel.bytes message.val) (RustModel.bytes sig)) with
        | none => tag = .Err error.VerificationError.WotsTargetSumMismatch
        | some value => ∃ out, tag = .Ok out ∧ RustModel.bytes out.val = value ∧ rest.val = tail_ ⦄ := by
  have len : (sig.drop 4).length = 648 := by simp [size]
  obtain ⟨blocks,count,sizes,flat⟩ := split_blocks 18 36 (sig.drop 4) (by omega)
  have contents : blocks.flatten = sig.drop 4 := by simpa [List.take_of_length_le (by omega : (sig.drop 4).length ≤ 648)] using flat
  have recovery :=  wots_recover seed message key l t k rep reader (sig.take 4) tail_ (by simp [size])
    blocks sizes count (by rw [contents,← List.append_assoc,List.take_append_drop,input])
  have joined : RustModel.bytes (sig.take 4) ++ RustModel.bytes blocks.flatten = RustModel.bytes sig := by
    rw [contents]
    simp [RustModel.bytes]
  rwa [joined] at recovery

theorem layer_path (seed node : Node18) (base : Address22 address.TreeSet) (l t : Nat)
    (rep : Represents base {layer := l, tree := t}) (height index : U32)
    (fn : core.ops.function.Fn α Usize hypertree.TreePosition) (reader : Slice U8) (auth tail_ : List U8)
    (len : auth.length = height.val*18) (input : reader.val = auth ++ tail_) :
    merkle.recover_root hashParams layerAddress sliceReader RustModel.hasher (treeParent fn)
      seed base height index node reader [] ⦃ tag rest state => ∃ root, tag = .Ok root ∧
        state = [] ∧ rest.val = tail_ ∧ RustModel.bytes root.val =
        runSpec (Spec.climb (Spec.treeNode (RustModel.bytes seed.val) l t) (RustModel.bytes node.val) index.val
          (Spec.chunks (RustModel.bytes auth) Spec.N)) ⦄ := by
  obtain ⟨blocks,count,size,concat⟩ := split_blocks 18 height.val auth (by omega)
  have flat : blocks.flatten = auth := by simpa [← len] using concat
  apply spec_mono (recover_path layerAddress seed (treeParent fn) base (fun z i => Spec.adrs l t Spec.TREE 0 z i)
    height index node reader (fun z i pos _ => by
      change address.AddressTreeSetLClause0_Bytes.hypertree_node compressed base z i ⦃ _ => _ ⦄
      apply spec_mono (address_hypertree_node base _ rep z i pos)
      intro out h
      exact h) (by simp [input,len]))
  rintro ⟨tag,rest,state⟩ ⟨root,rfl,rfl,restEq,hash⟩
  refine ⟨root,rfl,rfl,?_,?_⟩
  · simpa [input,←len] using restEq
  · have equiv := merkle_reference (RustModel.bytes seed.val) (fun z i => Spec.adrs l t Spec.TREE 0 z i)
        blocks size tail_ index.val (RustModel.bytes node.val)
    have chunks := reference_chunks blocks Spec.N (by decide) size
    rw [flat] at chunks
    rw [flat,count] at equiv
    simpa [Spec.treeNode,chunks,input] using hash.trans (input ▸ equiv)

end SphincsVerification
