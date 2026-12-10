import SphincsVerification.Layer
import SphincsVerification.Position

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev positions := hypertree.recover_root.closure.Insts.CoreOpsFunctionFnTupleUsizeTreePosition
    treeParams sliceReader RustModel.hasher RustModel.transcript
abbrev LayerIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)
abbrev layerNext := core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter U32)
abbrev LayerResult := core.result.Result Node18 error.VerificationError × Slice U8 × RustModel.HashState × RustModel.HashState
abbrev layerLoop := hypertree.recover_layers_loop ethereumWots sliceReader RustModel.hasher RustModel.transcript positions
abbrev layerVerdict (seed : Node18) (index layer : Nat) (message : Spec.Bytes) (sig : List U8) :=
  runSpec (Spec.verifyLayer (RustModel.bytes seed.val) index layer message (RustModel.bytes sig))

/-- One actual iteration either propagates a WOTS+C rejection or calls the next
iteration on the root of exactly this Ethereum layer. -/
theorem layer_advance (seed msg : Node18) (index : U64) (level : Usize) (height : U32)
    (valid : level.val < Spec.LAYERS.length) (iter next : LayerIter)
    (advance : layerNext iter = .ok (some (level,height),next))
    (reader : Slice U8) (sig tail_ : List U8) (len : sig.length = 652 + height.val*18)
    (bytes : reader.val = sig ++ tail_) (p : LayerResult → Prop)
    (reject : layerVerdict seed index.val level.val (RustModel.bytes msg.val) sig = none →
      ∀ rest, p (.Err .WotsTargetSumMismatch,rest,[],[]))
    (cont : ∀ root : Node18, ∀ rest : Slice U8,
      layerVerdict seed index.val level.val (RustModel.bytes msg.val) sig = some (RustModel.bytes root.val) →
      rest.val = tail_ → WP.spec (layerLoop next seed index rest [] [] root) p) :
    WP.spec (layerLoop iter seed index reader [] [] msg) p := by
  unfold layerLoop
  rw [hypertree.recover_layers_loop]
  unfold layerNext at advance
  rw [advance,bind_ok]
  have positionSpec : positions.call index level ⦃ out => (out.tree.val,out.leaf.val) = Spec.position index.val level.val ⦄ :=
    ethereum_position index level valid
  obtain ⟨pos,posEq,posRep⟩ := result_witness positionSpec
  obtain ⟨blank,blankEq,blankRep⟩ := result_witness blank_address
  have bound : level.val < 3 := valid
  have lcast : (UScalar.cast .U32 level).val = level.val := by scalar_tac
  obtain ⟨layer,layerEq,lr⟩ := result_witness (address_layer blank _ blankRep (UScalar.cast .U32 level) (by omega))
  obtain ⟨tree,treeEq,tr⟩ := result_witness (address_tree layer _ lr pos.tree)
  obtain ⟨key,keyEq,kr⟩ := result_witness (address_wots_key_pair tree _ tr pos.leaf)
  rw [lcast] at kr tr
  let ws := sig.take 652
  let auth := sig.drop 652
  have enough : 652 ≤ sig.length := by omega
  have wslen : ws.length = 652 := by simp [ws,enough]
  have alen : auth.length = height.val*18 := by simp [auth,len]
  have joined : reader.val = ws ++ (auth ++ tail_) := by simp [ws,auth,←List.append_assoc,bytes]
  obtain ⟨⟨tag,rest,_,_⟩,wEq,rfl,rfl,wPost⟩ := result_witness
    (wots_slice seed msg key level.val pos.tree.val pos.leaf.val kr reader ws (auth ++ tail_) wslen joined)
  let w := runSpec (Spec.wotsPkFromSig (RustModel.bytes seed.val) level.val pos.tree.val pos.leaf.val
    (RustModel.bytes msg.val) (RustModel.bytes ws))
  have wfits : layerVerdict seed index.val level.val (RustModel.bytes msg.val) sig =
      match w with
      | none => none
      | some v => some (runSpec (Spec.climb (Spec.treeNode (RustModel.bytes seed.val) level.val pos.tree.val)
          v pos.leaf.val (Spec.chunks (RustModel.bytes auth) Spec.N))) := by
    unfold layerVerdict Spec.verifyLayer
    rw [← posRep,run_bind]
    have n : 4 + Spec.V*Spec.N = 652 := by decide
    rw [n]
    have wbytes : (RustModel.bytes sig).take 652 = RustModel.bytes ws := by simp [ws,RustModel.bytes]
    have abytes : (RustModel.bytes sig).drop 652 = RustModel.bytes auth := by simp [auth,RustModel.bytes]
    rw [wbytes,abytes]
    cases h : w <;> simp only [show runSpec (Spec.wotsPkFromSig _ _ _ _ _ _) = w from rfl,h]
    · rfl
    · simp [runSpec]
  dsimp! only [Prod.casesOn]
  change hypertree.recover_root.closure.Insts.CoreOpsFunctionFnTupleUsizeTreePosition.call treeParams sliceReader RustModel.hasher RustModel.transcript index level = _ at posEq
  rw [posEq,bind_ok,blankEq,bind_ok]
  simp only [lift,bind_ok]
  rw [layerEq,bind_ok,treeEq,bind_ok,keyEq,bind_ok]
  rw [wEq,bind_ok]
  have wdef : runSpec (Spec.wotsPkFromSig _ _ _ _ _ _) = w := rfl
  rw [wdef] at wPost
  cases result : w with
  | none =>
    rw [result] at wPost wfits
    change tag = .Err .WotsTargetSumMismatch at wPost
    subst tag
    dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using reject wfits rest
  | some value =>
    rw [result] at wPost wfits
    obtain ⟨leaf,rfl,nodeBytes,input⟩ := wPost
    obtain ⟨⟨_,afterPath,_⟩,pathEq,out,rfl,rfl,read,hash⟩ := result_witness
      (layer_path seed leaf tree level.val pos.tree.val tr height pos.leaf positions rest auth tail_ alen input)
    dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok]
    rw [pathEq,bind_ok]
    dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok]
    apply cont out afterPath _ read
    simpa [hash,nodeBytes] using wfits

end SphincsVerification
