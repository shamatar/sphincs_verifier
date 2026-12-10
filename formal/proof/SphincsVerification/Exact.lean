import SphincsVerification.ReferenceVerify
import SphincsVerification.TreeChecks
import SphincsVerification.EntryHelpers
import SphincsVerification.Entry

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

set_option maxRecDepth 4096 in
/-- On every complete signature the real, specialized Rust entry point terminates
and has exactly the acceptance decision of Ethereum's executable verifier. -/
theorem verify_exact (pk : RustModel.Key) (msg : Std.Array U8 36#usize) (sig : Slice U8)
    (size : sig.val.length = 5646) :
    RustModel.verify pk msg sig = .ok (EthereumModel.verify (RustModel.keyBytes pk)
      (RustModel.bytes msg.val) (RustModel.bytes sig.val)) := by
  obtain ⟨⟨_,reader⟩,rEq,r,rfl,rnd,readerEq⟩ := result_witness (randomizer_read sig (by omega))
  have randEq : readRand sig = .ok (some r,reader) := rEq
  obtain ⟨⟨d,_⟩,hashEq,rfl,indexSpec,indices⟩ := result_witness (message_digest_agrees r pk msg)
  obtain ⟨index,iEq,iVal⟩ := result_witness indexSpec
  have topEq := (top_index_eq d).trans iEq
  let ref := referenceDigest r pk msg
  change index.val = ref.1 at iVal
  obtain ⟨small,listEq,indexBound⟩ := digest_bounds r pk msg
  change ref.1 < 2^28 at small
  have fits := index_fits index (iVal ▸ small)
  obtain ⟨pos,posEq,posRep⟩ := result_witness (ethereum_position index 0#usize (by decide))
  change hypertree.Hypertree.position.default treeParams index 0#usize = .ok pos at posEq
  obtain ⟨a,aEq,ar⟩ := result_witness blank_address
  obtain ⟨b,bEq,br⟩ := result_witness (address_layer a _ ar 0#u32 (by decide))
  obtain ⟨c,cEq,cr⟩ := result_witness (address_tree b _ br pos.tree)
  obtain ⟨k,kEq,kr⟩ := result_witness (address_fors_key_pair c _ cr pos.leaf)
  let fs := forsSig sig.val
  let tree := treeSig sig.val
  have fsize : fs.length = 3168 := by simp [fs,forsSig,size]
  have bytes : reader.val = fs ++ tree := by
    rw [readerEq]
    simpa [fs,tree,forsSig,treeSig,List.drop_drop] using (List.take_append_drop 3168 (sig.val.drop 18)).symm
  obtain ⟨⟨_,rest,_,_⟩,fEq,root,rfl,restEq,rfl,rfl,rootEq⟩ := result_witness
    (fors_slice pk.seed k pos.tree.val pos.leaf.val kr selectIndex d (fun c => ref.2.getD c 0)
      (entry_indices d ref.2 indices indexBound) reader fs tree fsize bytes)
  change ref.2 = _ at listEq
  rw [← listEq] at rootEq
  let s0 := firstSig sig.val
  let s1 := secondSig sig.val
  let s2 := lastSig sig.val
  have len0 : s0.length = 742 := by simp [s0,firstSig,treeSig,size]
  have len1 : s1.length = 742 := by simp [s1,secondSig,treeSig,size]
  have len2 : s2.length = 976 := by simp [s2,treeSig,size]
  have restBytes : rest.val = s0 ++ (s1 ++ (s2 ++ [])) := by
    rw [restEq,List.append_nil]
    change tree = tree.take 742 ++ ((tree.drop 742).take 742 ++ (tree.drop 742).drop 742)
    rw [List.take_append_drop,List.take_append_drop]
  obtain ⟨⟨tag,last,st,trans⟩,htEq,post⟩ := result_witness
    (recover_hypertree pk.seed root index rest s0 s1 s2 [] len0 len1 len2 restBytes)
  obtain ⟨rfl,rfl,answer⟩ := post
  have digestRep : referenceDigest r pk msg = (index.val,ref.2) := by rw [iVal]
  have refEq := reference_verify pk msg sig.val size r rnd index.val pos.tree.val pos.leaf.val ref.2 digestRep posRep.symm root rootEq
  let verdict := hypertreeVerdict pk.seed index.val (RustModel.bytes root.val) s0 s1 s2
  change EthereumModel.verify _ _ _ = verdict.any _ at refEq
  have heights : params.LeanSphincs.Insts.Sphincs_verifierHypertreeHypertreeKeccakTweakableHashCompressedAddress18LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822.LAYER_HEIGHTS = profileHeights := by simp [global_simps,profileHeights]
  rw [refEq]
  unfold RustModel.verify verify_ethereum
  dsimp only
  rw [check_length_equal sig.len 5646#usize size,bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,sig_reader.BasicSignatureReader.new]
  unfold readRand at randEq
  rw [randEq,bind_ok]
  dsimp! only [Prod.casesOn,SphincsRust.core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
  simp only [lift,bind_ok]
  unfold hashMessage at hashEq
  rw [hashEq,bind_ok]
  dsimp! only [Prod.casesOn]
  unfold topIndex at topEq
  rw [topEq,bind_ok,posEq,bind_ok,aEq,bind_ok,bEq,bind_ok,cEq,bind_ok,kEq,bind_ok,fEq,bind_ok]
  dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
  simp only [bind_ok,tree_valid,total_height,fits,core.option.Option.unwrap_or,massert,↓reduceIte,heights]
  rw [htEq,bind_ok]
  have vEq : hypertreeVerdict pk.seed index.val (RustModel.bytes root.val) s0 s1 s2 = verdict := rfl
  rw [vEq] at answer
  cases v : verdict with
  | none =>
    rw [v] at answer
    change tag = .Err .WotsTargetSumMismatch at answer
    subst tag
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | some value =>
    rw [v] at answer
    obtain ⟨out,rfl,hout,empty⟩ := answer
    have isEmpty : sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader.is_empty last = .ok true := by
      simp [sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader.is_empty,core.slice.Slice.is_empty,Slice.length,empty]
    obtain ⟨ne,neEq,compare⟩ := result_witness (mismatch_bytes out pk.root)
    rw [hout] at compare
    dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok,isEmpty,↓reduceIte,neEq]
    cases ne <;> simp only [← compare] <;> simp

end SphincsVerification
