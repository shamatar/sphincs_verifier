import SphincsVerification.Sequence
import SphincsVerification.Reader

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev sliceReader := sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader

private def remaining (r : core.ops.range.RangeInclusive U32) :=
  if r.exhausted ∨ r.end.val < r.start.val then 0 else r.end.val - r.start.val + 1

private abbrev nextLevel :=
  core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU32

private theorem next_live (r : core.ops.range.RangeInclusive U32) (steps : Nat)
    (count : remaining r = steps + 1) :
    nextLevel r ⦃ o rest => o = some r.start ∧ remaining rest = steps ∧
      (steps ≠ 0 → rest.start.val = r.start.val + 1) ⦄ := by
  apply spec_mono (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec r)
  rintro ⟨o,rest⟩ post
  change (if _ then _ else if _ then _ else _) at post
  have live : ¬(r.exhausted ∨ r.end.val < r.start.val) := by
    intro h
    simp [remaining, h] at count
  rw [ite_eq_right live] at post
  by_cases h : r.start.val < r.end.val
  · rw [ite_eq_left h] at post
    obtain ⟨rfl,hs,he,hx⟩ := post
    refine ⟨rfl, ?_, fun _ => hs⟩
    have live' : ¬(rest.exhausted ∨ rest.end.val < rest.start.val) := by simp [he,hs,hx]; omega
    simp only [remaining, ite_eq_right live']
    simp only [remaining, ite_eq_right live] at count
    rw [he,hs]
    omega
  · rw [ite_eq_right h] at post
    obtain ⟨rfl,hs,he,hx⟩ := post
    have eq : r.start.val = r.end.val := by omega
    simp_all [remaining]

private theorem next_done (r : core.ops.range.RangeInclusive U32) (count : remaining r = 0) :
    nextLevel r ⦃ o _ => o = none ⦄ := by
  apply spec_mono (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U32_spec r)
  rintro ⟨o,rest⟩ post
  have h : r.exhausted ∨ r.end.val < r.start.val := by
    by_contra h
    simp [remaining,h] at count
  change (if _ then _ else _) at post
  exact ((ite_eq_left h) ▸ post).1

/-- Fold one sibling per level, selecting the left and right hash inputs from the
low bit of the current index and advancing the address to the parent. -/
def climbPath (seed : Spec.Bytes) (addressAt : Nat → Nat → Spec.Bytes)
    (level index : Nat) (node : Spec.Bytes) (input : List U8) : Nat → Spec.Bytes
  | 0 => node
  | n + 1 =>
    let sibling := RustModel.bytes (input.take Spec.N)
    let children := if index % 2 = 0 then node ++ sibling else sibling ++ node
    let p := (RustModel.hash256 (seed ++ addressAt level (index/2) ++ children)).take Spec.N
    climbPath seed addressAt (level+1) (index/2) p (input.drop Spec.N) n

theorem read_node (reader : Slice U8) (dest : Node18) (enough : 18 ≤ reader.val.length) :
    hashParams.read_node_into sliceReader reader dest ⦃ tag rest node =>
      tag = some () ∧ rest.val = reader.val.drop 18 ∧ node.val = reader.val.take 18 ⦄ := by
  have h := read_into_success 18#usize reader dest enough
  change (do
    let (tag,rest,node) ← sig_reader.BasicSignatureReader.Insts.Sphincs_verifierSig_readerSignatureReader.read_into reader dest
    Result.ok (tag,rest,node)) ⦃ _ => _ ⦄
  apply spec_bind h
  rintro ⟨o,rest,node⟩ ⟨rfl,hr,hn⟩
  simp [hr,hn]


private theorem climb_loop (inst : address.NodePairTweak state) (seed : Node18)
    (fn : core.ops.function.Fn α (U32 × U32) (Address22 state)) (closure : α)
    (addressAt : Nat → Nat → Spec.Bytes)
    (height : Nat) (encode : ∀ (l i : U32), 0 < l.val → l.val ≤ height →
      fn.call closure (l,i) ⦃ a => RustModel.bytes a.bytes.val = addressAt l.val i.val ⦄)
    (steps : Nat) (r : core.ops.range.RangeInclusive U32) (level : Nat)
    (count : remaining r = steps) (start : steps ≠ 0 → r.start.val = level)
    (positive : 0 < level) (inside : level + steps ≤ height + 1)
    (reader : Slice U8) (enough : steps * 18 ≤ reader.val.length)
    (node parent : Node18) (index : U32) (sibling : Node18)
    (writeBack : Node18 → Node18 → Node18 × Node18) :
    merkle.recover_root_loop hashParams inst sliceReader RustModel.hasher fn r writeBack seed closure reader [] node parent index sibling
      ⦃ result rest st => ∃ root, result = .Ok root ∧ st = [] ∧
        rest.val = reader.val.drop (steps * 18) ∧ RustModel.bytes root.val =
          climbPath (RustModel.bytes seed.val) addressAt level index.val (RustModel.bytes node.val) reader.val steps ⦄ := by
  rw [merkle.recover_root_loop]
  cases steps with
  | zero =>
    apply spec_bind (next_done r count)
    rintro ⟨_,rest⟩ rfl
    simp [climbPath]
  | succ n =>
    apply spec_bind (next_live r n count)
    rintro ⟨_,next⟩ ⟨rfl,hn,hs⟩
    apply spec_bind (read_node reader sibling (by omega))
    rintro ⟨_,reader',sibling'⟩ ⟨rfl,hr,hb⟩
    simp (config := { zeta := true, iota := true, proj := true }) only [SphincsRust.core.option.Option.ok_or, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have parity : (index &&& 1#u32) = 0#u32 ↔ index.val % 2 = 0 := by
      have iffEq (x y : U32) : x = y ↔ x.val = y.val := ⟨congrArg UScalar.val, UScalar.val_eq_imp x y⟩
      rw [iffEq]
      change index.val &&& (2^1-1) = 0 ↔ _
      rw [Nat.and_two_pow_sub_one_eq_mod]
    let left := if index.val % 2 = 0 then node else sibling'
    let right := if index.val % 2 = 0 then sibling' else node
    have choose : (if index &&& 1#u32 = 0#u32 then Result.ok (node,sibling') else Result.ok (sibling',node)) =
      .ok (left,right) := by by_cases h : index.val % 2 = 0 <;> simp [parity,h,left,right]
    dsimp! only [Prod.casesOn]
    simp only [bind_ok]
    rw [choose, bind_ok]
    step as ⟨index1,index1_post,_⟩
    have cur : r.start.val = level := start (by omega)
    apply spec_bind (encode r.start index1 (by omega) (by omega))
    intro a ha
    apply spec_bind (hash_pair inst seed left right parent a)
    rintro ⟨_,node'⟩ ⟨rfl,hnode⟩
    apply spec_mono (climb_loop inst seed fn closure addressAt height encode n next (level+1) hn
      (fun live => by rw [hs live,cur]) (by omega) (by omega) reader' (by rw [hr,List.length_drop]; omega)
      node' node index1 sibling' (fun x y => writeBack y x))
    rintro ⟨result,rest,st⟩ ⟨root,eq,hst,hrest,hout⟩
    refine ⟨root,eq,hst,?_,?_⟩
    · rw [hrest,hr,List.drop_drop]
      congr 1
      omega
    · rw [hout,hnode,ha,cur,hr]
      have idx : index1.val = index.val/2 := by simpa [Nat.shiftRight_eq_div_pow] using index1_post
      rw [idx]
      by_cases even : index.val % 2 = 0 <;> simp [even,left,right,hb,Spec.N,List.append_assoc]

/-- Recovering a path consumes its exact prefix and computes the ordered
hash fold for every admissible pair-address function. -/
theorem recover_path (inst : address.NodePairTweak state) (seed : Node18)
    (fn : core.ops.function.Fn α (U32 × U32) (Address22 state)) (closure : α)
    (addressAt : Nat → Nat → Spec.Bytes) (height index : U32) (leaf : Node18) (reader : Slice U8)
    (encode : ∀ (l i : U32), 0 < l.val → l.val ≤ height.val →
      fn.call closure (l,i) ⦃ a => RustModel.bytes a.bytes.val = addressAt l.val i.val ⦄)
    (enough : height.val * 18 ≤ reader.val.length) :
    merkle.recover_root hashParams inst sliceReader RustModel.hasher fn seed closure height index leaf reader []
      ⦃ result rest st => ∃ root, result = .Ok root ∧ st = [] ∧ rest.val = reader.val.drop (height.val*18) ∧
        RustModel.bytes root.val = climbPath (RustModel.bytes seed.val) addressAt 1 index.val
          (RustModel.bytes leaf.val) reader.val height.val ⦄ := by
  unfold merkle.recover_root
  have defaultNode : hashParams.HashNodeInst.coredefaultDefaultInst.default = .ok (Std.Array.repeat 18#usize 0#u8) := by rfl
  rw [defaultNode,bind_ok]
  simp only [core.ops.range.RangeInclusive.new, bind_ok]
  apply climb_loop inst seed fn closure addressAt height.val encode height.val _ 1 _ _ (by decide) (by omega) reader enough
  · unfold remaining
    split <;> simp_all; omega
  · simp

end SphincsVerification
