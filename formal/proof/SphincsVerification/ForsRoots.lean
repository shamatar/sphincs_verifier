import SphincsVerification.ForsPath

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev ForsIndices (fn : core.ops.function.Fn α U32 U32) (closure : α) (indexAt : Nat → Nat) :=
  ∀ c : U32, c.val < Spec.K → fn.call closure c ⦃ i => i.val = indexAt c.val ∧ i.val < 2^Spec.A ⦄

abbrev openingRoots (seed : Node18) (t k : Nat) (indexAt : Nat → Nat) (blocks : List (List U8)) (start : Nat) :=
  (blocks.zipIdx start).flatMap fun (v,c) => openingRoot seed t k c (indexAt c) v

private theorem pack_fors_index (c lo hi : U32) (hc : c.val < 16)
    (low : lo.val < 1024) (shifted : hi.val = c.val <<< 10 % U32.size) :
    (hi ||| lo).val = c.val * 2^10 + lo.val := by
  change hi.val ||| lo.val = _
  have fits : c.val <<< 10 < U32.size := by
    simp only [U32.size,U32.numBits,UScalarTy.U32_numBits_eq,Nat.shiftLeft_eq]
    omega
  rw [shifted,Nat.mod_eq_of_lt fits,← Nat.shiftLeft_add_eq_or_of_lt (i := 10) low,Nat.shiftLeft_eq]

theorem fors_roots (seed secret : Node18) (key : Address22 address.ForsKeyPair) (t k : Nat)
    (rep : Represents key (keypairFields 0 t k))
    (fn : core.ops.function.Fn α U32 U32) (closure : α) (indexAt : Nat → Nat) (indices : ForsIndices fn closure indexAt)
    (blocks : List (List U8)) (sized : ∀ x ∈ blocks, x.length = 198) (tail_ : List U8)
    (reader : Slice U8) (bytes : reader.val = blocks.flatten ++ tail_) (s : Sequence)
    (r : core.ops.range.Range U32) (limit : r.end.val ≤ Spec.K) (length : r.start.val + blocks.length = r.end.val)
    (todo_ : s.remaining.val = blocks.length) (back : RustModel.HashState → RustModel.HashState) :
    fors.absorb_roots_loop forsParams sliceReader RustModel.hasher RustModel.transcript fn r back seed key closure reader []
      s.transcript s.remaining s.finished s._hash secret
      ⦃ tag rest st data todo finished _ back' => tag = .Ok () ∧ rest.val = tail_ ∧ st = [] ∧
        data = s.transcript ++ openingRoots seed t k indexAt blocks r.start.val ∧
        todo = 0#u32 ∧ finished = s.finished ∧ back' = back ⦄ := by
  rw [fors.absorb_roots_loop]
  cases blocks with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at length todo_
    apply spec_bind (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    rintro ⟨_,_⟩ ⟨rfl,rfl⟩
    have zero : s.remaining = 0#u32 := UScalar.val_eq_imp _ _ todo_
    simp_all [openingRoots]
  | cons v vs =>
    have len := sized v (by simp)
    have live : r.start.val < r.end.val := by simp only [List.length_cons] at length; omega
    apply spec_bind (core.iter.range.IteratorRange.next_U32_some_spec r live)
    rintro ⟨_,r'⟩ ⟨rfl,hs,he⟩
    rw [fors_height]
    dsimp! only [Prod.casesOn]
    simp only [bind_ok]
    step as ⟨hi,shifted,_⟩
    apply spec_bind (indices r.start (by omega))
    intro lo hlo
    let combined := hi ||| lo
    have combinedEq : combined.val = r.start.val*2^10+indexAt r.start.val := by
      rw [← hlo.1]
      apply pack_fors_index _ _ _ (by change r.end.val ≤ 16 at limit; omega) hlo.2 shifted
    have input : reader.val = v ++ (vs.flatten ++ tail_) := by simpa [List.append_assoc] using bytes
    simp only [lift,bind_ok]
    apply spec_bind (read_node reader secret (by rw [input,List.length_append,len]; omega))
    rintro ⟨_,rest,sk⟩ ⟨rfl,hr,hsk⟩
    have restEq : rest.val = v.drop 18 ++ (vs.flatten ++ tail_) := by simpa [input,List.drop_append,len] using hr
    have skEq : sk.val = v.take 18 := by simpa [input,List.take_append,len] using hsk
    obtain ⟨a,adEq,adRep⟩ := result_witness (address_fors_leaf key _ rep combined)
    let zero := Std.Array.repeat 18#usize 0#u8
    have zeroEq : tweakable_hash.Node.Insts.CoreDefaultDefault.default 18#usize = .ok zero := rfl
    obtain ⟨⟨_,first⟩,into,rfl,leafVal⟩ := result_witness
      (hash_single address.ForsLeaf.Insts.Sphincs_verifierAddressSingleNodeTweak seed sk zero a)
    change RustModel.bytes a.bytes.val = Spec.adrs 0 t Spec.FORS_TREE k 0 combined.val at adRep
    rw [adRep,skEq] at leafVal
    obtain ⟨⟨_,afterPath,_⟩,pathEq,root,rfl,rfl,afterEq,rootVal⟩ := result_witness
      (fors_path seed first key t k r.start.val (indexAt r.start.val) rep combined combinedEq fn rest v (vs.flatten ++ tail_) len restEq leafVal)
    rw [adEq]
    dsimp! only [Prod.casesOn,SphincsRust.core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok]
    rw [zeroEq,bind_ok,into,bind_ok]
    dsimp! only [Prod.casesOn]
    rw [pathEq,bind_ok]
    dsimp! only [Prod.casesOn,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok]
    apply spec_bind (sequence_absorb s root (by simp_all))
    rintro ⟨s',update⟩ ⟨data',left,finished',backEq⟩
    dsimp! only [Prod.casesOn]
    apply spec_mono (fors_roots seed sk key t k rep fn closure indexAt indices vs
      (fun x hx => sized _ (by simp [hx])) tail_ afterPath afterEq s' r' (he ▸ limit)
      (by simp_all; omega) (by simp_all) _)
    rintro ⟨tag,rest',st,data,todo,finished,pd,back'⟩ ⟨ht,hr',hst,hd,htodo,hf,hback⟩
    refine ⟨ht,hr',hst,?_,htodo,hf.trans finished',?_⟩
    · simp [hd,data',rootVal,openingRoots,List.append_assoc,hs]
    · rw [hback]
      funext x
      simp [backEq]
termination_by blocks.length

end SphincsVerification
