import SphincsVerification.Chain
import SphincsVerification.Merkle

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

def chainEnd (seed : Node18) (layer tree leaf : Nat) (word : tweakable_hash.Codeword)
    (block : List U8) (i : Nat) := runSpec (Spec.chain (RustModel.bytes seed.val) layer tree leaf i (RustModel.bytes block)
      (codewordDigit word i) (Spec.W - 1))

private theorem chain_length : ethereumWots.CHAIN_LENGTH = .ok 16#u32 := by
  change Result.ok _ = _
  simp [global_simps]

theorem chain_ends (seed node next : Node18) (key : Address22 address.WotsKeyPair)
    (layer tree leaf : Nat) (rep : Represents key (keypairFields layer tree leaf)) (word : tweakable_hash.Codeword)
    (blocks : List (List U8)) (sized : ∀ x ∈ blocks, x.length = 18) (tail_ : List U8)
    (reader : Slice U8) (bytes : reader.val = blocks.flatten ++ tail_) (s : Sequence)
    (r : core.ops.range.Range U32) (limit : r.end.val ≤ Spec.V) (length : r.start.val + blocks.length = r.end.val)
    (todo_ : s.remaining.val = blocks.length) (back : RustModel.HashState → RustModel.HashState)
    (writeBack : Node18 → Node18 → Node18 × Node18) :
    wots.absorb_chain_ends_loop0 ethereumWots sliceReader RustModel.hasher RustModel.transcript r back writeBack seed key word reader []
      s.transcript s.remaining s.finished s._hash node next
      ⦃ tag rest st data todo finished _ back' =>
        tag = .Ok () ∧ rest.val = tail_ ∧ st = [] ∧
        data = s.transcript ++ (blocks.zipIdx r.start.val).flatMap (fun (v,i) => chainEnd seed layer tree leaf word v i) ∧
        todo = 0#u32 ∧ finished = s.finished ∧ back' = back ⦄ := by
  rw [wots.absorb_chain_ends_loop0]
  cases blocks with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at length todo_
    have end_ : r.start.val ≥ r.end.val := by omega
    apply spec_bind (core.iter.range.IteratorRange.next_U32_none_spec r end_)
    rintro ⟨_,_⟩ ⟨rfl,rfl⟩
    have zero : s.remaining = 0#u32 := UScalar.val_eq_imp _ _ todo_
    simp_all
  | cons v vs =>
    have vlen := sized v (by simp)
    have live : r.start.val < r.end.val := by simp only [List.length_cons] at length; omega
    apply spec_bind (core.iter.range.IteratorRange.next_U32_some_spec r live)
    rintro ⟨_,r'⟩ ⟨rfl,hs,he⟩
    have input : reader.val = v ++ (vs.flatten ++ tail_) := by simpa [List.append_assoc] using bytes
    apply spec_bind (read_node reader node (by simp [input,vlen]))
    rintro ⟨_,rest,v'⟩ ⟨rfl,hr,hv⟩
    have restBytes : rest.val = vs.flatten ++ tail_ := by simpa [input,← vlen] using hr
    have nodeBytes : v'.val = v := by simpa [input,← vlen] using hv
    obtain ⟨digit, digitEq, hd⟩ := result_witness (ethereum_wots_digit word r.start (by omega))
    rw [digitEq, chain_length]
    simp only [SphincsRust.core.option.Option.ok_or, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    dsimp! only [Prod.casesOn]
    simp only [bind_ok]
    have endChain : (16#u32 - 1#u32 : Result U32) = .ok 15#u32 := by rfl
    rw [endChain, bind_ok]
    apply spec_bind (wots_chain seed v' next key layer tree leaf rep r.start ⟨digit,15#u32⟩ Prod.mk)
    rintro ⟨_,endpoint,next',chainBack⟩ ⟨rfl,hend⟩
    have dataEq : RustModel.bytes endpoint.val = chainEnd seed layer tree leaf word v r.start.val := by
      change digit.val = codewordDigit word r.start.val at hd
      simpa [chainEnd, ← hd, nodeBytes, Spec.W] using hend
    apply spec_bind (sequence_absorb s endpoint (by simp_all))
    rintro ⟨s',update⟩ ⟨data',remaining',finished',update'⟩
    dsimp! only [Prod.casesOn]
    apply spec_mono (chain_ends seed endpoint next' key layer tree leaf rep word vs
      (fun x hx => sized _ (by simp [hx])) tail_ rest restBytes s' r' (he ▸ limit)
      (by simp_all; omega) (by simp_all) _ (fun x y => let (a,b) := chainBack x y; writeBack a b))
    rintro ⟨tag,rest',st,data,todo,finished,pd,back'⟩ ⟨ht,hr',hst,hdata,htodo,hfinished,hback⟩
    refine ⟨ht,hr',hst,?_,htodo,hfinished.trans finished',?_⟩
    · simp [hdata,data',dataEq,List.append_assoc,hs]
    · rw [hback]
      funext t
      simp [update']
termination_by blocks.length

end SphincsVerification
