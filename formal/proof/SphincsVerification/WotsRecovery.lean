import SphincsVerification.WotsReference
import SphincsVerification.Valid

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private theorem counter_read (reader : Slice U8) (enough : 4 ≤ reader.val.length) :
    wots.Counter.read sliceReader reader ⦃ opt rest => ∃ ctr, opt = some ctr ∧
      ctr.val = reader.val.take 4 ∧ rest.val = reader.val.drop 4 ⦄ := by
  unfold wots.Counter.read
  apply spec_bind (read_into_success 4#usize reader _ enough)
  rintro ⟨_,rest,field⟩ ⟨rfl,hr,hf⟩
  dsimp! only [Prod.casesOn, SphincsRust.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  simp [hr,hf]

private theorem chains : ethereumWots.CHAINS = .ok 36#u32 := by
  change Result.ok _ = _
  simp [global_simps]

private theorem target : ethereumWots.TARGET_SUM = .ok 340#u32 := by
  change Result.ok _ = _
  simp [global_simps]

private theorem absorb_ends (seed : Node18) (key : Address22 address.WotsKeyPair)
    (l t k : Nat) (rep : Represents key (keypairFields l t k)) (word : tweakable_hash.Codeword)
    (blocks : List (List U8)) (size : ∀ v ∈ blocks, v.length = 18) (count : blocks.length = Spec.V)
    (reader : Slice U8) (tail_ : List U8) (input : reader.val = blocks.flatten ++ tail_) (s : Sequence)
    (todo_ : s.remaining.val = 36) :
    wots.absorb_chain_ends ethereumWots sliceReader RustModel.hasher RustModel.transcript seed key word reader [] s
      ⦃ tag rest st seq back => tag = .Ok () ∧ rest.val = tail_ ∧ st = [] ∧
        seq.transcript = s.transcript ++ endpoints seed l t k word blocks ∧ seq.remaining = 0#u32 ∧
        ∀ other, (back other).transcript = other.transcript ⦄ := by
  unfold wots.absorb_chain_ends
  have zero : ethereumWots.tweakable_hashTweakableHashInst.HashNodeInst.coredefaultDefaultInst.default =
      .ok (Std.Array.repeat 18#usize 0#u8) := by rfl
  rw [zero, bind_ok, chains, bind_ok]
  apply spec_bind (chain_ends seed _ _ key l t k rep word blocks size tail_ reader input s ⟨0#u32,36#u32⟩
    (by decide) (by simpa [Spec.V] using count) (by simpa [Spec.V,count] using todo_) id Prod.mk)
  rintro ⟨tag,rest,st,data,i,b,pd,back⟩ ⟨rfl,hr,rfl,hd,rfl,hf,rfl⟩
  simp [hr,hd,endpoints]

/-- WOTS+C rejection and recovery on a counter and 36 complete revealed chain values. -/
theorem wots_recover (seed message : Node18) (key : Address22 address.WotsKeyPair)
    (l t k : Nat) (rep : Represents key (keypairFields l t k)) (reader : Slice U8)
    (ctrBytes tail_ : List U8) (clen : ctrBytes.length = 4)
    (blocks : List (List U8)) (size : ∀ v ∈ blocks, v.length = 18) (count : blocks.length = Spec.V)
    (input : reader.val = ctrBytes ++ (blocks.flatten ++ tail_)) :
    wots.recover_public_key ethereumWots sliceReader RustModel.hasher RustModel.transcript seed key message reader [] []
      ⦃ tag rest st trans => st = [] ∧ trans = [] ∧
        match runSpec (Spec.wotsPkFromSig (RustModel.bytes seed.val) l t k (RustModel.bytes message.val)
          (RustModel.bytes ctrBytes ++ RustModel.bytes blocks.flatten)) with
        | none => tag = .Err error.VerificationError.WotsTargetSumMismatch
        | some value => ∃ out, tag = .Ok out ∧ RustModel.bytes out.val = value ∧ rest.val = tail_ ⦄ := by
  unfold wots.recover_public_key
  rw [wots_valid, bind_ok]
  apply spec_bind (counter_read reader (by simp [input,clen]))
  rintro ⟨_,rest⟩ ⟨ctr,rfl,hc,hr⟩
  have ctrEq : ctr.val = ctrBytes := by simpa [input,← clen] using hc
  have restEq : rest.val = blocks.flatten ++ tail_ := by simpa [input,← clen] using hr
  have zero : ethereumWots.tweakable_hashTweakableHashInst.coredefaultDefaultInst.default =
      .ok (Std.Array.repeat 32#usize 0#u8) := by
    change tweakable_hash.Codeword.Insts.CoreDefaultDefault.default = _
    simp [tweakable_hash.Codeword.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
    rfl
  obtain ⟨ad,adEq,adRep⟩ := result_witness (address_wots_encoding key _ rep)
  obtain ⟨⟨_,word⟩,wordEq,rfl,hash⟩ := result_witness (hash_codeword seed message ad ctr (Std.Array.repeat 32#usize 0#u8))
  change RustModel.bytes ad.bytes.val = Spec.adrs l t Spec.ENCODING k at adRep
  rw [adRep] at hash
  have answer := reference_wots seed message l t k ctr word blocks size count hash
  rw [ctrEq] at answer
  obtain ⟨sum,sumEq,sumVal⟩ := result_witness (ethereum_wots_sum word)
  rw [zero,adEq,chains,target,answer]
  simp only [SphincsRust.core.option.Option.ok_or,lift,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  dsimp! only [Prod.casesOn]
  simp only [bind_ok]
  rw [wordEq,bind_ok]
  dsimp! only [Prod.casesOn]
  rw [sumEq,bind_ok]
  have equal : sum = 340#u32 ↔ (wordDigits word).sum = Spec.T := by
    change sum = 340#u32 ↔ _ = 340
    rw [← sumVal]
    exact ⟨congrArg UScalar.val, UScalar.val_eq_imp sum 340#u32⟩
  by_cases bad : (wordDigits word).sum ≠ Spec.T
  · have ne : sum ≠ 340#u32 := fun h => bad (equal.mp h)
    simp [bad,ne]
  · have good : sum = 340#u32 := equal.mpr (not_not.mp bad)
    simp only [bad,↓reduceIte,good,show (340#u32 != 340#u32) = false by decide, Bool.false_eq_true]
    obtain ⟨pk,pkEq,pkRep⟩ := result_witness (address_wots_pk key _ rep)
    rw [pkEq,bind_ok,sequence_begin,bind_ok]
    let s : Sequence := ⟨RustModel.bytes seed.val ++ RustModel.bytes pk.bytes.val,36#u32,false,()⟩
    obtain ⟨⟨_,r',_,seq,back⟩,absEq,rfl,hr',rfl,data,done_,restore⟩ := result_witness
      (absorb_ends seed key l t k rep word blocks size count rest tail_ restEq s rfl)
    obtain ⟨⟨out,reset⟩,finEq,hout,fresh⟩ := result_witness (sequence_finish seq done_)
    change RustModel.bytes pk.bytes.val = Spec.adrs l t Spec.WOTS_PK k at pkRep
    dsimp! only [Prod.casesOn]
    rw [absEq,bind_ok]
    dsimp! only [Prod.casesOn]
    rw [finEq,bind_ok]
    simp [restore,fresh,hout,data,s,pkRep,hr']

end SphincsVerification
