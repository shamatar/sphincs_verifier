import SphincsVerification.ChainEnds
import SphincsVerification.Blocks

open Aeneas Aeneas.Std SphincsRust leanSphincs

namespace SphincsVerification

abbrev wordDigits (word : tweakable_hash.Codeword) := (List.range Spec.V).map (codewordDigit word)
abbrev endpoints (seed : Node18) (l t k : Nat) (word : tweakable_hash.Codeword) (blocks : List (List U8)) :=
  blocks.zipIdx.flatMap (fun (v,i) => chainEnd seed l t k word v i)

theorem reference_wots (seed message : Node18) (l t k : Nat) (ctr : wots.Counter) (word : tweakable_hash.Codeword)
    (blocks : List (List U8)) (sizes : ∀ v ∈ blocks, v.length = 18) (count : blocks.length = Spec.V)
    (hash : RustModel.bytes word.val = RustModel.hash256 (RustModel.bytes seed.val ++ Spec.adrs l t Spec.ENCODING k ++
      RustModel.bytes message.val ++ RustModel.bytes ctr.val)) :
    runSpec (Spec.wotsPkFromSig (RustModel.bytes seed.val) l t k (RustModel.bytes message.val)
      (RustModel.bytes ctr.val ++ RustModel.bytes blocks.flatten)) =
    if (wordDigits word).sum ≠ Spec.T then none else some ((RustModel.hash256 (RustModel.bytes seed.val ++
      Spec.adrs l t Spec.WOTS_PK k ++ endpoints seed l t k word blocks)).take Spec.N) := by
  have clen : (RustModel.bytes ctr.val).length = 4 := by simp [RustModel.bytes]
  have digits : runSpec (Spec.digits (RustModel.bytes seed.val) l t k (RustModel.bytes message.val) (RustModel.bytes ctr.val)) =
      wordDigits word := by
    simp [Spec.digits,runSpec,wordDigits,codewordDigit, RustModel.hash256,RustModel.bytes,List.append_assoc] at hash ⊢
    rw [hash]
    simp
  unfold Spec.wotsPkFromSig
  have take4 := List.take_left (l₁ := RustModel.bytes ctr.val) (l₂ := RustModel.bytes blocks.flatten)
  have drop4 := List.drop_left (l₁ := RustModel.bytes ctr.val) (l₂ := RustModel.bytes blocks.flatten)
  rw [clen] at take4 drop4
  rw [take4,drop4,run_bind,digits]
  by_cases bad : (wordDigits word).sum ≠ Spec.T
  · simp [bad,runSpec]
  · simp only [bad,↓reduceIte,run_bind,run_mapM]
    rw [reference_chunks blocks Spec.N (by decide) sizes]
    have zip : (blocks.map RustModel.bytes).zipIdx =
      blocks.zipIdx.map (fun (b,i) => (RustModel.bytes b,i)) := List.zipIdx_map
    rw [zip,List.map_map]
    have values : (blocks.zipIdx.map (fun (b,i) => runSpec (Spec.chain (RustModel.bytes seed.val) l t k i
       (RustModel.bytes b) ((wordDigits word).getD i 0) (Spec.W-1)))).flatten = endpoints seed l t k word blocks := by
      unfold endpoints
      rw [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      rintro ⟨b,i⟩ h
      have idx : i < Spec.V := by
        simpa [count] using List.snd_lt_of_mem_zipIdx h
      have inside : i < (List.range Spec.V).length := by simpa using idx
      simp [wordDigits,List.getD,List.getElem?_eq_getElem inside,chainEnd]
    simpa [Function.comp_def, runSpec, Spec.th, RustModel.hash256] using
      congrArg (fun data => some ((RustModel.hash256 (RustModel.bytes seed.val ++ Spec.adrs l t Spec.WOTS_PK k ++ data)).take Spec.N)) values

end SphincsVerification
