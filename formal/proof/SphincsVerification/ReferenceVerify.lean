import SphincsVerification.Hypertree
import SphincsVerification.EntryDigest

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

abbrev forsSig (s : List U8) := (s.drop 18).take 3168
abbrev treeSig (s : List U8) := s.drop 3186
abbrev firstSig (s : List U8) := (treeSig s).take 742
abbrev secondSig (s : List U8) := ((treeSig s).drop 742).take 742
abbrev lastSig (s : List U8) := ((treeSig s).drop 742).drop 742

theorem reference_verify (pk : RustModel.Key) (msg : Std.Array U8 36#usize) (s : List U8)
    (size : s.length = 5646) (r : Node18) (rand : r.val = s.take 18)
    (index t k : Nat) (indices : List Nat) (digest : referenceDigest r pk msg = (index,indices))
    (pos : Spec.position index 0 = (t,k)) (root : Node18)
    (fors : RustModel.bytes root.val = runSpec (Spec.forsPkFromSig (RustModel.bytes pk.seed.val)
      t k indices (RustModel.bytes (forsSig s)))) :
    EthereumModel.verify (RustModel.keyBytes pk) (RustModel.bytes msg.val) (RustModel.bytes s) =
      ((hypertreeVerdict pk.seed index (RustModel.bytes root.val) (firstSig s) (secondSig s) (lastSig s)).any
        (fun out => out == RustModel.bytes pk.root.val)) := by
  have keyLen : (RustModel.keyBytes pk).length = 2 * Spec.N := by simp [RustModel.keyBytes,RustModel.bytes,Spec.N]
  have msgLen : (RustModel.bytes msg.val).length = Spec.MSG_LEN := by simp [RustModel.bytes,Spec.MSG_LEN]
  have sigLen : (RustModel.bytes s).length = Spec.SIG := by simp only [RustModel.bytes,List.length_map,size]; decide
  have seedSize : (RustModel.bytes pk.seed.val).length = Spec.N := by simp [RustModel.bytes,Spec.N]
  have seed : (RustModel.keyBytes pk).take Spec.N = RustModel.bytes pk.seed.val := by simp [RustModel.keyBytes,← seedSize]
  have key : (RustModel.keyBytes pk).drop Spec.N = RustModel.bytes pk.root.val := by simp [RustModel.keyBytes,← seedSize]
  have rnd : (RustModel.bytes s).take Spec.N = RustModel.bytes r.val := by simp [RustModel.bytes,rand,Spec.N]
  unfold EthereumModel.verify
  change runSpec (Spec.verify _ _ _) = _
  unfold Spec.verify
  rw [ite_eq_right (by simp [keyLen,msgLen,sigLen]),seed,key,rnd]
  unfold referenceDigest at digest
  rw [run_bind,digest]
  simp only [pos]
  have fs : ((RustModel.bytes s).drop Spec.N).take (Spec.K * (Spec.A+1) * Spec.N) =
      RustModel.bytes (forsSig s) := by simp [RustModel.bytes,Spec.N,Spec.K,Spec.A,forsSig]
  rw [fs,run_bind,← fors]
  have widths : 4 + Spec.V * Spec.N + 5 * Spec.N = 742 := by decide
  have prefixLen : Spec.N + Spec.K * (Spec.A+1) * Spec.N = 3186 := by decide
  rw [widths,prefixLen]
  have first : ((RustModel.bytes s).drop 3186).take 742 = RustModel.bytes (firstSig s) := by simp [firstSig,treeSig,RustModel.bytes]
  have second : (((RustModel.bytes s).drop 3186).drop 742).take 742 = RustModel.bytes (secondSig s) := by simp [secondSig,treeSig,RustModel.bytes]
  have last : (((RustModel.bytes s).drop 3186).drop 742).drop 742 = RustModel.bytes (lastSig s) := by simp [lastSig,treeSig,RustModel.bytes]
  rw [first,second,last,run_bind]
  unfold hypertreeVerdict
  cases a : layerVerdict pk.seed index 0 (RustModel.bytes root.val) (firstSig s) with
  | none => simp only [layerVerdict] at a; simp [a,runSpec]
  | some m1 =>
    unfold layerVerdict at a
    rw [a,run_bind]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases b : layerVerdict pk.seed index 1 m1 (secondSig s) with
    | none => unfold layerVerdict at b; simp [b,runSpec]
    | some m2 =>
      unfold layerVerdict at b
      rw [b,run_bind]
      simp only [Option.bind_some]
      cases c : layerVerdict pk.seed index 2 m2 (lastSig s) <;> unfold layerVerdict at c <;> rw [c] <;> rfl

end SphincsVerification
