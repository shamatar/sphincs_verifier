import Verifier

open Aeneas Aeneas.Std WP leanSphincs OracleComp OracleSpec

namespace SphincsVerification

theorem result_witness {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ x, m = .ok x ∧ p x := by
  cases eq : m <;> simp_all

abbrev runSpec {α : Type} (action : Spec.Perm α) := Id.run (simulateQ EthereumModel.keccak action)

theorem run_bind (a : Spec.Perm α) (f : α → Spec.Perm β) :
    runSpec (a >>= f) = runSpec (f (runSpec a)) := by simp [runSpec]

theorem run_th (p address x : Spec.Bytes) :
    runSpec (Spec.th p address x) = (RustModel.hash256 (p ++ address ++ x)).take Spec.N := by
  simp [runSpec, Spec.th, RustModel.hash256]

theorem run_fold (f : β → α → Spec.Perm β) (xs : List α) (a : β) :
    runSpec (xs.foldlM f a) = xs.foldl (fun acc x => runSpec (f acc x)) a := by
  induction xs generalizing a with
  | nil => simp [runSpec]
  | cons x xs ih => rw [List.foldlM_cons, run_bind, ih, List.foldl_cons]

theorem run_mapM (f : α → Spec.Perm β) (xs : List α) :
    runSpec (xs.mapM f) = xs.map (fun x => runSpec (f x)) := by
  induction xs with
  | nil => simp [runSpec]
  | cons x xs ih => simpa [runSpec] using congrArg (List.cons (runSpec (f x))) ih

end SphincsVerification
