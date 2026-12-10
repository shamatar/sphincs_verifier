import SphincsVerification.MerkleReference
import SphincsVerification.Blocks

open Aeneas Aeneas.Std leanSphincs

namespace SphincsVerification

private theorem fold_congr_mem (f g : β → α → β) (l : List α) (a : β)
    (same : ∀ x ∈ l, ∀ v, f v x = g v x) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons h t ih =>
    rw [List.foldl_cons,List.foldl_cons,same h (by simp)]
    apply ih
    intro x hx
    exact same x (by simp [hx])

private theorem parent_index (c i z : Nat) (level : z ≤ 10) :
    (c*2^10+i)/2^z = c*2^(10-z) + i/2^z := by
  have factor : 2^10 = 2^(10-z)*2^z := by rw [← pow_add]; congr 1; omega
  rw [factor, ← Nat.mul_assoc, Nat.mul_comm (c*2^(10-z)), Nat.mul_add_div (Nat.two_pow_pos _)]

private theorem child_side (c i z : Nat) (level : z < 10) :
    (c*2^10+i)/2^z%2 = i/2^z%2 := by
  rw [parent_index _ _ _ (by omega)]
  have exponent : 10-z = (9-z)+1 := by omega
  rw [exponent,pow_succ,← Nat.mul_assoc]
  omega

/-- Ethereum addresses each FORS tree locally. Rust folds with an index that
also contains the tree number in its high bits. -/
theorem fors_climb (seed : Node18) (tree leaf c index : Nat) (value : Spec.Bytes)
    (path : List (List U8)) (len : path.length = 10) (sized : ∀ b ∈ path, b.length = 18) (tail_ : List U8) :
    climbPath (RustModel.bytes seed.val) (fun z i => Spec.adrs 0 tree Spec.FORS_TREE leaf z i)
      1 (c*2^10+index) value (path.flatten ++ tail_) path.length =
    runSpec (Spec.climb (Spec.forsNode (RustModel.bytes seed.val) tree leaf c) value index (path.map RustModel.bytes)) := by
  rw [merkle_reference _ _ _ sized]
  unfold Spec.climb
  change runSpec (_ : Spec.Perm Spec.Bytes) = runSpec _
  rw [run_fold,run_fold]
  apply fold_congr_mem
  rintro ⟨s,z⟩ member v
  have h : z < 10 := by simpa [len] using List.snd_lt_of_mem_zipIdx member
  dsimp only
  rw [child_side c index z h, parent_index c index (z+1) (by omega)]
  rfl

end SphincsVerification
