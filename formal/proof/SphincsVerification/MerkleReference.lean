import SphincsVerification.Merkle
import SphincsVerification.Interpret

open Aeneas Aeneas.Std leanSphincs OracleComp OracleSpec

namespace SphincsVerification

private def climbBlocks (hash : Nat → Nat → Spec.Bytes → Spec.Bytes)
    (level idx : Nat) (value : Spec.Bytes) : List Spec.Bytes → Spec.Bytes
  | [] => value
  | sibling :: rest =>
    let next := hash level (idx/2) (if idx%2=0 then value++sibling else sibling++value)
    climbBlocks hash (level+1) (idx/2) next rest

private theorem climb_blocks_eq (seed : Spec.Bytes) (adrs : Nat → Nat → Spec.Bytes)
    (path : List (List U8)) (size : ∀ p ∈ path, p.length = Spec.N)
    (tail_ : List U8) (level idx : Nat) (value : Spec.Bytes) :
    climbPath seed adrs level idx value (path.flatten ++ tail_) path.length =
      climbBlocks (fun l i children => (RustModel.hash256 (seed ++ adrs l i ++ children)).take Spec.N)
        level idx value (path.map RustModel.bytes) := by
  induction path generalizing level idx value with
  | nil => rfl
  | cons sibling rest ih =>
    have h := size sibling (by simp)
    simp only [List.length_cons, List.flatten_cons, List.map_cons, climbPath, climbBlocks, List.append_assoc,
      ← h, List.take_left, List.drop_left]
    rw [h]
    have tailSize : ∀ p ∈ rest, p.length = Spec.N := fun p hp => size p (by simp [hp])
    simpa [List.append_assoc] using ih tailSize (level+1) (idx/2) _

private theorem climb_reference (node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes)
    (path : List Spec.Bytes) (z index : Nat) (value : Spec.Bytes) :
    runSpec ((path.zipIdx z).foldlM (fun value (sibling,k) =>
        node (k+1) (index/2^(k+1)) (if index/2^k%2=0 then value++sibling else sibling++value)) value) =
      climbBlocks (fun l i children => Id.run (simulateQ EthereumModel.keccak (node l i children)))
        (z+1) (index/2^z) value path := by
  rw [run_fold]
  induction path generalizing z value with
  | nil => simp [climbBlocks]
  | cons sibling rest ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, climbBlocks]
    simpa [Nat.div_div_eq_div_mul, pow_succ] using ih (z+1) _

/-- Interpreting Ethereum's authentication-path fold gives the same ordering of
children and sequence of parent addresses as the Rust byte-stream fold. -/
theorem merkle_reference (seed : Spec.Bytes) (adrs : Nat → Nat → Spec.Bytes)
    (path : List (List U8)) (size : ∀ p ∈ path, p.length = Spec.N)
    (tail_ : List U8) (index : Nat) (value : Spec.Bytes) :
    climbPath seed adrs 1 index value (path.flatten ++ tail_) path.length =
      Id.run (simulateQ EthereumModel.keccak (Spec.climb (fun l i => Spec.th seed (adrs l i))
        value index (path.map RustModel.bytes))) := by
  rw [climb_blocks_eq _ _ _ size]
  simpa [Spec.climb, run_th, runSpec, Spec.th, RustModel.hash256] using
    (climb_reference (fun l i => Spec.th seed (adrs l i)) (path.map RustModel.bytes) 0 index value).symm

end SphincsVerification
