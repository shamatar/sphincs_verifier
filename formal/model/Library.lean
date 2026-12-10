module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- A successful computation must discharge the compiler's assumption. -/
def core.intrinsics.assume (condition : Bool) : Result Unit := massert condition

/-- Library model for the checked split followed by the shared array-reference cast in
`core::slice::split_first_chunk`. Both returned views are immutable. -/
def core.slice.Slice.split_first_chunk {T : Type} (n : Usize) (s : Slice T) :
    Result (Option (Std.Array T n × Slice T)) := .ok <|
  if h : n.val ≤ s.val.length then
    some (.from (s.val.take n.val) (by simp [h]),
          .from (s.val.drop n.val) (by have := s.property; simp; omega))
  else none

/-- The sole inhabited variant of the residual `Option<!>` is `None`, tag zero. -/
instance : Discriminant (Option Never) Isize where
  read_discriminant
    | none => 0#isize
    | some never => nomatch never
