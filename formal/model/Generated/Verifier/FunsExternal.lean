module
public import Generated.Verifier.Types
public import Library
@[expose] public section

open Aeneas Aeneas.Std Result SphincsRust

/-- Formatting is outside the verified computation. A successful computation cannot
depend on an invocation of either unsupported formatting operation. -/
def Slice.Insts.CoreFmtDebug.fmt {T : Type _} (_ : core.fmt.Debug T)
    (_ : Slice T) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) := .fail .undef

def core.marker.PhantomData.Insts.CoreFmtDebug.fmt {T : Type _}
    (_ : core.marker.PhantomData T) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) := .fail .undef

def core.marker.PhantomData.Insts.CoreCloneClone.clone {T : Type _}
    (marker : core.marker.PhantomData T) : Result (core.marker.PhantomData T) := .ok marker

def core.iter.traits.iterator.Iterator.all.default {I F A : Type _}
    (iter : core.iter.traits.iterator.Iterator I A) (pred : core.ops.function.FnMut F A Bool)
    (i : I) (f : F) : Result (Bool × I) := do
  let (item, next) ← iter.next i
  match item with
  | none => ok (true, next)
  | some a =>
    let (continueLoop, newF) ← pred.call_mut f a
    if continueLoop then core.iter.traits.iterator.Iterator.all.default iter pred next newF
    else ok (false, next)
partial_fixpoint

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {A F : Type _}
    (pred : core.ops.function.FnMut F A Bool) (i : core.slice.iter.Iter A) (f : F) :=
  core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter A) pred i f

def core.num.U32.ilog2 (n : U32) : Result U32 := do
  massert (0 < n.val)
  ok ⟨BitVec.ofNat 32 n.val.log2⟩

def core.num.U64.checked_shr (n : U64) (amount : U32) : Result (Option U64) :=
  .ok (if amount.val < 64 then some ⟨n.bv >>> amount.val⟩ else none)

/-- Charon treats `Option::ok_or` as a total, pure operation in optimized MIR. -/
def SphincsRust.core.option.Option.ok_or {T E : Type _} (value : Option T) (error : E) :
    Aeneas.Std.core.result.Result T E :=
  match value with
  | some x => .Ok x
  | none => .Err error

theorem SphincsRust.core.option.Option.ok_or_model {T E : Type _} (x : Option T) (e : E) :
    Aeneas.Std.core.option.Option.ok_or x e = Result.ok (SphincsRust.core.option.Option.ok_or x e) := by
  cases x <;> rfl
