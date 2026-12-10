import Verifier
import Tests.Spec

open Aeneas Aeneas.Std leanSphincs

namespace KnownAnswers

/-- The review theorem uses the same interpreter as the pinned Ethereum tests. -/
example (key message signature : Spec.Bytes) :
    EthereumModel.verify key message signature = Tests.Spec.run (Spec.verify key message signature) := rfl

private def asU8 (xs : Spec.Bytes) : List U8 := xs.map fun x => ⟨x.toBitVec⟩

private def asArray (n : Usize) (xs : Spec.Bytes) : Option (Std.Array U8 n) :=
  if h : xs.length = n.val then some (.from (asU8 xs) (by simp [asU8, h])) else none

private def agrees (key msg sig : Spec.Bytes) (expected : Bool) : Bool := Id.run do
  let some seed := asArray 18#usize (key.take 18) | return false
  let some root := asArray 18#usize (key.drop 18) | return false
  let some m := asArray 36#usize msg | return false
  if h : (asU8 sig).length ≤ Usize.max then
    let s : Slice U8 := .from (asU8 sig) h
    match (RustModel.verify ⟨seed, root⟩ m s).match with
    | .ok answer => return answer == expected && answer == EthereumModel.verify key msg sig
    | _ => return false
  return false

open Tests.Spec in
#guard agrees publicKey message signature true

open Tests.Spec in
#guard agrees publicKey message.reverse signature false

open Tests.Spec in
#guard agrees publicKey message (signature.dropLast ++ [signature.getLastD 0 ^^^ 1]) false

open Tests.Spec in
#guard agrees highPublicKey message highSignature true

open Tests.Spec in
#guard agrees highPublicKey message sum341Signature false

open Tests.Spec in
#guard agrees highPublicKey message highSignature.dropLast false

open Tests.Spec in
#guard agrees highPublicKey message (highSignature ++ [0]) false

open Tests.Spec in
#guard agrees rootBitPublicKey message rootBitSignature false

end KnownAnswers
