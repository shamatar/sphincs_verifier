import Generated.Verifier.Funs
import Ethereum

open Aeneas Aeneas.Std SphincsRust leanSphincs OracleComp OracleSpec

namespace RustModel

abbrev Key := public_key.PublicKey (tweakable_hash.KeccakTweakableHash address.CompressedAddress 18#usize)
  address.CompressedAddress (tweakable_hash.PublicSeed 18#usize) (tweakable_hash.Node 18#usize)
  tweakable_hash.Codeword (Std.Array U8 22#usize)

def bytes (input : List U8) : Spec.Bytes := input.map fun b => UInt8.ofBitVec b.bv

def keyBytes (pk : Key) : Spec.Bytes := bytes pk.seed.val ++ bytes pk.root.val

/-- Incremental Keccak contract. Absorption appends bytes and finalization resets the state.
The returned prefix comes from the pinned specification's Keccak-256 implementation. -/
abbrev HashState := Spec.Bytes

def hash256 (input : Spec.Bytes) : Spec.Bytes := Id.run (simulateQ EthereumModel.keccak (Spec.keccak256 input))

def digest (n : Usize) (state : HashState) : Result (Std.Array U8 n) := do
  let output := hash256 state
  if h : 0 < n.val ∧ n.val ≤ 32 ∧ n.val ≤ output.length then
    .ok (.from ((output.take n.val).map fun b => (⟨b.toBitVec⟩ : U8)) (by simp [h.2.2]))
  else .fail .assertionFailure

def append (s : HashState) (chunk : Slice U8) : HashState := s ++ bytes chunk.val

private def debug : core.fmt.Debug HashState := ⟨fun _ _ => .fail .undef⟩

def hasher : keccak.KeccakReusableHasher HashState HashState where
  corefmtDebugInst := debug
  KeccakReusableHasherDirtyStateInst := {
    corefmtDebugInst := debug
    update := fun s chunk => .ok (append s chunk)
    finalize_reset_into := fun {n} s _ => do
      let hash ← digest n s
      .ok ([], id, hash)
    finalize_reset := fun n s => do
      let hash ← digest n s
      .ok (([], hash), id)
  }
  update := fun s chunk => .ok (append s chunk, id)
  digest := fun n s input => do
    let hash ← digest n (append s input)
    .ok (([], hash), id)
  digest_into := fun {n} s input _ => do
    let hash ← digest n (append s input)
    .ok ([], id, hash)
  ensure_clean := fun _ => .ok ()

def transcript : keccak.KeccakTranscript HashState where
  corefmtDebugInst := debug
  absorb := fun s chunk => .ok (append s chunk)
  finalize_reset_into := fun {n} s _ => do
    let hash ← digest n s
    .ok ([], hash)
  finalize_reset := fun n s => do
    let hash ← digest n s
    .ok (hash, [])

def verify (pk : Key) (msg : Std.Array U8 36#usize) (sig : Slice U8) : Result Bool := do
  let (answer, _, _) ← verify_ethereum hasher transcript pk msg sig [] []
  match answer with
  | .Ok () => .ok true
  | .Err _ => .ok false

end RustModel
