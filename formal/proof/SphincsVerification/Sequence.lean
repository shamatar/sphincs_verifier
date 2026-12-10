import SphincsVerification.Hashes

open Aeneas Aeneas.Std WP SphincsRust leanSphincs
open tweakable_hash.KeccakTweakableHash.Insts.Sphincs_verifierTweakable_hashTweakableHashLPublicSeedNodeCodewordClause0_Bytes

namespace SphincsVerification

abbrev hashParams := tweakable_hash.KeccakTweakableHash.Insts.Sphincs_verifierTweakable_hashTweakableHashLPublicSeedNodeCodewordClause0_Bytes 18#usize compressed
abbrev Sequence := tweakable_hash.NodeSequenceHash (tweakable_hash.KeccakTweakableHash address.CompressedAddress 18#usize)
  RustModel.HashState address.CompressedAddress (tweakable_hash.PublicSeed 18#usize) Node18
  tweakable_hash.Codeword (Std.Array U8 22#usize)

theorem sequence_begin (inst : address.NodeSequenceTweak state) (seed : Node18) (a : Address22 state)
    (count : U32) :
    tweakable_hash.NodeSequenceHash.begin hashParams RustModel.transcript inst seed a count [] =
      .ok ((⟨RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val, count, false, ()⟩ : Sequence),
        fun seq => seq.transcript) := by
  unfold tweakable_hash.NodeSequenceHash.begin
  change (do
    let data ← th_sequence_begin compressed inst RustModel.transcript seed a []
    Result.ok ((⟨data,count,false,()⟩ : Sequence), fun seq : Sequence => seq.transcript)) = _
  simp [th_sequence_begin, address_as_bytes, RustModel.transcript, RustModel.append, lift, Std.Array.to_slice]

theorem sequence_absorb (s : Sequence) (node : Node18) (pos : 0 < s.remaining.val) :
    tweakable_hash.NodeSequenceHash.absorb hashParams RustModel.transcript s node ⦃ seq back =>
      seq.transcript = s.transcript ++ RustModel.bytes node.val ∧ seq.remaining.val = s.remaining.val - 1 ∧
      seq.finished = s.finished ∧ ∀ next, (back next) = {s with transcript := next.transcript} ⦄ := by
  unfold tweakable_hash.NodeSequenceHash.absorb
  have live : s.remaining > 0#u32 := pos
  simp only [massert, live, ↓reduceIte, bind_ok]
  step
  change (do
    let data ← th_sequence_absorb compressed RustModel.transcript node s.transcript
    Result.ok (({s with remaining := i, transcript := data} : Sequence), fun next : Sequence => {s with transcript := next.transcript})) ⦃ _ => _ ⦄
  simp [th_sequence_absorb, RustModel.transcript, RustModel.append, Std.Array.to_slice, lift, i_post]

theorem sequence_finish (s : Sequence) (done_ : s.remaining = 0#u32) :
    tweakable_hash.NodeSequenceHash.finish hashParams RustModel.transcript s ⦃ out next =>
      RustModel.bytes out.val = (RustModel.hash256 s.transcript).take Spec.N ∧ next.transcript = [] ⦄ := by
  have valid := digest_value s.transcript 18#usize (by decide) (by decide)
  obtain ⟨out, h, post⟩ := valid
  unfold tweakable_hash.NodeSequenceHash.finish
  have defaultNode : hashParams.HashNodeInst.coredefaultDefaultInst.default =
      .ok (Std.Array.repeat 18#usize 0#u8) := by rfl
  rw [defaultNode, bind_ok]
  unfold tweakable_hash.NodeSequenceHash.finish_into
  simp only [massert, done_, ↓reduceIte, bind_ok]
  simp [th_sequence_finish_into, node_width, RustModel.transcript, h, post, Spec.N]

end SphincsVerification
