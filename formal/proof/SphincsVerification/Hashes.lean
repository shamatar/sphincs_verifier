import SphincsVerification.Framing

open Aeneas Aeneas.Std WP SphincsRust leanSphincs
open tweakable_hash.KeccakTweakableHash.Insts.Sphincs_verifierTweakable_hashTweakableHashLPublicSeedNodeCodewordClause0_Bytes

namespace SphincsVerification

abbrev compressed := address.CompressedAddress.Insts.Sphincs_verifierAddressAddressLayoutArrayU822
abbrev Address22 (state : Type) := address.Address state address.CompressedAddress (Std.Array U8 22#usize)
abbrev Node18 := Std.Array U8 18#usize

theorem digest_value (data : Spec.Bytes) (n : Usize) (pos : 0 < n.val) (bound : n.val ≤ 32) :
    ∃ out, RustModel.digest n data = .ok out ∧ RustModel.bytes out.val = (RustModel.hash256 data).take n.val := by
  have post := digest_prefix n data pos bound
  cases h : RustModel.digest n data <;> simp_all

theorem node_width :
    tweakable_hash.KeccakTweakableHash.NODE_BYTES_ARE_VALID address.CompressedAddress 18#usize = .ok () := by
  simp [tweakable_hash.KeccakTweakableHash.NODE_BYTES_ARE_VALID, global_simps, massert]

theorem address_as_bytes (inst : address.Tweak state) (a : Address22 state) :
    address.Address.as_bytes inst compressed a = .ok a.bytes.to_slice := by rfl

/-- One input node and one address are hashed, truncated to N bytes, and the hasher resets. -/
theorem hash_single (inst : address.SingleNodeTweak state) (seed node dest : Node18) (a : Address22 state) :
    th_single_into compressed inst RustModel.hasher seed a node [] dest ⦃ state out =>
      state = [] ∧ RustModel.bytes out.val = (RustModel.hash256
        (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes node.val)).take Spec.N ⦄ := by
  obtain ⟨out, h, post⟩ := digest_value
    (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes node.val) 18#usize (by decide) (by decide)
  simp only [List.append_assoc] at h post
  simp [th_single_into, node_width, address_as_bytes, RustModel.hasher, RustModel.append,
    Std.Array.to_slice, lift, h, post, Spec.N]

/-- The ordered left and right node buffers are both included in the hash. -/
theorem hash_pair (inst : address.NodePairTweak state) (seed left right dest : Node18) (a : Address22 state) :
    th_pair_into compressed inst RustModel.hasher seed a left right [] dest ⦃ state out =>
      state = [] ∧ RustModel.bytes out.val = (RustModel.hash256
        (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++
          (RustModel.bytes left.val ++ RustModel.bytes right.val))).take Spec.N ⦄ := by
  obtain ⟨out, h, post⟩ := digest_value
    (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes left.val ++ RustModel.bytes right.val)
    18#usize (by decide) (by decide)
  simp only [List.append_assoc] at h post
  simp [th_pair_into, node_width, address_as_bytes, RustModel.hasher, RustModel.append,
    Std.Array.to_slice, lift, h, post, Spec.N]

/-- WOTS+C uses all 32 hash bytes and appends the unmodified four counter bytes. -/
theorem hash_codeword (seed message : Node18) (a : Address22 address.WotsEncoding)
    (counter : wots.Counter) (dest : tweakable_hash.Codeword) :
    th_codeword_into compressed RustModel.hasher seed a message counter [] dest ⦃ state out =>
      state = [] ∧ RustModel.bytes out.val = RustModel.hash256
        (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes message.val ++ RustModel.bytes counter.val) ⦄ := by
  obtain ⟨out, h, post⟩ := digest_value
    (RustModel.bytes seed.val ++ RustModel.bytes a.bytes.val ++ RustModel.bytes message.val ++ RustModel.bytes counter.val)
    32#usize (by decide) (by decide)
  simp only [List.append_assoc] at h post
  simp [th_codeword_into, address_as_bytes, RustModel.hasher, RustModel.append, wots.Counter.as_bytes,
    Std.Array.to_slice, lift, h, post, hash256_length]

end SphincsVerification
