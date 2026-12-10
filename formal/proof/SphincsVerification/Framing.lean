import Verifier
import SphincsVerification.Constants

open Aeneas Aeneas.Std WP SphincsRust leanSphincs OracleComp OracleSpec

namespace SphincsVerification

theorem hash256_length (data : Spec.Bytes) : (RustModel.hash256 data).length = 32 := by
  simp [RustModel.hash256, Spec.keccak256, Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

theorem digest_prefix (n : Usize) (data : Spec.Bytes) (pos : 0 < n.val) (bound : n.val ≤ 32) :
    RustModel.digest n data ⦃ out => RustModel.bytes out.val = (RustModel.hash256 data).take n.val ⦄ := by
  have fits : n.val ≤ (RustModel.hash256 data).length := by simpa [hash256_length] using bound
  simp [RustModel.digest, pos, bound, fits, RustModel.bytes, List.map_map,
    Function.comp_def, Std.Array.from_val]

private abbrev ctx := params.LeanSphincs.Insts.Sphincs_verifierMessage_digestMessageContext

private abbrev context := params.LeanSphincs.Insts.Sphincs_verifierMessage_digestMessageContext.CONTEXT

theorem context_bytes : RustModel.bytes context.val = Spec.CONTEXT := by
  simp [context, RustModel.bytes, global_simps, Spec.CONTEXT]
  decide +kernel

theorem frame_bytes : message_digest.FramedKeccakMessageDigest.FRAME 18#usize 36#usize forsParams treeParams ctx =
    .ok (Std.Array.make 2#usize [0#u8, 40#u8]) := by
  unfold message_digest.FramedKeccakMessageDigest.FRAME
  rw [digest_bytes, bind_ok]
  have clen : context.len.val = 40 := by simp [context, global_simps]
  have limit : 24#usize ≤ message_digest.KECCAK256_BYTES := by simp [global_simps]
  simp only [massert, limit, ↓reduceIte, bind_ok, lift]
  have bound : context.len ≤ UScalar.cast .Usize core.num.U8.MAX := by
    change context.len.val ≤ _
    rw [clen]
    rw [U8.cast_Usize_val_eq]
    decide +kernel
  have size : UScalar.cast .U8 context.len = 40#u8 := by scalar_tac
  simp [bound, size]

abbrev hashMessage := message_digest.FramedKeccakMessageDigest.Insts.Sphincs_verifierMessage_digestMessageDigestClause0_HashFTArrayU8MRandomizerFramedDigestClause1_AddressLayoutPublicSeedNodeClause1_CodewordClause1_Clause4_BytesClause0_Clause4_AddressLayoutClause0_Clause4_PublicSeedClause0_Clause4_NodeClause0_Clause4_CodewordClause0_Clause4_Clause4_BytesClause2_WotsClause2_Clause4_AddressLayoutClause2_Clause4_PublicSeedClause2_Clause4_NodeClause2_Clause4_CodewordClause2_Clause4_Clause4_BytesClause2_Clause5_Clause4_AddressLayoutClause2_Clause5_Clause4_PublicSeedClause2_Clause5_Clause4_NodeClause2_Clause5_Clause4_CodewordClause2_Clause5_Clause4_Clause4_Bytes.hash_message (M := 36#usize)
  params.LeanSphincs.Insts.Sphincs_verifierForsForsKeccakTweakableHashCompressedAddress18CompressedAddressPublicSeed18Node18CodewordArrayU822
  (tweakable_hash.KeccakTweakableHash.Insts.Sphincs_verifierTweakable_hashTweakableHashLPublicSeedNodeCodewordClause0_Bytes
  18#usize
  address.CompressedAddress.Insts.Sphincs_verifierAddressAddressLayoutArrayU822)
  params.LeanSphincs.Insts.Sphincs_verifierHypertreeHypertreeKeccakTweakableHashCompressedAddress18LeanSphincsCompressedAddressPublicSeed18Node18CodewordArrayU822CompressedAddressPublicSeed18Node18CodewordArrayU822
  params.LeanSphincs.Insts.Sphincs_verifierMessage_digestMessageContext RustModel.hasher

theorem hash_message (r : Std.Array U8 18#usize) (pk : RustModel.Key) (msg : Std.Array U8 36#usize) :
    hashMessage r pk msg [] ⦃ out state =>
      RustModel.bytes out.val =
        RustModel.hash256 (RustModel.bytes r.val ++ RustModel.keyBytes pk ++ Spec.FRAME ++ RustModel.bytes msg.val) ∧
      state = [] ⦄ := by
  unfold hashMessage message_digest.FramedKeccakMessageDigest.Insts.Sphincs_verifierMessage_digestMessageDigestClause0_HashFTArrayU8MRandomizerFramedDigestClause1_AddressLayoutPublicSeedNodeClause1_CodewordClause1_Clause4_BytesClause0_Clause4_AddressLayoutClause0_Clause4_PublicSeedClause0_Clause4_NodeClause0_Clause4_CodewordClause0_Clause4_Clause4_BytesClause2_WotsClause2_Clause4_AddressLayoutClause2_Clause4_PublicSeedClause2_Clause4_NodeClause2_Clause4_CodewordClause2_Clause4_Clause4_BytesClause2_Clause5_Clause4_AddressLayoutClause2_Clause5_Clause4_PublicSeedClause2_Clause5_Clause4_NodeClause2_Clause5_Clause4_CodewordClause2_Clause5_Clause4_Clause4_Bytes.hash_message
  simp only [RustModel.hasher, lift, bind_ok, tweakable_hash.PublicSeed.as_bytes,
    tweakable_hash.Node.as_bytes, frame_bytes, RustModel.append]
  simp only [List.nil_append, Std.Array.to_slice, Slice.from_val,
    context_bytes, RustModel.keyBytes, Spec.FRAME, List.append_assoc]
  let data := RustModel.bytes r.val ++ (RustModel.bytes pk.seed.val ++
    (RustModel.bytes pk.root.val ++ ([0, 40] ++ (Spec.CONTEXT ++ RustModel.bytes msg.val))))
  have prefixSpec := digest_prefix 32#usize data (by decide) (by decide)
  have two : RustModel.bytes (Std.Array.make 2#usize [0#u8, 40#u8]).val = [0,40] := by
    simp [RustModel.bytes, Std.Array.make]
  simp only [two]
  cases hd : RustModel.digest 32#usize data <;>
    simp_all [data, hash256_length]

end SphincsVerification
