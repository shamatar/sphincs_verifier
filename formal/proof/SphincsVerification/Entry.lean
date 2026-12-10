import Verifier
import SphincsVerification.Length

open Aeneas Aeneas.Std SphincsRust leanSphincs

namespace SphincsVerification

/-- Every malformed slice is rejected before the recovery or hash backend is called.
The hasher and transcript are returned unchanged. -/
theorem verify_wrong_length {H T D : Type}
    (h : keccak.KeccakReusableHasher H D) (t : keccak.KeccakTranscript T)
    (pk : RustModel.Key) (msg : Std.Array U8 36#usize) (sig : Slice U8)
    (hs : H) (ts : T) (bad : sig.val.length ≠ 5646) :
    verify_ethereum h t pk msg sig hs ts = .ok (.Err
      (if sig.val.length < 5646 then .SignatureTooShort else .SignatureTooLong), hs, ts) := by
  unfold verify_ethereum
  dsimp only
  by_cases lt : sig.val.length < 5646
  · rw [check_length_short sig.len 5646#usize lt, bind_ok, ite_eq_left lt]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · have gt : (5646#usize).val < sig.len.val := by change 5646 < sig.val.length; omega
    rw [check_length_long sig.len 5646#usize gt, bind_ok, ite_eq_right lt]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- The full entry point and the Ethereum model agree on every malformed
signature length. The key, message and signature contents are arbitrary. -/
theorem malformed_signature_agreement (pk : RustModel.Key)
    (msg : Aeneas.Std.Array U8 36#usize) (sig : Slice U8)
    (malformed : sig.val.length ≠ Spec.SIG) :
    RustModel.verify pk msg sig =
      .ok (EthereumModel.verify (RustModel.keyBytes pk) (RustModel.bytes msg.val) (RustModel.bytes sig.val)) := by
  have refReject : Spec.verify (RustModel.keyBytes pk) (RustModel.bytes msg.val) (RustModel.bytes sig.val) =
      pure false := by simp [Spec.verify, RustModel.bytes, malformed]
  have size : Spec.SIG = 5646 := by decide
  unfold RustModel.verify
  rw [verify_wrong_length _ _ _ _ _ _ _ (size ▸ malformed)]
  simp [EthereumModel.verify, refReject]

end SphincsVerification
