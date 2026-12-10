import Verifier
import SphincsVerification.Exact

open Aeneas.Std leanSphincs

namespace SphincsReview

/-- Agreement for every typed Rust public key and message, and every representable
signature slice. A successful result requires termination without a Rust panic.
The hash backend in `RustModel.verify` implements the Keccak contract in the model. -/
def VerifierEquivalence : Prop :=
  ∀ (pk : RustModel.Key) (msg : Aeneas.Std.Array U8 36#usize) (sig : Slice U8),
    RustModel.verify pk msg sig =
      .ok (EthereumModel.verify (RustModel.keyBytes pk) (RustModel.bytes msg.val) (RustModel.bytes sig.val))

/-- The Aeneas extraction terminates and has the same acceptance decision as the
pinned Ethereum verifier for every input under the reviewed Keccak contract. -/
theorem verifier_equivalence : VerifierEquivalence := by
  intro pk msg sig
  by_cases size : sig.val.length = 5646
  · exact SphincsVerification.verify_exact pk msg sig size
  · apply SphincsVerification.malformed_signature_agreement
    simpa only [show Spec.SIG = 5646 by decide] using size

end SphincsReview
