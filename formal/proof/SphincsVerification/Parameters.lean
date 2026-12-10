import Generated.Parameters
import Scheme.Spec

open Aeneas Aeneas.Std Aeneas.Std.WP leanSphincs

namespace SphincsVerification

theorem signature_size_agrees :
    RustParams.ethereum_signature_bytes ⦃ n => n.val = Spec.SIG ⦄ := by
  simp only [RustParams.ethereum_signature_bytes, spec_ok]
  decide

theorem parameters_agree :
    RustParams.ethereum_parameters ⦃ p =>
      p.val.map (·.val) =
        [Spec.N, Spec.MSG_LEN, Spec.K, Spec.A, Spec.V, Spec.W, Spec.T, Spec.LAYERS.length]
          ++ Spec.LAYERS ⦄ := by
  simp only [RustParams.ethereum_parameters, spec_ok]
  decide

theorem context_agrees :
    RustParams.ethereum_context ⦃ bytes =>
      bytes.val.map (fun b => UInt8.ofNat b.val) = Spec.CONTEXT ⦄ := by
  simp only [RustParams.ethereum_context, spec_ok, Spec.CONTEXT]
  decide +kernel

theorem ethlib_signature_size :
    RustParams.ethlib_signature_bytes ⦃ n => n.val = 7740 ⦄ := by
  simp only [RustParams.ethlib_signature_bytes, spec_ok]
  decide

end SphincsVerification
