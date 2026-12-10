import Generated.Verifier.Funs

open Aeneas.Std SphincsRust

namespace SphincsVerification

theorem check_length_short (actual expected : Usize) (h : actual.val < expected.val) :
    verifier.check_signature_length actual expected =
      .ok (.Err .SignatureTooShort) := by
  simp [verifier.check_signature_length, core.cmp.impls.OrdUsize.cmp, Nat.compare_eq_lt.mpr h, lift]

theorem check_length_equal (actual expected : Usize) (h : actual.val = expected.val) :
    verifier.check_signature_length actual expected = .ok (.Ok ()) := by
  simp [verifier.check_signature_length, core.cmp.impls.OrdUsize.cmp, h, lift]

theorem check_length_long (actual expected : Usize) (h : expected.val < actual.val) :
    verifier.check_signature_length actual expected =
      .ok (.Err .SignatureTooLong) := by
  simp [verifier.check_signature_length, core.cmp.impls.OrdUsize.cmp, Nat.compare_eq_gt.mpr h, lift]

end SphincsVerification
