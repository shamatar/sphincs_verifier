import SphincsVerification
import Equivalence

open Lean in
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``SphincsReview.verifier_equivalence, ``SphincsVerification.malformed_signature_agreement,
               ``SphincsVerification.wots_recover, ``SphincsVerification.fors_slice,
               ``SphincsVerification.recover_hypertree, ``SphincsVerification.verify_exact,
               ``SphincsVerification.message_digest_agrees, ``SphincsVerification.ethereum_position,
               ``SphincsVerification.ethereum_wots_sum, ``SphincsVerification.hash_single,
               ``SphincsVerification.hash_pair, ``SphincsVerification.hash_codeword,
               ``SphincsVerification.sequence_begin, ``SphincsVerification.sequence_absorb,
               ``SphincsVerification.sequence_finish, ``SphincsVerification.read_bits_correct, ``SphincsVerification.ethereum_wots_digit, ``SphincsVerification.root_mismatch,
               ``SphincsVerification.read_into_success, ``SphincsVerification.read_into_short,
               ``SphincsVerification.check_length_equal, ``SphincsVerification.parameters_agree,
               ``SphincsVerification.context_agrees, ``SphincsVerification.ethlib_signature_size] do
    for axiomName in ← collectAxioms decl do
      unless permitted.contains axiomName do
        throwError "{decl} uses unexpected axiom {axiomName}"
