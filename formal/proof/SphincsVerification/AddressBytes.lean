import SphincsVerification.Hashes
import SphincsVerification.BigEndian

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private abbrev isZero := address.all_zero.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool

private theorem all_zero_loop (it : core.slice.iter.Iter U8)
    (zeros : ∀ b ∈ it.slice.val, b = 0#u8) :
    core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter U8) isZero it ()
      ⦃ zero _ => zero = true ⦄ := by
  rw [core.iter.traits.iterator.Iterator.all.default]
  by_cases live : it.i < it.slice.val.length
  · have b : it.slice.val[it.i] = 0#u8 := zeros _ (List.getElem_mem live)
    have advance : (core.iter.traits.iterator.IteratorSliceIter U8).next it =
        .ok (some 0#u8, ⟨it.slice,it.i+1⟩) := by
      change core.slice.iter.IteratorSliceIter.next it = _
      simp only [core.slice.iter.IteratorSliceIter.next, show it.i < it.slice.len from live, ↓reduceDIte]
      change Result.ok (some it.slice.val[it.i], _) = _
      rw [b]
    rw [advance, bind_ok]
    change (do
      let (yes,f) ← isZero.call_mut () 0#u8
      if yes then core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter U8) isZero ⟨it.slice,it.i+1⟩ f
      else Result.ok (false, (⟨it.slice,it.i+1⟩ : core.slice.iter.Iter U8))) ⦃ zero _ => zero = true ⦄
    have zero : isZero.call_mut () 0#u8 = .ok (true,()) := by rfl
    rw [zero, bind_ok]
    exact all_zero_loop ⟨it.slice,it.i+1⟩ zeros
  · simp [core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next, live]
termination_by it.slice.val.length - it.i
decreasing_by omega

theorem address_all_zero (s : Slice U8) (zeros : ∀ b ∈ s.val, b = 0#u8) :
    address.all_zero s = .ok true := by
  unfold address.all_zero core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  simp only [core.slice.Slice.iter, bind_ok]
  have h := all_zero_loop ⟨s,0⟩ zeros
  cases e : core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter U8) isZero ⟨s,0⟩ () with
  | ret p =>
    rcases p with ⟨b,it⟩
    simp_all [isZero]
  | _ => simp_all

/-- The byte serialization used by the generated address writer is Ethereum's
eight-byte big-endian encoding for every 64-bit value. -/
theorem rust_be_word (x : U64) :
    RustModel.bytes (core.num.U64.to_be_bytes x).val = Spec.be 8 x.val := by
  simp only [core.num.U64.to_be_bytes, Std.Array.from_val, RustModel.bytes, List.map_map,
    Spec.be, BitVec.toBEBytes, List.map_reverse, List.reverse_inj]
  apply List.ext_getElem
  · simp [BitVec.toLEBytes_length]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hi : i < 8 := by simpa using h₂
    have inv : i < x.bv.toLEBytes.length := by simpa only [List.length_map] using h₁
    have live : 8*i+j < 64 := by omega
    change x.bv.toLEBytes[i].getLsbD j = (BitVec.ofNat 8 (x.val / 256^i)).getLsbD j
    rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_toLEBytes_eq_getElem _ _ _ inv hj live,
      BitVec.getLsbD_ofNat, ← Spec.sign_two_pow_mul, Nat.testBit_div_two_pow]
    simp [hj, BitVec.getElem_eq_testBit_toNat, Nat.add_comm]

end SphincsVerification
