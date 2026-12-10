import SphincsVerification.AddressBytes

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private theorem be_nth (w x i : Nat) (hi : i < w) :
    (Spec.be w x)[i]'(by simp [Spec.be, hi]) = (x / 256^(w-1-i)).toUInt8 := by
  simp [Spec.be, List.getElem_reverse]

private theorem be_low (x n : Nat) (hn : n ≤ 8) : (Spec.be 8 x).drop (8-n) = Spec.be n x := by
  apply List.ext_getElem
  · simp [Spec.be]; omega
  · intro i hi hj
    have h : i < n := by simpa [Spec.be] using hj
    rw [List.getElem_drop, be_nth _ _ _ (by omega), be_nth _ _ _ h]
    congr 3; omega

private theorem be_high (x n : Nat) (hn : n ≤ 8) (fits : x < 256^n) :
    ∀ b ∈ (Spec.be 8 x).take (8-n), b = 0 := by
  intro b member
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
  have live : i < 8 - n := by simpa [Spec.be] using hi
  rw [List.getElem_take, be_nth _ _ _ (by omega)]
  have bound : x < 256^(8-1-i) := fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt bound]
  rfl

/-- The compressed address writer preserves bytes outside its field and writes
exactly Ethereum's fixed-width big-endian encoding inside it. -/
theorem write_address (a : Address22 state) (field : core.ops.range.Range Usize) (value : α)
    (conversion : core.convert.Into α U64) (word : U64) (converted : conversion.into value = .ok word)
    (ordered : field.start.val ≤ field.end.val) (inside : field.end.val ≤ 22)
    (n : Nat) (width : field.end.val - field.start.val = n) (short : n ≤ 8) (fits : word.val < 256^n) :
    address.Address.set compressed conversion a field value ⦃ out => RustModel.bytes out.bytes.val =
      (RustModel.bytes a.bytes.val).take field.start.val ++ Spec.be n word.val ++
        (RustModel.bytes a.bytes.val).drop field.end.val ⦄ := by
  unfold address.Address.set
  have borrow :=  Std.Array.Insts.CoreConvertAsMutSlice.as_mut.spec a.bytes
  apply spec_bind borrow
  rintro ⟨s,back⟩ ⟨hs, hlen, restore⟩
  step
  rename_i writeBack
  rw [converted, bind_ok]
  step
  have nbytes : RustModel.bytes value1.val = Spec.be 8 word.val := by
    rw [← rust_be_word, value1_post]
    simp [core.num.U64.to_be_bytes]
  have size : value1.to_slice.len.val = 8 := by simp [Std.Array.to_slice]
  have fsize : out.len.val = n := out_post1.trans width
  have finish (v : Slice U8) (vlen : v.length = n) (vbytes : RustModel.bytes v.val = Spec.be n word.val) :
      RustModel.bytes (back (writeBack v)).val =
        (RustModel.bytes a.bytes.val).take field.start.val ++ Spec.be n word.val ++ (RustModel.bytes a.bytes.val).drop field.end.val := by
    rw [out_post2]
    have restored : (s.setSlice! field.start.val v.val).length = 22 := by
      simp only [Slice.length, Slice.setSlice!_val, List.setSlice!]
      have p : s.val.length = 22 := hlen
      have q : v.val.length = n := vlen
      simp [p, q]; omega
    rw [restore _ restored, Slice.setSlice!_val]
    have endpoint : field.start.val + v.val.length = field.end.val := by change v.val.length = n at vlen; omega
    have capacity : v.val.length ≤ 22 - field.start.val := by omega
    simp [List.setSlice!, RustModel.bytes, min_eq_left capacity, endpoint, hs, ← vbytes]
  simp only [lift, bind_ok]
  by_cases big : out.len ≥ value1.to_slice.len
  · simp only [ite_eq_left big]
    have eight : n = 8 := by change value1.to_slice.len.val ≤ out.len.val at big; omega
    step
    step
    have noPad : i5.val = 0 := by omega
    have plen : padding.val.length = 0 := padding_post.trans noPad
    have lowlen : low.length = 8 := by omega
    step
    step
    have zeroLength : padding.length = 0 := plen
    have full : value1.to_slice.length = 8 := by simp [Std.Array.to_slice]
    have eqs := padding_post4 padding1 low1 (by omega) (by rw [low1_post]; omega)
    apply finish _ (eqs.2.trans (out_post1.trans width))
    rw [eqs.1,padding1_post1,zeroLength,low1_post,eight]
    simpa [Std.Array.to_slice] using nbytes
  · simp only [ite_eq_right big]
    step
    step
    have cut : i5.val = 8-n := by omega
    have highBytes : RustModel.bytes high.val = (Spec.be 8 word.val).take (8-n) := by
      rw [high_post2, cut, Std.Array.val_to_slice, ← nbytes]
      simp [RustModel.bytes]
    have zeros : ∀ b ∈ high.val, b = 0#u8 := by
      intro b member
      have mem : UInt8.ofBitVec b.bv ∈ RustModel.bytes high.val := List.mem_map_of_mem member
      rw [highBytes] at mem
      have h := be_high word.val n short fits _ mem
      apply UScalar.val_eq_imp
      exact congrArg UInt8.toNat h
    rw [address_all_zero high zeros, bind_ok]
    simp only [massert, ↓reduceIte, bind_ok]
    have full : value1.to_slice.length = 8 := by simp [Std.Array.to_slice]
    have lowlen : low.length = n := by omega
    apply spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (out_post1.trans (width.trans lowlen.symm)))
    intro copied eq
    rw [eq]
    simp only [spec_ok]
    apply finish _ lowlen
    rw [high_post3, cut, Std.Array.val_to_slice, ← be_low _ _ short, ← nbytes]
    simp [RustModel.bytes]

end SphincsVerification
