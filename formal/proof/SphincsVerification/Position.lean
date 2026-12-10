import SphincsVerification.Constants
import Scheme.Spec

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

private abbrev heights := Std.Array.to_slice (Std.Array.make 3#usize [5#u32, 5#u32, 18#u32])
private abbrev rangeNext := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize

private theorem stop_position (s e : Usize) (tree : U64) (leaf : U32) :
    hypertree.position_in_layers_loop ⟨s,e,true⟩ heights tree leaf = .ok (tree,leaf) := by
  rw [hypertree.position_in_layers_loop]
  simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.is_empty]

private theorem advance_position (r r' : core.ops.range.RangeInclusive Usize) (level : Usize)
    (h : U32) (t : U64) (l : U32) (mask : U64)
    (next : rangeNext r = .ok (some level, r'))
    (access : heights.index_usize level = .ok h)
    (width : h.val < 32) (bits : mask.val = 2^h.val - 1) :
    ∃ (t' : U64) (l' : U32),
      hypertree.position_in_layers_loop r heights t l = hypertree.position_in_layers_loop r' heights t' l' ∧
      t'.val = t.val / 2^h.val ∧ l'.val = t.val % 2^h.val := by
  unfold rangeNext at next
  rw [hypertree.position_in_layers_loop, next, bind_ok]
  simp only [bind_ok, lift]
  have shifted : (1#u64 <<< h : Result U64) ⦃ x => x.val = 2^h.val ⦄ := by
    have fits : 2^h.val < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
    step
    simp_all [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  have sub : ∀ (v : U64), v.val = 2^h.val → (v - 1#u64 : Result U64) ⦃ m => m = mask ⦄ := by
    intro v hv
    have pos : 0 < 2^h.val := Nat.two_pow_pos _
    step
    apply UScalar.val_eq_imp
    omega
  have shift : (t >>> h : Result U64) ⦃ out => out.val = t.val / 2^h.val ⦄ := by
    step
    simp_all [Nat.shiftRight_eq_div_pow]
  obtain ⟨v, hv, vval⟩ : ∃ v, (1#u64 <<< h : Result U64) = .ok v ∧ v.val = 2^h.val := by
    cases e : (1#u64 <<< h : Result U64) <;> simp_all
  have es : (v - 1#u64 : Result U64) = .ok mask := by
    have := sub v vval
    cases e : (v - 1#u64 : Result U64) <;> simp_all
  obtain ⟨t', ht, htval⟩ : ∃ t', (t >>> h : Result U64) = .ok t' ∧ t'.val = t.val / 2^h.val := by
    cases e : (t >>> h : Result U64) <;> simp_all
  refine ⟨t', UScalar.cast .U32 (t &&& mask), ?_, htval, ?_⟩
  · simp [access, hv, es, ht]
  · have hm : (t &&& mask).val = t.val % 2^h.val := by
      change t.val &&& mask.val = _
      rw [bits, Nat.and_two_pow_sub_one_eq_mod]
    have small : (t &&& mask).val < 2^32 := by
      rw [hm]
      exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right (by decide) width)
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ small, hm]


private theorem next_position (s e n : Usize) (lt : s.val < e.val) (inc : n.val = s.val + 1) :
    rangeNext ⟨s,e,false⟩ = .ok (some s, ⟨n,e,false⟩) := by
  have post := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec ⟨s,e,false⟩
  change WP.spec (rangeNext _) _ at post
  cases hr : rangeNext ⟨s,e,false⟩ with
  | ret item =>
    rcases item with ⟨o, r⟩
    rcases r with ⟨x,y,b⟩
    rw [hr] at post
    simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)] at post
    rcases post with ⟨rfl,hx,rfl,rfl⟩
    rw [show x = n by apply UScalar.val_eq_imp; omega]
  | _ => simp_all

private theorem last_position (s : Usize) : rangeNext ⟨s,s,false⟩ = .ok (some s, ⟨s,s,true⟩) := by
  have post := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec ⟨s,s,false⟩
  change WP.spec (rangeNext _) _ at post
  cases hr : rangeNext ⟨s,s,false⟩ with
  | ret item =>
    rcases item with ⟨o,⟨x,y,b⟩⟩
    rw [hr] at post
    simp at post
    rcases post with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | _ => simp_all

/-- All three Rust tree/leaf pairs agree with Ethereum's position function for
every initial 64-bit index. -/
theorem ethereum_position (index : U64) (layer : Usize) (valid : layer.val < Spec.LAYERS.length) :
    treeParams.position index layer ⦃ out => (out.tree.val, out.leaf.val) = Spec.position index.val layer.val ⦄ := by
  change hypertree.Hypertree.position.default treeParams index layer ⦃ _ => _ ⦄
  unfold hypertree.Hypertree.position.default
  rw [layer_heights, bind_ok]
  unfold hypertree.position_in_layers
  simp only [core.ops.range.RangeInclusive.new, bind_ok]
  have lt : layer.val < 3 := valid
  have choices : layer = 0#usize ∨ layer = 1#usize ∨ layer = 2#usize := by
    have : layer.val = 0 ∨ layer.val = 1 ∨ layer.val = 2 := by omega
    exact this.imp (UScalar.val_eq_imp _ _) (fun h => h.imp (UScalar.val_eq_imp _ _) (UScalar.val_eq_imp _ _))
  rcases choices with rfl | rfl | rfl
  · obtain ⟨t0,l0,e0,ht0,hl0⟩ := advance_position _ _ 0#usize 5#u32 index 0#u32 31#u64
      (last_position 0#usize) (by rfl) (by decide) rfl
    rw [e0, stop_position, bind_ok]
    simp_all [Spec.position, Spec.LAYERS]
  · obtain ⟨t0,l0,e0,ht0,hl0⟩ := advance_position _ _ 0#usize 5#u32 index 0#u32 31#u64
      (next_position 0#usize 1#usize 1#usize (by decide) rfl) (by rfl) (by decide) rfl
    obtain ⟨t1,l1,e1,ht1,hl1⟩ := advance_position _ _ 1#usize 5#u32 t0 l0 31#u64
      (last_position 1#usize) (by rfl) (by decide) rfl
    rw [e0, e1, stop_position, bind_ok]
    simp_all [Spec.position, Spec.LAYERS, Nat.div_div_eq_div_mul]
  · obtain ⟨t0,l0,e0,ht0,hl0⟩ := advance_position _ _ 0#usize 5#u32 index 0#u32 31#u64
      (next_position 0#usize 2#usize 1#usize (by decide) rfl) (by rfl) (by decide) rfl
    obtain ⟨t1,l1,e1,ht1,hl1⟩ := advance_position _ _ 1#usize 5#u32 t0 l0 31#u64
      (next_position 1#usize 2#usize 2#usize (by decide) rfl) (by rfl) (by decide) rfl
    obtain ⟨t2,l2,e2,ht2,hl2⟩ := advance_position _ _ 2#usize 18#u32 t1 l1 262143#u64
      (last_position 2#usize) (by rfl) (by decide) rfl
    rw [e0, e1, e2, stop_position, bind_ok]
    simp_all [Spec.position, Spec.LAYERS, Nat.div_div_eq_div_mul]

end SphincsVerification
