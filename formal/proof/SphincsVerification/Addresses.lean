import SphincsVerification.AddressWrite

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

structure AddressFields where
  layer : Nat := 0
  tree : Nat := 0
  typ : Nat := 0
  keypair : Nat := 0
  word2 : Nat := 0
  word3 : Nat := 0

def AddressFields.bytes (f : AddressFields) := Spec.adrs f.layer f.tree f.typ f.keypair f.word2 f.word3

def Represents (a : Address22 state) (f : AddressFields) := RustModel.bytes a.bytes.val = f.bytes

private abbrev widen := core.convert.IntoFrom core.convert.FromU64U32
private abbrev sameWord := core.convert.IntoFrom (core.convert.FromSame U64)

private theorem set_layer (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U32) (small : v.val < 256) :
    address.Address.set compressed widen a ⟨0#usize,1#usize⟩ v ⦃ out => Represents out {f with layer := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨0#usize,1#usize⟩ v widen (core.convert.num.FromU64U32.from v) rfl
    (by decide) (by decide) 1 rfl (by decide) (by
      rw [core.convert.num.FromU64U32.from_val_eq]
      exact small))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep, core.convert.num.FromU64U32.from_val_eq]
  rfl

private theorem set_tree (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U64) :
    address.Address.set compressed sameWord a ⟨1#usize,9#usize⟩ v ⦃ out => Represents out {f with tree := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨1#usize,9#usize⟩ v sameWord v rfl
    (by decide) (by decide) 8 rfl (by decide) (v.bv.isLt))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep]
  rfl

private theorem set_typ (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U32) (small : v.val < 256) :
    address.Address.set compressed widen a ⟨9#usize,10#usize⟩ v ⦃ out => Represents out {f with typ := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨9#usize,10#usize⟩ v widen (core.convert.num.FromU64U32.from v) rfl
    (by decide) (by decide) 1 rfl (by decide) (by
      rw [core.convert.num.FromU64U32.from_val_eq]
      exact small))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep, core.convert.num.FromU64U32.from_val_eq]
  rfl

private theorem set_keypair (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U32) :
    address.Address.set compressed widen a ⟨10#usize,14#usize⟩ v ⦃ out => Represents out {f with keypair := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨10#usize,14#usize⟩ v widen (core.convert.num.FromU64U32.from v) rfl
    (by decide) (by decide) 4 rfl (by decide) (by
      rw [core.convert.num.FromU64U32.from_val_eq]
      exact v.bv.isLt))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep, core.convert.num.FromU64U32.from_val_eq]
  rfl

private theorem set_word2 (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U32) :
    address.Address.set compressed widen a ⟨14#usize,18#usize⟩ v ⦃ out => Represents out {f with word2 := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨14#usize,18#usize⟩ v widen (core.convert.num.FromU64U32.from v) rfl
    (by decide) (by decide) 4 rfl (by decide) (by
      rw [core.convert.num.FromU64U32.from_val_eq]
      exact v.bv.isLt))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep, core.convert.num.FromU64U32.from_val_eq]
  rfl

private theorem set_word3 (a : Address22 state) (f : AddressFields) (rep : Represents a f) (v : U32) :
    address.Address.set compressed widen a ⟨18#usize,22#usize⟩ v ⦃ out => Represents out {f with word3 := v.val} ⦄ := by
  apply spec_mono (write_address a ⟨18#usize,22#usize⟩ v widen (core.convert.num.FromU64U32.from v) rfl
    (by decide) (by decide) 4 rfl (by decide) (by
      rw [core.convert.num.FromU64U32.from_val_eq]
      exact v.bv.isLt))
  intro out h
  unfold Represents at rep ⊢
  rw [h, rep, core.convert.num.FromU64U32.from_val_eq]
  rfl

theorem blank_address : address.AddressBlankLClause0_Bytes.new compressed ⦃ out => Represents out {} ⦄ := by
  unfold address.AddressBlankLClause0_Bytes.new
  have blank : compressed.BLANK = .ok (Std.Array.repeat 22#usize 0#u8) := by
    change Result.ok _ = _
    simp [global_simps]
  rw [blank, bind_ok]
  simp [Represents, RustModel.bytes, AddressFields.bytes, Spec.adrs, Spec.be]

theorem address_layer (a : Address22 address.Blank) (f : AddressFields) (rep : Represents a f) (v : U32) (small : v.val < 256) :
    address.AddressBlankLClause0_Bytes.layer compressed a v ⦃ out => Represents out {f with layer := v.val} ⦄ := by
  unfold address.AddressBlankLClause0_Bytes.layer
  simp only [bind_ok, global_simps]
  apply spec_bind (set_layer a _ rep v small)
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_tree (a : Address22 address.LayerSet) (f : AddressFields) (rep : Represents a f) (v : U64) :
    address.AddressLayerSetLClause0_Bytes.tree compressed a v ⦃ out => Represents out {f with tree := v.val} ⦄ := by
  unfold address.AddressLayerSetLClause0_Bytes.tree
  simp only [bind_ok, global_simps]
  apply spec_bind (set_tree a _ rep v)
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_wots_key_pair (a : Address22 address.TreeSet) (f : AddressFields) (rep : Represents a f) (v : U32) :
    address.AddressTreeSetLClause0_Bytes.wots_key_pair compressed a v ⦃ out => Represents out {f with keypair := v.val} ⦄ := by
  unfold address.AddressTreeSetLClause0_Bytes.wots_key_pair
  simp only [bind_ok, global_simps]
  apply spec_bind (set_keypair a _ rep v)
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_fors_key_pair (a : Address22 address.TreeSet) (f : AddressFields) (rep : Represents a f) (v : U32) :
    address.AddressTreeSetLClause0_Bytes.fors_key_pair compressed a v ⦃ out => Represents out {f with keypair := v.val} ⦄ := by
  unfold address.AddressTreeSetLClause0_Bytes.fors_key_pair
  simp only [bind_ok, global_simps]
  apply spec_bind (set_keypair a _ rep v)
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_hypertree_node (a : Address22 address.TreeSet) (f : AddressFields) (rep : Represents a f) (height index : U32) (pos : height > 0#u32) :
    address.AddressTreeSetLClause0_Bytes.hypertree_node compressed a height index ⦃ out => Represents out {f with typ := 2, word2 := height.val, word3 := index.val} ⦄ := by
  unfold address.AddressTreeSetLClause0_Bytes.hypertree_node
  simp only [massert, pos, ↓reduceIte, bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 2#u32 (by decide))
  intro a1 h1
  apply spec_bind (set_word2 a1 _ h1 height)
  intro a2 h2
  apply spec_bind (set_word3 a2 _ h2 index)
  intro a3 h3
  simpa [address.Address.into_state, Represents] using h3

theorem address_wots_encoding (a : Address22 address.WotsKeyPair) (f : AddressFields) (rep : Represents a f) :
    address.AddressWotsKeyPairLClause0_Bytes.encoding compressed a ⦃ out => Represents out {f with typ := 7} ⦄ := by
  unfold address.AddressWotsKeyPairLClause0_Bytes.encoding
  simp only [bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 7#u32 (by decide))
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_wots_pk (a : Address22 address.WotsKeyPair) (f : AddressFields) (rep : Represents a f) :
    address.AddressWotsKeyPairLClause0_Bytes.public_key compressed a ⦃ out => Represents out {f with typ := 1} ⦄ := by
  unfold address.AddressWotsKeyPairLClause0_Bytes.public_key
  simp only [bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 1#u32 (by decide))
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_chain_step (a : Address22 address.WotsKeyPair) (f : AddressFields) (rep : Represents a f) (chain j : U32) :
    address.AddressWotsKeyPairLClause0_Bytes.chain_step compressed a chain j ⦃ out => Represents out {f with typ := 0, word2 := chain.val, word3 := j.val} ⦄ := by
  unfold address.AddressWotsKeyPairLClause0_Bytes.chain_step
  simp only [bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 0#u32 (by decide))
  intro a1 h1
  apply spec_bind (set_word2 a1 _ h1 chain)
  intro a2 h2
  apply spec_bind (set_word3 a2 _ h2 j)
  intro a3 h3
  simpa [address.Address.into_state, Represents] using h3

theorem address_fors_roots (a : Address22 address.ForsKeyPair) (f : AddressFields) (rep : Represents a f) :
    address.AddressForsKeyPairLClause0_Bytes.roots compressed a ⦃ out => Represents out {f with typ := 4} ⦄ := by
  unfold address.AddressForsKeyPairLClause0_Bytes.roots
  simp only [bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 4#u32 (by decide))
  intro a1 h1
  simpa [address.Address.into_state, Represents] using h1

theorem address_fors_leaf (a : Address22 address.ForsKeyPair) (f : AddressFields) (rep : Represents a f) (index : U32) :
    address.AddressForsKeyPairLClause0_Bytes.leaf compressed a index ⦃ out => Represents out {f with typ := 3, word3 := index.val} ⦄ := by
  unfold address.AddressForsKeyPairLClause0_Bytes.leaf
  simp only [bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 3#u32 (by decide))
  intro a1 h1
  apply spec_bind (set_word3 a1 _ h1 index)
  intro a2 h2
  simpa [address.Address.into_state, Represents] using h2

theorem address_fors_node (a : Address22 address.ForsKeyPair) (f : AddressFields) (rep : Represents a f) (height index : U32) (pos : height > 0#u32) :
    address.AddressForsKeyPairLClause0_Bytes.node compressed a height index ⦃ out => Represents out {f with typ := 3, word2 := height.val, word3 := index.val} ⦄ := by
  unfold address.AddressForsKeyPairLClause0_Bytes.node
  simp only [massert, pos, ↓reduceIte, bind_ok, global_simps]
  apply spec_bind (set_typ a _ rep 3#u32 (by decide))
  intro a1 h1
  apply spec_bind (set_word2 a1 _ h1 height)
  intro a2 h2
  apply spec_bind (set_word3 a2 _ h2 index)
  intro a3 h3
  simpa [address.Address.into_state, Represents] using h3

end SphincsVerification
