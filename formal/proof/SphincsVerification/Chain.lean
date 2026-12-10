import SphincsVerification.Addresses
import SphincsVerification.Interpret
import SphincsVerification.WotsSum

open Aeneas Aeneas.Std WP SphincsRust leanSphincs

namespace SphincsVerification

def keypairFields (layer tree leaf : Nat) : AddressFields := {layer,tree,keypair := leaf}

private theorem chain_step_spec (seed : Spec.Bytes) (layer tree leaf i : Nat)
    (value : Spec.Bytes) (start stop : Nat) (live : start < stop) :
    runSpec (Spec.chain seed layer tree leaf i value start stop) =
      runSpec (Spec.chain seed layer tree leaf i
        ((RustModel.hash256 (seed ++ Spec.adrs layer tree Spec.CHAIN leaf i start ++ value)).take Spec.N) (start+1) stop) := by
  have len : stop-start = (stop-(start+1))+1 := by omega
  unfold Spec.chain
  rw [len, List.range'_succ, List.foldlM_cons, run_bind, run_th]

/-- The Rust WOTS+C walk from a revealed chain element to its endpoint computes
the digest obtained from Ethereum's chain fold at the same steps. -/
theorem wots_chain (seed node next : Node18) (key : Address22 address.WotsKeyPair)
    (layer tree leaf : Nat) (rep : Represents key (keypairFields layer tree leaf)) (chain : U32)
    (r : core.ops.range.Range U32) (writeBack : Node18 → Node18 → Node18 × Node18) :
    wots.absorb_chain_ends_loop0_loop0 ethereumWots RustModel.hasher r writeBack seed key [] node next chain
      ⦃ st out _ _ => st = [] ∧ RustModel.bytes out.val =
        runSpec (Spec.chain (RustModel.bytes seed.val) layer tree leaf chain.val (RustModel.bytes node.val) r.start.val r.end.val) ⦄ := by
  rw [wots.absorb_chain_ends_loop0_loop0]
  by_cases live : r.start.val < r.end.val
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_some_spec r live)
    rintro ⟨_,rest⟩ ⟨rfl,hs,he⟩
    apply spec_bind (address_chain_step key _ rep chain r.start)
    intro a ha
    apply spec_bind (hash_single address.WotsChainStep.Insts.Sphincs_verifierAddressSingleNodeTweak seed node next a)
    rintro ⟨_,out⟩ ⟨rfl,hash⟩
    apply spec_mono (wots_chain seed out node key layer tree leaf rep chain rest (fun x y => writeBack y x))
    rintro ⟨st,last,temp,back⟩ ⟨reset,post⟩
    refine ⟨reset, ?_⟩
    rw [chain_step_spec _ _ _ _ _ _ _ _ live]
    change RustModel.bytes a.bytes.val = Spec.adrs layer tree Spec.CHAIN leaf chain.val r.start.val at ha
    simpa [hs,he,hash,ha] using post
  · apply spec_bind (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    rintro ⟨_,rest⟩ ⟨rfl,rfl⟩
    simp [Spec.chain, Nat.sub_eq_zero_of_le (by omega : rest.end.val ≤ rest.start.val),runSpec]
termination_by r.end.val - r.start.val
decreasing_by rw [hs,he]; omega

end SphincsVerification
