/-
P4 (DESIGN.md §9), S2b, AArch64: **`resetUntypedCap` keeps `ResetInv`** (the slot holds `untypedCap dev base sz _`, and
the current domain is unchanged), on every outcome. Same structure as `resetCont_pive` (`AcUtReset2`). No premises.
-/
import Fl4ProofsA64.P4.AcUtKeep

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z]

section
variable {slot : CslotPtr} {dev : Bool} {base : ObjRef} {sz : Nat} {d : Domain}

theorem resetInv_keep : ∀ σ σ' : State Z, σ'.kheap = σ.kheap → σ'.curDomain = σ.curDomain →
    ResetInv slot dev base sz d σ → ResetInv slot dev base sz d σ' :=
  fun _ _ h hd hK => hK.of_keep h hd

theorem detype_kv (S : Set ObjRef) : KV (ResetInv slot dev base sz d) (NonDet.modify (detype S) : SMonad Z Unit) := by
  intro σ hK y hy
  have : y = ((), detype S σ) := hy
  subst this
  refine ⟨fun c hc => hK.1 c ?_, hK.2⟩
  unfold capsOfState at hc ⊢
  by_cases hq : slot.1 ∈ S
  · simp [detype, hq] at hc
  · simp [detype, hq] at hc; exact hc

theorem setUtCap_kv {p : ObjRef} {cref : CnodeIndex} {f : Nat} :
    KV (ResetInv (p, cref) dev base sz d) (setCap (.untypedCap dev base sz f) (p, cref) : SMonad Z Unit) := by
  intro σ hK y hy
  obtain ⟨ko, ko', hk, hup, rfl⟩ := setCap_mem hy
  refine ⟨fun c hc => ?_, hK.2⟩
  rw [capsOfState_updHeap] at hc
  simp only [if_true] at hc
  rcases hup.capOf_cases hc with ⟨-, rfl⟩ | h0
  · exact ⟨f, rfl⟩
  · apply hK.1 c
    have : capsOfState σ (p, cref) = capOf ko cref := by unfold capsOfState; rw [hk]
    rw [this]; exact h0

theorem deleteObjects_kv (b : ObjRef) (n : Nat) : KV (ResetInv slot dev base sz d) (deleteObjects b n : SMonad Z Unit) := by
  unfold deleteObjects
  exact KV.bind (KV.keep (fun σ y hy => doMachineOp_kheap hy) resetInv_keep) fun _ => detype_kv _

theorem archPost_kv (dv : Bool) (n : Nat) : KV (ResetInv slot dev base sz d) (archPostResetUntyped dv n : SMonad Z Unit) := by
  unfold archPostResetUntyped
  exact KV.when _ fun _ => KV.keep (fun σ y hy => doMachineOp_kheap hy) resetInv_keep

theorem resetCont_kve {p : ObjRef} {cref : CnodeIndex} {fi : Nat} :
    KVE (ResetInv (p, cref) dev base sz d) (resetCont (p, cref) (.untypedCap dev base sz fi) : PMonad Z Unit) := by
  unfold resetCont
  simp only [bitsOf, objRefOf, freeIndexOf, isDeviceUntypedCap]
  refine KVE.bind_ret (KVE.bind_ret ?_)
  by_cases hfi : fi = 0
  · rw [if_pos hfi]; exact KVE.returnOk _
  · rw [if_neg hfi]
    refine KVE.bind (KVE.liftE (deleteObjects_kv _ _)) fun _ => KVE.bind_ret ?_
    have hpost : KVE (ResetInv (p, cref) dev base sz d) (NonDetE.liftE (archPostResetUntyped dev sz) : PMonad Z Unit) :=
      KVE.liftE (archPost_kv _ _)
    refine KVE.ite _ (fun _ => KVE.bind (KVE.liftE ?_) fun _ => hpost) (fun hn => KVE.bind ?_ fun _ => hpost)
    · exact KV.bind (KV.unless _ fun _ => KV.keep (fun σ y hy => doMachineOp_kheap hy) resetInv_keep) fun _ => setUtCap_kv
    · exact KVE.mapMEx _ fun i _ =>
        KVE.bind (KVE.liftE (KV.keep (fun σ y hy => doMachineOp_kheap hy) resetInv_keep)) fun _ =>
          KVE.bind (KVE.liftE setUtCap_kv) fun _ => preemptionPoint_kve resetInv_keep

theorem resetUntypedCap_inv {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {y : Except Unit Unit × State Z}
    (hK : ResetInv (p, cref) dev base sz d σ) (hcap : ∃ f, capsOfState σ (p, cref) = some (.untypedCap dev base sz f))
    (h : y ∈ ((resetUntypedCap (p, cref) : PMonad Z Unit) σ).1) : ResetInv (p, cref) dev base sz d y.2 := by
  rw [resetUntypedCap_eq] at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a', s', hm, e1⟩ := liftE_mem h1
    obtain ⟨hc, e2⟩ := getCap_memC hm
    simp only at hc e2 e1
    have e3 := (Prod.mk.inj e1).2
    subst e3
    have e4 : a = a' := (Except.ok.inj (Prod.mk.inj e1).1)
    subst e4
    obtain ⟨f, hf⟩ := hcap
    rw [hf] at hc
    have e5 := (Option.some.inj hc).symm
    subst e5
    rw [e2] at h2
    exact resetCont_kve σ hK y h2
  · obtain ⟨a', s', hm, e1⟩ := liftE_mem h1
    exact absurd (Prod.mk.inj e1).1 (by simp)

end

end

end Fl4ProofsA64.P4
