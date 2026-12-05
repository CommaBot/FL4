/-
P3 (aarch64, A64-P3 Stage 3, D8 step 3): **the F0 frame of the TCB invocations' shared prefix and of the single-word
TCB labels**: the caller `Restart` (`tcb.restart_caller`) as a `PartFrA` step, a one-TCB spec replacement as a
`SchedFrameA` step, a one-word TCB write as `SchedStepNWA`, and the SetMCPriority label assembled from them.
No premise.
-/
import Fl4ProofsA64.P3.TcbInvokeNtfnPostA
import Fl4ProofsA64.P3.TcbInvokeMcpA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3TcbNtfnFrA
import Fl4ProofsA64.P3.ScSetStateA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched
noncomputable section

/-- One TCB replaced keeping its slot map is a scheduler frame. -/
theorem tcbUpd_frameA {σ : State Unit} {t : ObjRef} {y y' : Tcb} (hy : σ.kheap t = some (.tcb y))
    (hy' : TcbSlotKeepA y y') : SchedFrameA σ (updKSc σ t (.tcb y')) := by
  have key : ∀ p, (updKSc σ t (.tcb y')).kheap p = if p = t then some (.tcb y') else σ.kheap p := by
    intro p; simp only [updKSc_kheap, Function.update_apply]
  refine ⟨⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun p z k hp => ?_, rfl⟩
  · rw [key p]
    by_cases e1 : p = t
    · subst e1; exact Or.inr (Or.inl ⟨y, y', hy, by simp, hy'⟩)
    · exact Or.inl (by rw [if_neg e1])
  · rw [key p] at hp
    by_cases e1 : p = t
    · rw [if_pos e1] at hp; cases hp
    · rw [if_neg e1] at hp; exact ⟨z, hp⟩

section conc
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

/-- **A one-word TCB write step**: the word `K` of a placed TCB is written, the spec replaces that TCB keeping its slot
map. `PartFrA` from the previous step's `PartFrA`. -/
theorem tcbWord_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s sR : S} {σ σR : State Unit}
    (F : PartFrA (st := st) N E Rp Z m s sR σ σR)
    (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) (K : U64) (hK : K.val < 4096) (h1 : 224 ≤ K.val)
    (h3 : K.val ≠ 3664) (h4 : K.val ≠ 3672) (hal : Aligned (wa t K)) (v : U64)
    {y y' : Tcb} (hy : σR.kheap (specPtr t) = some (.tcb y)) (hy' : TcbSlotKeepA y y') :
    PartFrA (st := st) N E Rp Z m s (L.wr sR (wa t K) v) σ (updKSc σR (specPtr t) (.tcb y')) :=
  F.trans ⟨(writesIn_wr hal).mono fun b hb => hb ▸ tcbWord_stepNA hP ht K hK h1 h3 h4,
    tcbUpd_frameA hy hy'⟩

/-- **The caller `Restart` prefix as `PartFrA`** (`tcb.restart_caller` = current thread's `set_thread_state Restart`). -/
theorem tcbRestartCaller_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {ct : U64} (hct : ct ∈ Z.T)
    (hP : TcbPlaced Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc))
    (hr : runnable xc.tcbState = true) (hcur : sched.cur_thread st s = ok ct) :
    tcb.restart_caller st s ⦃ sR => ∃ σR, setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σR)}, False) ∧
      SchedSRA st Z m κ sR σR ∧ StEqA Z.T (L.mem sR) σR ∧
      σR.kheap = (updKSc σ (specPtr ct) (.tcb { xc with tcbState := .restart })).kheap ∧
      PartFrA (st := st) N E Rp Z m s sR σ σR ⦄ := by
  unfold tcb.restart_caller
  rw [hcur, bind_ok]
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_mono (sc_set_runnable_stateA H hst hct hkc hr (ts := .restart) rfl hv) ?_
  rintro sR ⟨σR, hR, H', hst', hk', w⟩
  refine ⟨σR, hR, H', hst', hk', ?_⟩
  refine mcs_partA (X := fun b => b = stA ct) ?_ ?_ (frame_of_runA
    (inferInstance : SPresInst (setThreadState (Z := Unit) (specPtr ct) .restart)).pres hR)
  · rintro b rfl; exact stA_stepNA hP hct
  · exact w.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h)) Or.inr

/-- **SetMCPriority (label 7)** after the caller `Restart`: the written word is `mcpA t` and the spec replaces the
target's MCP. The concrete post state is `tcbSetMCPriority_postA`'s `L.wr s1 (mcpA t) p`. -/
theorem tcbSetMCPriority_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s sR : S} {σ σR : State Unit}
    (F : PartFrA (st := st) N E Rp Z m s sR σ σR) (hP : TcbPlaced Z.T) {t : U64} (ht : t ∈ Z.T) (p : U64)
    (mp : Priority) {y : Tcb} (hy : σR.kheap (specPtr t) = some (.tcb y)) :
    PartFrA (st := st) N E Rp Z m s (L.wr sR (mcpA t) p) σ (updKSc σR (specPtr t) (.tcb { y with tcbMcpriority := mp })) :=
  tcbWord_partA F hP ht 3440#u64 (by decide) (by decide) (by decide) (by decide)
    (field_aligned (hP t ht) (K := 3440#u64) (by decide) (by decide)) p hy ⟨rfl, rfl, rfl⟩

end conc
end
end Fl4ProofsA64.P3
