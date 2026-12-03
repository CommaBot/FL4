/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **the activation footprint**. A sibling of
`activate_thread_refinesA` (`P3/ScActivateA`, statement unchanged) that also exports what `JStage3A.of_schedWr` needs:

* `WritesIn s s' (SchedStepWA Z m σ s)`: `activate_yield` writes only the SC words of `MWrA`, the three consumed
  registers `+256/264/272` and the YIELD word `+3472` of the yielder; `activate_state` writes the NEXT_IP register word
  `+512`, the state word `+3328` and scheduler words. Every one is a TCB word from offset 224 (no IPC-buffer word).
* `SchedFrameA σ τ` (`P3/SpecFrameSchedA`): the spec step keeps the cap slots / VCPU links of TCBs, SC sizes, the
  IRQ / ASID / CDT / original-cap state and the user memory.

No premise; new module. Edit to `P3/ScActivateA`: `activationYieldA` and `activate_yield_refinesA` lose `private`.
-/
import Fl4ProofsA64.P3.ScActivateA
import Fl4ProofsA64.P3.SpecFrameSchedA
import Fl4ProofsA64.P3.Stage3SchedWrA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

instance (t : ObjRef) : SPresInst (activationYieldA t) := ⟨by unfold activationYieldA; spres⟩

/-- A TCB word from offset 224 (not the two VCPU links) is a per-step TCB word. -/
theorem tcbStepW_ofA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (h1 : 224 ≤ K.val) (h2 : K.val < 4096)
    (h3 : K.val ≠ 3664) (h4 : K.val ≠ 3672) : TcbStepWA Z.T (wa t K) := by
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val (H.core.tcbs t ht) hK
  have h3' : (3664#u64 : U64).val = 3664 := by decide
  have h4' : (3672#u64 : U64).val = 3672 := by decide
  refine ⟨t, ht, by rw [hv K h2]; omega, by rw [hv K h2]; omega, fun c => ?_, fun c => ?_⟩
  · have := congrArg UScalar.val c
    rw [hv K h2, hv _ (by rw [h3']; omega), h3'] at this
    omega
  · unfold runVcpuA at c
    have := congrArg UScalar.val c
    rw [hv K h2, hv _ (by rw [h4']; omega), h4'] at this
    omega

theorem schedStepW_mwr {Z : XSetsA} {m : McState} {σ : State Unit} {s : S} {b : U64}
    (h : MWrA (st := st) Z m σ s b) : SchedStepWA (st := st) Z m σ s b := Or.inl h

theorem schedStepW_swr {Z : XSetsA} {m : McState} {σ : State Unit} {s : S} {b : U64}
    (h : SWrA (st := st) Z s b) : SchedStepWA (st := st) Z m σ s b := Or.inl (Or.inr h)

/-- `activate_yield` footprint: the yielder's consumed registers and YIELD word, plus the `MWrA` words. -/
theorem activate_yield_footA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {t : U64}
    (ht : t ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (htu : Fl4TicksToUsAgreeA ar a) :
    (do
      let i ← obj.Tcb.yield_to st t s
      if i != 0#u64 then schedcontext.complete_yield_to st ar s a t else ok (s, a)) ⦃ r =>
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA t b ∨ b = yieldA t) ⦄ := by
  obtain ⟨x0, h0, hv⟩ := H.links.tcb t ht
  rw [hk] at h0; cases h0
  let sc := L.mem s (yieldA t)
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s t), bind_ok]
  change (if sc != 0#u64 then _ else _) ⦃ _ ⦄
  by_cases hsc : sc = 0#u64
  · rw [if_neg (by simp [hsc]), WP.spec_ok]
    exact WritesIn.refl _ _
  · rw [if_pos (bne_iff_ne.2 hsc)]
    obtain ⟨hc, y, n, hy, hFrom⟩ := H.links.toSc t ht hsc
    have eq : L.mem s (scYieldFromA sc) = t := by
      obtain ⟨y0, n0, e, R⟩ := H.sched.scr.sc sc hc
      rw [hy] at e; cases e
      have e := hFrom
      have haddr : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
      rw [R.yieldFrom, ← haddr] at e
      have en : L.mem s (scYieldFromA sc) ≠ 0#u64 := by
        intro h; rw [h, optRefS_zero] at e; cases e
      rw [optRefS_ne en] at e
      exact specPtr_inj (Option.some.inj e)
    have t0 : t ≠ 0#u64 := fun h => (H.sched.core.tcbs t ht).ne0 (by rw [h]; rfl)
    refine WP.spec_mono (yield_complete_liveWithA H.sched H.states H.mcp H.links a hc hC0 t0 eq
      fl4MaxConsumedTicks fl4TicksToUs rfl htu) ?_
    rintro r ⟨-, τ, -, -, -, -, -, -, -, -, -, -, w, -⟩
    exact w

/-- `activate_state` footprint: the NEXT_IP register word, the state word and the scheduler words. -/
theorem activate_state_footA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (legal : ActivateStateOKA x.tcbState)
    (pc : (L.mem s (regWA t layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP) :
    (do
      let ts ← obj.Tcb.state st t s
      if ts = sched.TS_RESTART then
        let saved ← obj.Tcb.reg st t s layout.reg.FAULT_IP
        let s' ← obj.Tcb.set_reg st t s layout.reg.NEXT_IP saved
        let s'' ← sched.set_thread_state st s' t sched.TS_RUNNING
        ok (s'', a)
      else ok (s, a)) ⦃ r =>
      WritesIn st s r.1 (fun b => b = wa t 512#u64 ∨ SWrA (st := st) Z s b ∨ b = stA t) ⦄ := by
  have code := H.states t ht x hk
  have stRead : L.mem s (stA t) = sched.TS_RESTART ↔ x.tcbState = .restart := by
    have e : (u v : U64) → (u = v ↔ u.val = v.val) :=
      fun _ _ => ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, code]
    unfold sched.TS_RESTART
    rcases legal with h | h | h | h <;> rw [h] <;> decide
  refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
  intro ts hts
  rw [hts]
  by_cases hR : x.tcbState = .restart
  · rw [if_pos (stRead.2 hR)]
    rw [tcb_reg_eqA, bind_ok]
    have small : (512#u64 : U64).val < 4096 := by decide
    have aligned : (512#u64 : U64).val % 8 = 0 := by decide
    have al : Aligned (wa t 512#u64) := field_aligned (H.sched.core.tcbs t ht) small aligned
    refine WP.spec_bind (spec_andA
      (activateWritePcA H ht hk _ .nextIP (Or.inl rfl)
        (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]))
      (setRegFrameA s (H.sched.core.tcbs t ht) (K := 512#u64)
        (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) al)) ?_
    rintro s' ⟨H', w1⟩
    have codeR : sched.TS_RUNNING.val = tsCodeA .running := by unfold sched.TS_RUNNING tsCodeA; rfl
    refine WP.spec_bind (yieldRunnableA H' ht (updKSc_same _ _ _)
      (by change runnable x.tcbState = _; rw [hR]; rfl)
      (by rfl : runnable ThreadState.running = true) codeR) ?_
    rintro s'' ⟨τ, -, -, -, -, -, -, w2⟩
    rw [WP.spec_ok]
    exact (w1.trans w2).mono fun b hb => by
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (swr_ksb rfl w1.1 h))
      · exact Or.inr (Or.inr h)
  · rw [if_neg (fun h => hR (stRead.1 h)), WP.spec_ok]
    exact WritesIn.refl _ _


set_option maxRecDepth 4096 in
/-- **`activate_thread_refinesA` with its footprint and spec frame** (module docstring). -/
theorem activate_thread_stepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP) :
    sched.activate_thread st ar s a ⦃ r => r.2 = a ∧ ∃ τ,
      fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ τ.curThread = σ.curThread ∧
      (∃ y, τ.kheap τ.curThread = some (.tcb y) ∧ y.tcbState = activatedStateA x.tcbState) ∧
      SchedFrameA σ τ ∧ WritesIn st s r.1 (SchedStepWA (st := st) Z m σ s) ⦄ := by
  let t := L.curW s
  have ht := H.sched.curT
  have htσ := H.sched.sch.curThread
  rw [htσ] at hk
  unfold sched.activate_thread
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro ct hct
  rw [show ct = t from hct, ← cfgResultAssocA]
  refine WP.spec_bind (spec_andA (activate_yield_refinesA H a ht hC0 hk htu)
    (activate_yield_footA H a ht hC0 hk htu)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ea, σ1, x1, he, H1, hC1, h1, hS, hP, hWord⟩, W1⟩
  simp only [uncurry_apply_pair] at W1 ⊢
  change a1 = a at ea
  subst a1
  have legal1 : ActivateStateOKA x1.tcbState := hS.symm ▸ legal
  have pc1 : (L.mem s1 (regWA t layout.reg.FAULT_IP)).bv = x1.tcbArch.tcbContext.userRegs .faultIP := by
    rw [hWord, hP]; exact pc
  refine WP.spec_mono (spec_andA (activate_state_refinesA H1 a ht h1 legal1 pc1)
    (activate_state_footA H1 a ht h1 legal1 pc1)) ?_
  rintro r ⟨⟨arch, τ, hτ, H2, hC2, y, hy, hState⟩, W2⟩
  have hCur := hC2.trans hC1
  have hTcb := H.sched.toSchedSRN
  have F1 : SchedFrameA σ σ1 := by
    have hm : ((), σ1) ∈ (activationYieldA (specPtr t) σ).1 := by rw [he]; exact Set.mem_singleton _
    exact (inferInstance : SPresInst (activationYieldA (specPtr t))).pres σ _ hm
  have F2 : SchedFrameA σ1 τ := by
    have hm : ((), τ) ∈ (fl4ActivateState (Z := Unit) (specPtr t) σ1).1 := by rw [hτ]; exact Set.mem_singleton _
    exact (inferInstance : SPresInst (fl4ActivateState (specPtr t))).pres σ1 _ hm
  refine ⟨arch, τ, ?_, H2, hCur, ⟨y, ?_, ?_⟩, PreO.trans F1 F2, ?_⟩
  · unfold fl4ActivateThread
    rw [nd_gets_bindSc, htσ]
    rw [← nd_bind_assocSc]
    change (activationYieldA (specPtr t) >>= fun _ => fl4ActivateState (specPtr t)) σ = _
    rw [nd_bind_oneSc he]
    exact hτ
  · rw [hCur, htσ]; exact hy
  · rw [hState, hS]
  · have hk1 : L.ksb s1 = L.ksb s := W1.1
    refine (W1.trans W2).mono fun b hb => ?_
    have K (K : U64) (h1 : 224 ≤ K.val) (h2 : K.val < 4096) (h3 : K.val ≠ 3664) (h4 : K.val ≠ 3672) :
        TcbStepWA Z.T (wa t K) := tcbStepW_ofA hTcb ht h1 h2 h3 h4
    rcases hb with ((h | h | h) | h | h | h)
    · exact Or.inl h
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (K 256#u64 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (K 264#u64 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (K 272#u64 (by decide) (by decide) (by decide) (by decide))
    · rw [h]; exact Or.inr (K 3472#u64 (by decide) (by decide) (by decide) (by decide))
    · rw [h]; exact Or.inr (K 512#u64 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inl (Or.inr (swr_ksb rfl hk1 h))
    · rw [h, stA_eq]; exact Or.inr (K 3328#u64 (by decide) (by decide) (by decide) (by decide))

end

end


end Fl4ProofsA64.P3.Sched
