import Fl4ProofsA64.P3.ScYieldRunA
import Fl4ProofsA64.P3.ScCfgChargeA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4SpecA64.Ext.Entry

/-! Activate the selected thread after schedule. [J] The current TCB is
in one of the four activation states and its saved FaultIP is related.
[P] The FL4 ticks-to-microseconds conversion supplies the yield reply. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem faultIpAddrA (t : U64) :
    regWA t layout.reg.FAULT_IP = core.num.U64.wrapping_add t 528#u64 := by
  unfold regWA layout.tcb.REGS layout.reg.FAULT_IP
  rw [show core.num.U64.wrapping_mul 34#u64 8#u64 = 272#u64 from by decide]
  apply eq_of_bv
  repeat rw [core.num.U64.wrapping_add_bv_eq]
  change t.bv + (256 : BitVec 64) + 272 = t.bv + 528
  rw [BitVec.add_assoc]
  rfl

private theorem faultIpKeepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {t u : U64}
    (ht : t ∈ Z.T) (hu : u ∈ Z.T)
    (w : WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA u b ∨ b = yieldA u)) :
    L.mem s' (regWA t layout.reg.FAULT_IP) = L.mem s (regWA t layout.reg.FAULT_IP) := by
  rw [faultIpAddrA]
  refine w.mem_eq (field_aligned (H.core.tcbs t ht) (by decide) (by decide)) ?_
  have off := tcbLowOffA (K := 528#u64) H ht (by decide)
  have ne {v K : U64} (hv : v ∈ Z.T) (hK : K.val < 4096) (hn : (528#u64 : U64).val ≠ K.val) :
      core.num.U64.wrapping_add t 528#u64 ≠ core.num.U64.wrapping_add v K :=
    field_ne (H.core.tcbs t ht) (H.core.tcbs v hv) (by decide) hK (fun _ => hn)
  rintro (h | h | h)
  · exact (not_mwrA (fun e => off.2 (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      (fun v hv => by
        rw [scA_eq, nextA_eq', prevA_eq', inqA_eq]
        exact ⟨ne hv (by decide) (by decide), ne hv (by decide) (by decide),
          ne hv (by decide) (by decide), ne hv (by decide) (by decide)⟩) off.1) h
  · rcases h with h | h | h <;> exact ne hu (by decide) (by decide) h
  · change core.num.U64.wrapping_add t 528#u64 = core.num.U64.wrapping_add u 3472#u64 at h
    exact ne hu (by decide) (by decide) h

theorem activateWritePcA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (v : U64) {offset index : U64} (reg : Register)
    (pcOffset : offset = 512#u64 ∨ offset = 528#u64)
    (wordOffset : offset.val = 256 + 8 * index.val) (indexBound : index.val < 384) :
    obj.Tcb.set_reg st t s index v ⦃ s' =>
      let τ := updKSc σ (specPtr t) (.tcb (yieldRegA x reg v.bv))
      YieldQueueRelA (st := st) Z m κ s' τ ⦄ := by
  have small : offset.val < 4096 := by rcases pcOffset with rfl | rfl <;> decide
  have aligned : offset.val % 8 = 0 := by rcases pcOffset with rfl | rfl <;> decide
  have al : Aligned (core.num.U64.wrapping_add t offset) := field_aligned (H.sched.core.tcbs t ht) small aligned
  refine WP.spec_mono (setRegFrameA s (H.sched.core.tcbs t ht) wordOffset indexBound al) ?_
  intro s' w
  let z := yieldRegA x reg v.bv
  let τ := updKSc σ (specPtr t) (.tcb z)
  have tcb (u : ObjRef) (y : Tcb) (hy : τ.kheap u = some (.tcb y)) :
      ∃ y', σ.kheap u = some (.tcb y') ∧ y.tcbState = y'.tcbState := by
    by_cases e : u = specPtr t
    · rw [e, updKSc_same] at hy; cases hy; exact ⟨x, e.symm ▸ hk, rfl⟩
    · exact ⟨y, by rwa [updKSc_kheap, Function.update_of_ne e] at hy, rfl⟩
  have step := yieldTcbStepA (z := z) hk rfl rfl rfl rfl rfl
  have keep {u K : U64} (hu : u ∈ Z.T) (hK : K = 3328#u64 ∨ K = 3440#u64 ∨ K = 3472#u64) :
      L.mem s' (core.num.U64.wrapping_add u K) = L.mem s (core.num.U64.wrapping_add u K) := by
    have he : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> decide
    have al' : Aligned (core.num.U64.wrapping_add u K) := field_aligned (H.sched.core.tcbs u hu) he
      (by rcases hK with rfl | rfl | rfl <;> decide)
    refine w.mem_eq al' (field_ne (H.sched.core.tcbs u hu) (H.sched.core.tcbs t ht) he small ?_)
    intro _
    rcases hK with rfl | rfl | rfl <;> rcases pcOffset with rfl | rfl <;> decide
  have keepF {u : U64} (hu : u ∈ Z.T) : L.mem s' (flagsA u) = L.mem s (flagsA u) :=
    w.mem_eq (field_aligned (H.sched.core.tcbs u hu) (K := 3456#u64) (by decide) (by decide))
      (field_ne (H.sched.core.tcbs u hu) (H.sched.core.tcbs t ht) (K1 := 3456#u64) (by decide) small
        (fun _ => by rcases pcOffset with rfl | rfl <;> decide))
  have low : offset.val ≤ 3328 := by rcases pcOffset with rfl | rfl <;> decide
  have sch : SchedSRA st Z m κ s' τ :=
    H.sched.stable w (fun _ e => e.symm ▸ (tcbLowOffA H.sched.toSchedSRN ht (K := offset) low).2)
      step.1 step.2
  have hs : StEqA Z.T (L.mem s') τ := by
    intro u hu y hy
    obtain ⟨y', hp, hstate⟩ := tcb _ _ hy
    rw [stA_eq, keep hu (Or.inl rfl), ← stA_eq, hstate]
    exact H.states _ hu _ hp
  have view (u : U64) (hu : u ∈ Z.T) (y : Tcb) (hy : σ.kheap (specPtr u) = some (.tcb y)) :
      ∃ y', τ.kheap (specPtr u) = some (.tcb y') ∧ y'.tcbMcpriority = y.tcbMcpriority ∧ y'.tcbYieldTo = y.tcbYieldTo ∧
        y'.tcbFlags = y.tcbFlags := by
    by_cases e : u = t
    · subst u
      rw [hk] at hy; cases hy
      exact ⟨z, updKSc_same _ _ _, rfl, rfl, rfl⟩
    · exact ⟨y, by rwa [updKSc_kheap, Function.update_of_ne (fun h => e (specPtr_inj h))], rfl, rfl, rfl⟩
  obtain ⟨ms, ys⟩ := yieldFrameA H.mcp H.links (fun _ hu => ⟨keep hu (Or.inr (Or.inl rfl)), keepF hu⟩)
    (fun _ hu => keep hu (Or.inr (Or.inr rfl))) view (fun c hc => by
      obtain ⟨y, n, hy, _⟩ := H.sched.scr.sc c hc
      have ne : scNameA m c ≠ specPtr t := fun e => by rw [e, hk] at hy; cases hy
      exact ⟨y, n, y, hy, by rwa [updKSc_kheap, Function.update_of_ne ne], rfl⟩)
  exact ⟨sch, hs, ms, ys⟩

/-- [J] Activation runs only on a selected runnable or idle thread. -/
def ActivateStateOKA (ts : ThreadState) : Prop :=
  ts = .running ∨ ts = .restart ∨ ts = .idleThreadState ∨ ts = .ext .runningVM

def activatedStateA : ThreadState → ThreadState
  | .restart => .running
  | state => state

set_option maxRecDepth 4096 in
theorem activate_state_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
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
      else ok (s, a)) ⦃ r => r.2 = a ∧ ∃ τ,
        fl4ActivateState (Z := Unit) (specPtr t) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) Z m κ r.1 τ ∧ τ.curThread = σ.curThread ∧
        ∃ y, τ.kheap (specPtr t) = some (.tcb y) ∧
          y.tcbState = activatedStateA x.tcbState ⦄ := by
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
    refine WP.spec_bind (activateWritePcA H ht hk _ .nextIP (Or.inl rfl)
      (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])) ?_
    intro s' H'
    have codeR : sched.TS_RUNNING.val = tsCodeA .running := by unfold sched.TS_RUNNING tsCodeA; rfl
    refine WP.spec_bind (yieldRunnableA H' ht (updKSc_same _ _ _) (by change runnable x.tcbState = _; rw [hR]; rfl)
      (by rfl : runnable ThreadState.running = true) codeR) ?_
    rintro s'' ⟨τ, he, H'', hheap, hcur, _, _, _⟩
    rw [WP.spec_ok]
    let y := { yieldRegA x .nextIP (L.mem s (regWA t layout.reg.FAULT_IP)).bv with tcbState := .running }
    refine ⟨rfl, τ, ?_, H'', hcur, y, ?_, ?_⟩
    · unfold fl4ActivateState getThreadState
      rw [nd_bind_oneSc (threadGet_eqSc _ hk), hR]
      dsimp only
      unfold getRestartPC setNextPC
      rw [nd_bind_oneSc (asUser_getRegister_eqA hk .faultIP), ← pc, nd_bind_oneSc (yieldAsUserRegA hk .nextIP _)]
      exact he
    · rw [hheap, updKSc_same]
    · rw [hR]; rfl
  · rw [if_neg (fun h => hR (stRead.1 h)), WP.spec_ok]
    refine ⟨rfl, σ, ?_, H, rfl, x, hk, ?_⟩
    · unfold fl4ActivateState getThreadState
      rw [nd_bind_oneSc (threadGet_eqSc _ hk)]
      rcases legal with e | e | e | e
      · rw [e]; rfl
      · exact (hR e).elim
      · rw [e]; rfl
      · rw [e]; rfl
    · rcases legal with e | e | e | e
      · rw [e]; rfl
      · exact (hR e).elim
      · rw [e]; rfl
      · rw [e]; rfl

def activationYieldA (t : ObjRef) : SMonad Unit Unit := do
  let yt ← getTcbObjRef Tcb.tcbYieldTo t
  NonDet.when (yt ≠ none) (fl4CompleteYieldTo t)

set_option maxRecDepth 4096 in
theorem activate_yield_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {t : U64}
    (ht : t ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (htu : Fl4TicksToUsAgreeA ar a) :
    (do
      let i ← obj.Tcb.yield_to st t s
      if i != 0#u64 then schedcontext.complete_yield_to st ar s a t else ok (s, a)) ⦃ r => r.2 = a ∧
      ∃ τ x', activationYieldA (specPtr t) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) Z m κ r.1 τ ∧
        τ.curThread = σ.curThread ∧
        τ.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = x.tcbState ∧
        x'.tcbArch.tcbContext.userRegs .faultIP = x.tcbArch.tcbContext.userRegs .faultIP ∧
        L.mem r.1 (regWA t layout.reg.FAULT_IP) = L.mem s (regWA t layout.reg.FAULT_IP) ⦄ := by
  obtain ⟨x0, h0, hv⟩ := H.links.tcb t ht
  rw [hk] at h0; cases h0
  let sc := L.mem s (yieldA t)
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s t), bind_ok]
  change (if sc != 0#u64 then _ else _) ⦃ _ ⦄
  by_cases hsc : sc = 0#u64
  · rw [if_neg (by simp [hsc]), WP.spec_ok]
    refine ⟨rfl, σ, x, ?_, H, rfl, hk, rfl, rfl, rfl⟩
    unfold activationYieldA getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), hv]
    change (NonDet.when (optScA m sc ≠ none) _) σ = _
    simp [hsc, optScA, NonDet.when]
    rfl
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
    rintro r ⟨arch, τ, _, H', E', M', Y', _, hCur, _, tcb, _, w, he, -⟩
    obtain ⟨x', hk', _, hs, hp, _⟩ := tcb t ht x hk
    refine ⟨arch, τ, x', ?_, ⟨H', E', M', Y'⟩, hCur, hk', hs, hp, faultIpKeepA H.sched.toSchedSRN ht ht w⟩
    unfold activationYieldA getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), hv]
    change (NonDet.when (optScA m sc ≠ none) _) σ = _
    unfold NonDet.when
    rw [if_pos (by simp [optScA, hsc])]
    exact he

set_option maxRecDepth 4096 in
/-- Completion precedes Restart, Running, idle, or RunningVM dispatch. -/
theorem activate_thread_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP) :
    sched.activate_thread st ar s a ⦃ r => r.2 = a ∧ ∃ τ,
      fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ τ.curThread = σ.curThread ∧
      ∃ y, τ.kheap τ.curThread = some (.tcb y) ∧
        y.tcbState = activatedStateA x.tcbState ⦄ := by
  let t := L.curW s
  have ht := H.sched.curT
  have htσ := H.sched.sch.curThread
  rw [htσ] at hk
  unfold sched.activate_thread
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro ct hct
  rw [show ct = t from hct, ← cfgResultAssocA]
  refine WP.spec_bind (activate_yield_refinesA H a ht hC0 hk htu) ?_
  rintro ⟨s1, a1⟩ ⟨ea, σ1, x1, he, H1, hC1, h1, hS, hP, hWord⟩
  simp only [uncurry_apply_pair]
  change a1 = a at ea
  subst a1
  refine WP.spec_mono (activate_state_refinesA H1 a ht h1 (hS.symm ▸ legal)
    (by rw [hWord, hP]; exact pc)) ?_
  rintro r ⟨arch, τ, hτ, H2, hC2, y, hy, hState⟩
  have hCur := hC2.trans hC1
  refine ⟨arch, τ, ?_, H2, hCur, y, ?_, ?_⟩
  · unfold fl4ActivateThread
    rw [nd_gets_bindSc, htσ]
    rw [← nd_bind_assocSc]
    change (activationYieldA (specPtr t) >>= fun _ => fl4ActivateState (specPtr t)) σ = _
    rw [nd_bind_oneSc he]
    exact hτ
  · rw [hCur, htσ]; exact hy
  · rw [hS] at hState
    exact hState

/-- The post-activation VCPU check is a concrete and abstract stutter
when the selected TCB is not in RunningVM. -/
theorem vcpu_check_off_vmA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (native : x.tcbState ≠ .ext .runningVM) :
    vcpu.check st ar s a t = ok (s, a) ∧
    fl4VcpuCheck (Z := Unit) (specPtr t) σ = ({((), σ)}, False) := by
  have ts := H.states t ht x hk
  have code : (L.mem s (stA t)) ≠ sched.TS_RUNNING_VM := by
    intro e
    have ev : tsCodeA x.tcbState = 8 := by
      rw [← ts, e]
      unfold sched.TS_RUNNING_VM
      rfl
    apply native
    revert ev
    cases x.tcbState with
    | ext q => cases q; simp [tsCodeA]
    | _ => simp [tsCodeA]
  constructor
  · unfold vcpu.check
    rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok, if_pos (bne_iff_ne.2 code)]
  · unfold fl4VcpuCheck getThreadState
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), NonDet.when, if_neg native]
    rfl

/-- The part of `syscall.finish` after schedule on Running, Restart,
or idle. The VCPU check uses the selected TCB's new state. -/
theorem finish_after_schedule_off_vmA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP)
    (native : x.tcbState ≠ .ext .runningVM) :
    (do
      let (s1, a1) ← sched.activate_thread st ar s a
      let t ← sched.cur_thread st s1
      vcpu.check st ar s1 a1 t) ⦃ r => r.2 = a ∧ ∃ τ,
        fl4FinishAfterSchedule (Z := Unit) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) Z m κ r.1 τ ⦄ := by
  refine WP.spec_bind (activate_thread_refinesA H a hC0 htu hk legal pc) ?_
  rintro ⟨s1, a1⟩ ⟨ha, τ, hActivate, H1, _, y, hy, hState⟩
  change a1 = a at ha
  subst a1
  refine WP.spec_bind (sched.cur_thread.spec s1) ?_
  intro ct hct
  let t := L.curW s1
  change ct = t at hct
  subst ct
  have hy' : τ.kheap (specPtr t) = some (.tcb y) := by
    rw [← H1.sched.sch.curThread]; exact hy
  have native' : y.tcbState ≠ .ext .runningVM := by
    rw [hState]
    rcases legal with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact (native h).elim
  obtain ⟨run, spec⟩ := vcpu_check_off_vmA H1 a H1.sched.curT hy' native'
  rw [run, WP.spec_ok]
  refine ⟨rfl, τ, ?_, H1⟩
  unfold fl4FinishAfterSchedule
  rw [nd_bind_oneSc hActivate, nd_gets_bindSc, H1.sched.sch.curThread]
  exact spec

end

end Fl4ProofsA64.P3.Sched
