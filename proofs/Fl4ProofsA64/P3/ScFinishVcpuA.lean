import Fl4ProofsA64.P3.ScActivateA
import Fl4ProofsA64.P3.ScArchSwA

/-!
The post-activation VCPU dispatch. [J] The ordinary notification
observations relate the selected thread's bound notification and its
state and badge. [J] `S4FinishHookA` supplies run completion after the
notification becomes idle. Run transfer fields, buffer windows and
mask-dependent hardware state belong to S4.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- [J] The S4 run-completion refinement at the active notification
branch. Its inputs are already past the concrete and abstract idle writes. -/
def S4FinishHookA (ar : machine.Arch A) (s : S) (a : A) (σ : State Unit)
    (t badge : U64) (Post : S × A → State Unit → Prop) : Prop :=
  vcpu.complete_run st ar s a t fl4_abi.consts.vcpu_run_stop.INTERRUPT badge 0#u64 0#u64 ⦃ r =>
    ∃ τ, fl4CompleteRun (Z := Unit) (specPtr t) .interrupt badge.bv 0 0 σ = ({((), τ)}, False) ∧ Post r τ ⦄

private theorem runVmCodeA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (vm : x.tcbState = .ext .runningVM) :
    L.mem s (stA t) = sched.TS_RUNNING_VM := by
  apply UScalar.eq_of_val_eq
  rw [H.states t ht x hk, vm]
  unfold sched.TS_RUNNING_VM
  rfl

private theorem boundVcpuCheckA (s : S) (a : A) (t : U64)
    (vm : L.mem s (stA t) = sched.TS_RUNNING_VM) (live : L.mem s (runVcpuA t) ≠ 0#u64) :
    vcpu.check st ar s a t = (do
      let n ← obj.Tcb.bound_ntfn st t s
      if n != 0#u64 then
        let state ← obj.Ntfn.state st n s
        if state = obj.NTFN_ACTIVE then
          let badge ← obj.Ntfn.badge st n s
          let s' ← obj.Ntfn.set_state st n s obj.NTFN_IDLE
          vcpu.complete_run st ar s' a t fl4_abi.consts.vcpu_run_stop.INTERRUPT badge 0#u64 0#u64
        else ok (s, a)
      else ok (s, a)) := by
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok, if_neg (fun h => (bne_iff_ne.1 h) vm)]
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift, L.read_eq]
  exact if_neg live

/-- [J] The ordinary bound-notification projection from the post-schedule
TCB and IPC relations. Only the active state needs a badge. -/
def FinishNotificationA (s : S) (σ : State Unit) (t : U64) (x : Tcb) : Prop :=
  x.tcbBoundNotification = optRefA (L.mem s (boundA t)) ∧
    ∀ n, L.mem s (boundA t) = n → n ≠ 0#u64 →
      ∃ ntfn, σ.kheap (specPtr n) = some (.notification ntfn) ∧
        match ntfn.ntfnObj with
        | .activeNtfn badge => L.epState s n = obj.NTFN_ACTIVE ∧ (L.mem s (ntfnBdA n)).bv = badge
        | _ => L.epState s n ≠ obj.NTFN_ACTIVE

private theorem checkLiveSpecA {σ : State Unit} {t : U64} {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (vm : x.tcbState = .ext .runningVM)
    {v : ObjRef} (live : x.tcbExt.tcbRunVcpu = some v) :
    fl4VcpuCheck (Z := Unit) (specPtr t) σ = (do
      let nOpt ← getTcbObjRef Tcb.tcbBoundNotification (specPtr t)
      match nOpt with
      | some n => do
        let ntfn ← getNotification n
        match ntfn.ntfnObj with
        | .activeNtfn badge => do
          setNotification n { ntfn with ntfnObj := .idleNtfn }
          fl4CompleteRun (specPtr t) .interrupt badge 0 0
        | _ => pure ()
      | none => pure ()) σ := by
  unfold fl4VcpuCheck getThreadState getRunVcpu
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), vm, NonDet.when, if_pos rfl,
    nd_bind_oneSc (threadGet_eqSc _ hk), live]
  rfl

private theorem finishGetNotificationA {σ : State Unit} {n : ObjRef} {x : Notification}
    (hk : σ.kheap n = some (.notification x)) : getNotification (Z := Unit) n σ = ({(x, σ)}, False) := by
  exact getSimpleKo_ntfnSc hk

private theorem finishSetNotificationA {σ : State Unit} {n : ObjRef} {x : Notification}
    (hk : σ.kheap n = some (.notification x)) :
    setNotification (Z := Unit) n {x with ntfnObj := .idleNtfn} σ =
      ({((), updKSc σ n (.notification {x with ntfnObj := .idleNtfn}))}, False) := by
  unfold setNotification setSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  have simple : NonDet.assert (σ := State Unit) (isSimpleType (.notification x)) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, isSimpleType, aType]
  rw [nd_bind_oneSc simple, partialInv_ntfnSc]
  have present : NonDet.assert (σ := State Unit) (some x ≠ none) σ = ({((), σ)}, False) := by
    simp [NonDet.assert]
  rw [nd_bind_oneSc present]
  exact setObject_eqSc hk rfl

/-- A live run without a pending bound signal stutters. An active signal
is consumed locally and handed to S4 at the precise completion call. -/
theorem vcpu_check_liveA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    (V : VcpuCoreA (L := L) Z s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (vm : x.tcbState = .ext .runningVM) (live : L.mem s (runVcpuA t) ≠ 0#u64)
    (N : FinishNotificationA (st := st) s σ t x) (Post : S × A → State Unit → Prop)
    (keep : Post (s, a) σ)
    (complete : ∀ n ntfn badge s', n ≠ 0#u64 → L.mem s (boundA t) = n →
      σ.kheap (specPtr n) = some (.notification ntfn) → ntfn.ntfnObj = .activeNtfn badge.bv →
      obj.Ntfn.set_state st n s obj.NTFN_IDLE = ok s' →
      S4FinishHookA (st := st) ar s' a (updKSc σ (specPtr n) (.notification {ntfn with ntfnObj := .idleNtfn}))
        t badge Post) :
    vcpu.check st ar s a t ⦃ r => ∃ τ,
      fl4VcpuCheck (Z := Unit) (specPtr t) σ = ({((), τ)}, False) ∧ Post r τ ⦄ := by
  obtain ⟨x', hx', _, hrun⟩ := V.tcb t ht
  rw [hk] at hx'; cases hx'
  have hspec := checkLiveSpecA hk vm (by simpa [optRefA, live] using hrun)
  have hbound : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr t) σ =
      ({(optRefA (L.mem s (boundA t)), σ)}, False) := by
    unfold getTcbObjRef
    rw [threadGet_eqSc _ hk, N.1]
  rw [boundVcpuCheckA s a t (runVmCodeA H ht hk vm) live,
    eq_of_spec_fd (obj.Tcb.bound_ntfn.val s t), bind_ok]
  let n := L.mem s (boundA t)
  by_cases unbound : n = 0#u64
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 unbound), WP.spec_ok]
    refine ⟨σ, ?_, keep⟩
    rw [hspec, nd_bind_oneSc hbound]
    simp only [optRefA, show L.mem s (boundA t) = 0#u64 from unbound, if_true]
    rfl
  · rw [if_pos (bne_iff_ne.2 unbound)]
    obtain ⟨ntfn, hn, view⟩ := N.2 n rfl unbound
    rw [eq_of_spec_fd (obj.Ntfn.state.spec s n), bind_ok]
    have spec : fl4VcpuCheck (Z := Unit) (specPtr t) σ = (do
        match ntfn.ntfnObj with
        | .activeNtfn badge =>
          setNotification (specPtr n) {ntfn with ntfnObj := .idleNtfn}
          fl4CompleteRun (specPtr t) .interrupt badge 0 0
        | _ => pure ()) σ := by
      rw [hspec, nd_bind_oneSc hbound]
      have nz : L.mem s (boundA t) ≠ 0#u64 := unbound
      simp only [optRefA, if_neg nz]
      change (getNotification (specPtr n) >>= _) σ = _
      rw [nd_bind_oneSc (finishGetNotificationA hn)]
    cases state : ntfn.ntfnObj with
    | activeNtfn b =>
      rw [state] at view
      rw [if_pos view.1, eq_of_spec_fd (obj.Ntfn.badge.val s n), bind_ok]
      let badge := L.mem s (ntfnBdA n)
      have setIdle := eq_of_spec_fd (obj.Ntfn.set_state.val (st := st) s n obj.NTFN_IDLE)
      rw [setIdle, bind_ok]
      refine WP.spec_mono (complete n ntfn badge _ unbound rfl hn (state.trans (congrArg Ntfn.activeNtfn view.2.symm)) setIdle) ?_
      rintro r ⟨τ, hτ, post⟩
      refine ⟨τ, ?_, post⟩
      rw [spec, state]
      change (setNotification (specPtr n) {ntfn with ntfnObj := .idleNtfn} >>=
        fun _ => fl4CompleteRun (specPtr t) .interrupt b 0 0) σ = _
      rw [nd_bind_oneSc (finishSetNotificationA hn), ← view.2]
      exact hτ
    | idleNtfn =>
      rw [state] at view
      rw [if_neg view, WP.spec_ok]
      exact ⟨σ, by rw [spec, state]; rfl, keep⟩
    | waitingNtfn q =>
      rw [state] at view
      rw [if_neg view, WP.spec_ok]
      exact ⟨σ, by rw [spec, state]; rfl, keep⟩

private theorem copyNextPcA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) :
    (asUser (Z := Unit) p do
      let ip ← getRegister nextInstructionRegister
      setRegister faultRegister ip) σ =
      ({((), updKSc σ p (.tcb (yieldRegA x .faultIP (x.tcbArch.tcbContext.userRegs .nextIP))))}, False) := by
  let ip := x.tcbArch.tcbContext.userRegs .nextIP
  rw [← yieldAsUserRegA hk .faultIP ip]
  unfold asUser
  rw [nd_bind_oneSc (getTcb_oneA hk), nd_pure_bindSc]
  rw [nd_bind_oneSc (getTcb_oneA hk), nd_pure_bindSc]
  have e : (getRegister nextInstructionRegister >>= setRegister faultRegister)
      (archTcbContextGet x.tcbArch) = setRegister .faultIP ip (archTcbContextGet x.tcbArch) := by
    unfold getRegister nextInstructionRegister faultRegister
    rw [nd_gets_bindSc]
    rfl
  rw [e]

/-- [J] The ordinary saved user-register relation supplies NEXT_IP.
A RunningVM caller with no linked VCPU resumes at that PC as Running. -/
theorem vcpu_check_missing_runA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    (V : VcpuCoreA (L := L) Z s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (vm : x.tcbState = .ext .runningVM) (missing : L.mem s (runVcpuA t) = 0#u64)
    (pc : (L.mem s (regWA t layout.reg.NEXT_IP)).bv = x.tcbArch.tcbContext.userRegs .nextIP) :
    vcpu.check st ar s a t ⦃ r => r.2 = a ∧ ∃ τ,
      fl4VcpuCheck (Z := Unit) (specPtr t) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ τ.curThread = σ.curThread ∧
      ∃ y, τ.kheap (specPtr t) = some (.tcb y) ∧
        y.tcbState = .running ∧ y.tcbArch.tcbContext.userRegs .faultIP =
          x.tcbArch.tcbContext.userRegs .nextIP ⦄ := by
  obtain ⟨x', hx', _, hrun⟩ := V.tcb t ht
  rw [hk] at hx'; cases hx'
  have hn : x.tcbExt.tcbRunVcpu = none := by simpa [optRefA, missing] using hrun
  have code := runVmCodeA H ht hk vm
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok, if_neg (fun h => (bne_iff_ne.1 h) code),
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift, L.read_eq]
  change (if L.mem s (runVcpuA t) = 0#u64 then _ else _) ⦃ _ ⦄
  rw [if_pos missing, tcb_reg_eqA, bind_ok]
  let ip := L.mem s (regWA t layout.reg.NEXT_IP)
  let z := yieldRegA x .faultIP ip.bv
  refine WP.spec_bind (activateWritePcA H ht hk ip .faultIP (Or.inr rfl)
    (by simp [layout.reg.FAULT_IP]) (by simp [layout.reg.FAULT_IP])) ?_
  intro s' H'
  have codeR : sched.TS_RUNNING.val = tsCodeA .running := by unfold sched.TS_RUNNING tsCodeA; rfl
  refine WP.spec_bind (yieldRunnableA H' ht (updKSc_same _ _ _)
    (by change runnable x.tcbState = true; rw [vm]; rfl) rfl codeR) ?_
  rintro s'' ⟨τ, he, H'', hheap, hcur, _, _, _⟩
  rw [WP.spec_ok]
  refine ⟨rfl, τ, ?_, H'', hcur, {z with tcbState := .running}, ?_, rfl, ?_⟩
  · unfold fl4VcpuCheck getThreadState getRunVcpu
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), vm, NonDet.when, if_pos rfl,
      nd_bind_oneSc (threadGet_eqSc _ hk), hn]
    change ((asUser (specPtr t) (getRegister nextInstructionRegister >>= setRegister faultRegister)) >>=
      fun _ => setThreadState (specPtr t) .running) σ = _
    rw [nd_bind_oneSc (copyNextPcA hk), ← pc]
    exact he
  · rw [hheap, updKSc_same]
  · change (yieldRegA x .faultIP ip.bv).tcbArch.tcbContext.userRegs .faultIP = _
    simp [yieldRegA, archTcbSetRegisters, archTcbGetRegisters, ip, pc]


/-- [J] The views required at the post-activation RunningVM check. The
PC is needed only for recovery, and bound-notification data is needed
only when the run link is present. -/
structure FinishVcpuReadyA (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (s : S) (a : A) (σ : State Unit) (x : Tcb) (ar : machine.Arch A) : Prop where
  links : VcpuCoreA (L := L) Z s σ
  pc : L.mem s (runVcpuA (L.curW s)) = 0#u64 →
    (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)).bv = x.tcbArch.tcbContext.userRegs .nextIP
  notification : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 → FinishNotificationA (st := st) s σ (L.curW s) x
  /-- [J] The S4 hook is used only after the active notification is consumed. -/
  complete : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 →
    ∀ n ntfn badge s', n ≠ 0#u64 → L.mem s (boundA (L.curW s)) = n →
      σ.kheap (specPtr n) = some (.notification ntfn) → ntfn.ntfnObj = .activeNtfn badge.bv →
      obj.Ntfn.set_state st n s obj.NTFN_IDLE = ok s' →
      S4FinishHookA (st := st) ar s' a (updKSc σ (specPtr n) (.notification {ntfn with ntfnObj := .idleNtfn}))
        (L.curW s) badge (fun r τ => YieldQueueRelA (st := st) Z m κ r.1 τ)

/-- [J] The post-activation projections supply the local register,
notification, and run-link reads on RunningVM. Native activation uses
the same top without these guest inputs. -/
theorem finish_after_schedule_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP)
    (guest : ∀ s1 σ1 y,
      sched.activate_thread st ar s a = ok (s1, a) →
      fl4ActivateThread (Z := Unit) σ = ({((), σ1)}, False) →
      σ1.kheap σ1.curThread = some (.tcb y) → y.tcbState = .ext .runningVM →
      FinishVcpuReadyA (st := st) Z m κ s1 a σ1 y ar) :
    (do
      let (s1, a1) ← sched.activate_thread st ar s a
      let t ← sched.cur_thread st s1
      vcpu.check st ar s1 a1 t) ⦃ r => ∃ τ,
        fl4FinishAfterSchedule (Z := Unit) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) Z m κ r.1 τ ⦄ := by
  let act := sched.activate_thread st ar s a
  have hp := activate_thread_refinesA H a hC0 htu hk legal pc
  obtain ⟨r, er, post⟩ := spec_ex_fd hp
  change act = ok r at er
  obtain ⟨s1, a1⟩ := r
  obtain ⟨ha, σ1, hActivate, H1, _, y, hy, _⟩ := post
  change a1 = a at ha
  subst a1
  change (act >>= _) ⦃ _ ⦄
  have exactAct : act ⦃ v => v = (s1, a) ⦄ := by rw [er, WP.spec_ok]
  refine WP.spec_bind exactAct ?_
  intro v hv
  subst v
  simp only [uncurry_apply_pair]
  rw [eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok]
  let t := L.curW s1
  change vcpu.check st ar s1 a t ⦃ _ ⦄
  have cur := H1.sched.sch.curThread
  have hy' : σ1.kheap (specPtr t) = some (.tcb y) := by rw [← cur]; exact hy
  have glue {τ : State Unit} (h : fl4VcpuCheck (Z := Unit) (specPtr t) σ1 = ({((), τ)}, False)) :
      fl4FinishAfterSchedule (Z := Unit) σ = ({((), τ)}, False) := by
    unfold fl4FinishAfterSchedule
    rw [nd_bind_oneSc hActivate, nd_gets_bindSc, cur]
    exact h
  by_cases vm : y.tcbState = .ext .runningVM
  · have V := guest s1 σ1 y er hActivate hy vm
    by_cases missing : L.mem s1 (runVcpuA t) = 0#u64
    · refine WP.spec_mono (vcpu_check_missing_runA H1 V.links a H1.sched.curT hy' vm missing (V.pc missing)) ?_
      rintro r ⟨_, τ, hτ, Hτ, _⟩
      exact ⟨τ, glue hτ, Hτ⟩
    · refine WP.spec_mono (vcpu_check_liveA H1 V.links a H1.sched.curT hy' vm missing
        (V.notification missing) (fun r τ => YieldQueueRelA (st := st) Z m κ r.1 τ) H1 (V.complete missing)) ?_
      rintro r ⟨τ, hτ, Hτ⟩
      exact ⟨τ, glue hτ, Hτ⟩
  · obtain ⟨run, spec⟩ := vcpu_check_off_vmA (ar := ar) (s := s1) H1 a H1.sched.curT hy' vm
    rw [run, WP.spec_ok]
    exact ⟨σ1, glue spec, H1⟩

end

end Fl4ProofsA64.P3.Sched
