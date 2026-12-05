/-
P3 (aarch64, A64-P3 Stage 3, s4w checkpoint b): **the body-end facts of `ARMVCPUSetTCB` (60) and `ARMVCPURun` (69)**.

`DrA σ σ'`: the frame of a VCPU step that may change the *current thread's* state to `Running` or `runningVM` (a run
parks its caller in `runningVM`, and `vcpu::check` / `complete_run` resume it) and may leave the scheduler action at
`choose_new_thread` (`set_thread_state` on the current thread). Other threads' states are not tracked: at a syscall
entry the scheduler action is `resume_cur_thread` (`JSyscallA.act`), so `SwA` holds at the end by the action alone
(`BodyOKA.ofEntryA`), and `BodyOKA` reads no other thread's state. `DlA` and `DcA` (`P3/Stage3DelFinVcpuA`) are `DrA`
steps (`DlA.toDr`, `DcA.toDr`).

* `SetTCB` (60) is a `DcA` step (`fl4VcpuSetTcbPre`: `fl4VcpuEndRun` / `fl4CompleteRun` of other threads only, the caller
  being `Restart`) followed by `DlA` steps (`fl4AssociateVcpuTcb`).
* `Run` (69) is a `DrA` step: `set_thread_state ct runningVM`, then `vcpu::check` (which may `complete_run` the caller).
* `BodyOKA.ofDr`: the body-end facts after `Restart` and a `DrA` step.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-! ## Notification accessors and `liftE` -/

theorem getNotification_dlA (p : ObjRef) : NdDlA (getNotification (Z := Unit) p) := by
  show NdDlA (getSimpleKo (Z := Unit) KernelObject.notification p)
  unfold getSimpleKo getObject
  vc_auto

theorem setNotification_dlA (p : ObjRef) (a : Notification) : NdDlA (setNotification (Z := Unit) p a) := by
  show NdDlA (setSimpleKo (Z := Unit) KernelObject.notification p a)
  unfold setSimpleKo getObject
  refine NdDlA.bind (NdDlA.getsThe _) fun _ => NdDlA.bind (NdDlA.assert _) fun _ => NdDlA.bind (NdDlA.assert _) fun _ => ?_
  exact setObject_dlA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)

theorem liftE_run_memA {ε α : Type} {m : NonDet (State Unit) α} {σ σ' : State Unit} {ws : α}
    (h : (.ok ws, σ') ∈ ((NonDetE.liftE m : NonDetE (State Unit) ε α).run σ).1) : (ws, σ') ∈ (m σ).1 := by
  unfold NonDetE.liftE at h
  rw [ExceptT.run_lift] at h
  obtain ⟨y, hy, h2⟩ := mem_bindA.1 h
  have h3 : ((Except.ok ws : Except ε α), σ') = (Except.ok y.1, y.2) := h2
  obtain ⟨e1, e2⟩ := Prod.mk.inj h3
  have e1' := Except.ok.inj e1
  subst e1'
  subst e2
  exact hy

/-! ## `SetTCB` -/

theorem archThreadSet_dlA (f : ArchTcb → ArchTcb) (t : ObjRef) : NdDlA (archThreadSet (Z := Unit) f t) := by
  intro σ r hr
  unfold archThreadSet at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy
    obtain rfl : y = (x, σ) := hy
    obtain ⟨ko, -, e⟩ := Sched.setObject_memA hr
    rw [e]; exact dlA_updTcbA (Sched.getTcb_kheapA hg) rfl rfl rfl

theorem fl4DissociateVcpuTcb_dlA (v t : ObjRef) : NdDlA (fl4DissociateVcpuTcb (Z := Unit) v t) := by
  unfold fl4DissociateVcpuTcb
  exact NdDlA.bind (dissociateVcpuTcb_dlA _ _) fun _ => fl4VcpuExtUpdate_dlA _ _

theorem fl4AssociateVcpuTcb_dlA (v t : ObjRef) : NdDlA (fl4AssociateVcpuTcb (Z := Unit) v t) := by
  unfold fl4AssociateVcpuTcb
  repeat' first
    | with_reducible exact archThreadGet_dlA _ _ | with_reducible exact getVcpu_dlA _
    | with_reducible exact archThreadSet_dlA _ _ | with_reducible exact vcpuUpdate_dlA _ _
    | with_reducible exact fl4DissociateVcpuTcb_dlA _ _ | with_reducible exact NdDlA.pure _
    | with_reducible refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only | split

theorem fl4CancelRun_dlA (t : ObjRef) : NdDlA (fl4CancelRun (Z := Unit) t) := by
  unfold fl4CancelRun
  refine NdDlA.bind (getRunVcpu_dlA _) fun o => ?_
  cases o with
  | none => exact NdDlA.pure _
  | some vc => exact NdDlA.bind (fl4VcpuExtUpdate_dlA _ _) fun _ => setRunVcpu_dlA _ _

theorem NotRunVmA.dc {σ σ' : State Unit} (hn : NotRunVmA σ) (K : DcA σ σ') : NotRunVmA σ' := by
  intro x' hx'
  rw [K.cur] at hx'
  obtain ⟨x, hx, e⟩ := K.ct x' hx'
  rw [e]; exact hn x hx

theorem notRunVm_restartA {σ : State Unit} {x : Tcb} : NotRunVmA (stUpdA σ σ.curThread x .restart) := by
  intro x' hx'
  have h : (stUpdA σ σ.curThread x .restart).kheap σ.curThread = some (.tcb x') := hx'
  simp only [stUpdA, setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
  subst h
  intro h
  simp at h

theorem setTcbRest_dcA (t : ObjRef) (σ : State Unit) (hn : NotRunVmA σ) (r : Unit × State Unit)
    (hr : r ∈ ((do
      let rv ← getRunVcpu (Z := Unit) t
      NonDet.when (rv ≠ none) (do
        let st ← getThreadState (Z := Unit) t
        if st = ThreadState.ext ExtThreadState.runningVM then fl4CompleteRun t .interrupt 0 0 0
        else fl4CancelRun t)) σ).1) :
    DcA σ r.2 := by
  obtain ⟨a4, ha4, hr⟩ := mem_bindA.1 hr
  have K4 := (getRunVcpu_dlA t σ a4 ha4).toDc
  have hn4 := NotRunVmA.dc hn K4
  have K5 : DcA a4.2 r.2 := by
    unfold NonDet.when at hr
    split at hr
    · obtain ⟨a5, ha5, hr⟩ := mem_bindA.1 hr
      unfold getThreadState threadGet at ha5
      obtain ⟨y, hy, hb⟩ := mem_bindA.1 ha5
      change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t a4.2) a4.2).1 at hy
      cases hg : getTcb (Z := Unit) t a4.2 with
      | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
      | some x =>
        rw [hg] at hy
        obtain rfl : y = (x, a4.2) := hy
        obtain rfl : a5 = (x.tcbState, a4.2) := hb
        dsimp only at hr
        split at hr
        · rename_i hrun
          refine fl4CompleteRun_dcA t _ _ _ _ a4.2 ⟨fun e => ?_, fun x' hx' => ?_⟩ r hr
          · exact hn4 x (e ▸ Sched.getTcb_kheapA hg) hrun
          · rw [Sched.getTcb_kheapA hg] at hx'
            obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
            rw [hrun]; rfl
        · exact (fl4CancelRun_dlA t a4.2 r hr).toDc
    · obtain rfl : r = ((), a4.2) := Set.mem_singleton_iff.1 hr
      exact (dlA_refl _).toDc
  exact K4.trans K5

theorem fl4VcpuSetTcbPre_dcA (vc t : ObjRef) (σ : State Unit) (hn : NotRunVmA σ) (r : Unit × State Unit)
    (hr : r ∈ (fl4VcpuSetTcbPre (Z := Unit) vc t σ).1) : DcA σ r.2 := by
  unfold fl4VcpuSetTcbPre at hr
  obtain ⟨a1, ha1, hr⟩ := mem_bindA.1 hr
  have K1 := fl4VcpuEndRun_dcA vc σ hn a1 ha1
  have hn1 := NotRunVmA.dc hn K1
  obtain ⟨a2, ha2, hr⟩ := mem_bindA.1 hr
  obtain ⟨tv, σ2⟩ := a2
  have K2 := (archThreadGet_dlA _ _ a1.2 (tv, σ2) ha2).toDc
  have hn2 := NotRunVmA.dc hn1 K2
  cases tv with
  | none => exact K1.trans (K2.trans (setTcbRest_dcA t σ2 hn2 r hr))
  | some old =>
    obtain ⟨a3, ha3, hr3⟩ := mem_bindA.1 hr
    have K3 := fl4VcpuEndRun_dcA old σ2 hn2 a3 ha3
    exact K1.trans (K2.trans (K3.trans (setTcbRest_dcA t a3.2 (NotRunVmA.dc hn2 K3) r hr3)))

theorem fl4PerformSetTcb_dcA (vc t : ObjRef) (σ : State Unit) (hn : NotRunVmA σ) (r : List Data × State Unit)
    (hr : r ∈ (fl4PerformVcpuInv (Z := Unit) (.setTcb vc t) σ).1) : DcA σ r.2 := by
  unfold fl4PerformVcpuInv at hr
  obtain ⟨a, ha, h2⟩ := mem_bindA.1 hr
  obtain ⟨b, hb, h3⟩ := mem_bindA.1 h2
  have e : r = ([], b.2) := Set.mem_singleton_iff.1 h3
  rw [e]
  exact (fl4VcpuSetTcbPre_dcA vc t σ hn a ha).trans ((fl4AssociateVcpuTcb_dlA vc t a.2 b hb).toDc)

/-! ## The current-thread frame -/

/-- **The frame of a VCPU step on the current thread** (module docstring). -/
structure DrA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  sc : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k)
  ct : ∀ x', σ'.kheap σ.curThread = some (.tcb x') → ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
    (x'.tcbState = x.tcbState ∨ x'.tcbState = .running ∨ x'.tcbState = .ext .runningVM)

theorem DlA.toDr {σ σ' : State Unit} (h : DlA σ σ') : DrA σ σ' :=
  ⟨h.cur, h.time, h.last, h.csc, h.cons, h.rel, Or.inl h.act, h.sc, fun x' hx' => by
    obtain ⟨x, hx, e⟩ := h.tcb _ x' hx'
    exact ⟨x, hx, Or.inl e⟩⟩

theorem DcA.toDr {σ σ' : State Unit} (h : DcA σ σ') : DrA σ σ' :=
  ⟨h.cur, h.time, h.last, h.csc, h.cons, h.rel, Or.inl h.act, h.sc, fun x' hx' => by
    obtain ⟨x, hx, e⟩ := h.ct x' hx'
    exact ⟨x, hx, Or.inl e⟩⟩

theorem DrA.trans {a b c : State Unit} (h1 : DrA a b) (h2 : DrA b c) : DrA a c where
  cur := h2.cur.trans h1.cur
  time := h2.time.trans h1.time
  last := h2.last.trans h1.last
  csc := h2.csc.trans h1.csc
  cons := h2.cons.trans h1.cons
  rel := h2.rel.trans h1.rel
  act := by
    rcases h2.act with e | e
    · rcases h1.act with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr (e.trans e')
    · exact Or.inr e
  sc := fun p y k h => h1.sc p y k (h2.sc p y k h)
  ct := fun x hx => by
    obtain ⟨y, hy, e⟩ := h2.ct x (by rw [h1.cur]; exact hx)
    rw [h1.cur] at hy
    obtain ⟨z, hz, f⟩ := h1.ct y hy
    refine ⟨z, hz, ?_⟩
    rcases e with e | e | e
    · rcases f with f | f | f
      · exact Or.inl (e.trans f)
      · exact Or.inr (Or.inl (e.trans f))
      · exact Or.inr (Or.inr (e.trans f))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

/-- A computation, started with `t` the current thread, that is a `DrA` step. -/
def NdDrC {α : Type} (t : ObjRef) (m : NonDet (State Unit) α) : Prop :=
  ∀ σ : State Unit, t = σ.curThread → ∀ r ∈ (m σ).1, DrA σ r.2

theorem NdDrC.ofDl {α : Type} {t : ObjRef} {m : NonDet (State Unit) α} (h : NdDlA m) : NdDrC t m :=
  fun σ _ r hr => (h σ r hr).toDr

theorem NdDrC.bind {α β : Type} {t : ObjRef} {m : NonDet (State Unit) α} {f : α → NonDet (State Unit) β}
    (hm : NdDrC t m) (hf : ∀ a, NdDrC t (f a)) : NdDrC t (m >>= f) := fun σ ht r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have K := hm σ ht x hx
  exact K.trans (hf x.1 x.2 (ht.trans K.cur.symm) r hr)

theorem setThreadState_drC (t : ObjRef) (ts : ThreadState) (hs : ts = .running ∨ ts = .ext .runningVM) :
    NdDrC t (Fl4SpecA64.setThreadState (Z := Unit) t ts) := by
  intro σ ht r hr
  unfold Fl4SpecA64.setThreadState at hr
  obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, ea⟩ := threadSet_memA _ _ ha1
  unfold Fl4SpecA64.setThreadStateAct at h2
  obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
  obtain rfl : d = (a1.2.curThread, a1.2) := hd
  obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
  obtain rfl : e = (a1.2.schedulerAction, a1.2) := he
  obtain ⟨f, hf, h2⟩ := mem_bindA.1 h2
  obtain rfl : f = (schedulable t a1.2, a1.2) := hf
  have key : r.2 = a1.2 ∨ r.2 = { a1.2 with schedulerAction := .chooseNewThread } := by
    unfold NonDet.when at h2
    split at h2
    · right
      unfold setSchedulerAction at h2
      have h3 := Set.mem_singleton_iff.1 h2
      rw [h3]
    · left
      have h3 := Set.mem_singleton_iff.1 h2
      rw [h3]
  have kh : r.2.kheap = Function.update σ.kheap t (some (.tcb { y with tcbState := ts })) := by
    rcases key with h | h <;> rw [h, ea]
  have hf2 : r.2.curThread = σ.curThread ∧ r.2.curTime = σ.curTime ∧ r.2.machineState = σ.machineState ∧
      r.2.curSc = σ.curSc ∧ r.2.consumedTime = σ.consumedTime ∧ r.2.releaseQueue = σ.releaseQueue := by
    rcases key with h | h <;> rw [h, ea] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hf2.1, hf2.2.1, by rw [hf2.2.2.1], hf2.2.2.2.1, hf2.2.2.2.2.1, hf2.2.2.2.2.2, ?_,
    fun p y' k hp => ?_, fun x' hx' => ?_⟩
  · rcases key with h | h
    · left; rw [h, ea]
    · right; rw [h]
  · rw [kh] at hp
    by_cases e : p = t
    · subst e; rw [Function.update_self] at hp; cases hp
    · rwa [Function.update_of_ne e] at hp
  · rw [kh, ← ht, Function.update_self] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    refine ⟨y, by rw [← ht]; exact hy, Or.inr ?_⟩
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem NdDrC.when {t : ObjRef} {P : Prop} {inst : Decidable P} {m : NonDet (State Unit) Unit} (h : NdDrC t m) :
    NdDrC t (NonDet.when P m) := fun σ ht r hr => by
  unfold NonDet.when at hr
  split at hr
  · exact h σ ht r hr
  · obtain rfl : r = ((), σ) := Set.mem_singleton_iff.1 hr
    exact (dlA_refl σ).toDr

theorem fl4CompleteRun_drC (t : ObjRef) (stop : RunStop) (w1 w2 w3 : Fl4SpecA64.Word) :
    NdDrC t (fl4CompleteRun (Z := Unit) t stop w1 w2 w3) := by
  unfold fl4CompleteRun
  refine NdDrC.bind (NdDrC.ofDl (getRunVcpu_dlA _)) fun o => ?_
  cases o with
  | none => exact NdDrC.ofDl (NdDlA.pure _)
  | some vc =>
    refine NdDrC.bind (NdDrC.ofDl (fl4VcpuFlush_dlA _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (getVcpu_dlA _)) fun v => ?_
    refine NdDrC.bind ?_ fun _ => ?_
    · refine NdDrC.ofDl (NdDlA.when (NdDlA.bind (getCap_dlA _) fun buf => ?_))
      split
      · exact NdDlA.when (fl4ReadStateToFrame_dlA _ _ _)
      · exact NdDlA.pure _
    refine NdDrC.bind (NdDrC.ofDl (fl4VcpuExtUpdate_dlA _ _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (setRunVcpu_dlA _ _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (asUser_dlA _ _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (asUser_dlA _ _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (setMessageInfo_dlA _ _)) fun _ => ?_
    refine NdDrC.bind (NdDrC.ofDl (asUser_dlA _ _)) fun _ => ?_
    exact setThreadState_drC t _ (Or.inl rfl)

theorem fl4VcpuCheck_drC (t : ObjRef) : NdDrC t (fl4VcpuCheck (Z := Unit) t) := by
  unfold fl4VcpuCheck
  refine NdDrC.bind (NdDrC.ofDl (threadGet_dlA _ _)) fun st => ?_
  refine NdDrC.when ?_
  refine NdDrC.bind (NdDrC.ofDl (getRunVcpu_dlA _)) fun vo => ?_
  cases vo with
  | none =>
    exact NdDrC.bind (NdDrC.ofDl (asUser_dlA _ _)) fun _ => setThreadState_drC t _ (Or.inl rfl)
  | some _ =>
    refine NdDrC.bind (NdDrC.ofDl (threadGet_dlA _ _)) fun no => ?_
    cases no with
    | none => exact NdDrC.ofDl (NdDlA.pure _)
    | some n =>
      refine NdDrC.bind (NdDrC.ofDl (getNotification_dlA _)) fun ntfn => ?_
      split
      · exact NdDrC.bind (NdDrC.ofDl (setNotification_dlA _ _)) fun _ => fl4CompleteRun_drC t _ _ _ _
      · exact NdDrC.ofDl (NdDlA.pure _)

theorem fl4PerformRun_drC (vc ct frame : ObjRef) (offset inMask outMask : Fl4SpecA64.Word)
    (vg : Fl4SpecA64.Word × List Fl4SpecA64.Word) :
    NdDrC ct (fl4PerformVcpuInv (Z := Unit) (.run vc ct frame offset inMask outMask vg)) := by
  unfold fl4PerformVcpuInv
  refine NdDrC.bind (NdDrC.ofDl (fl4VcpuFlush_dlA _)) fun _ => ?_
  refine NdDrC.bind (NdDrC.ofDl (fl4WriteStateFromFrame_dlA _ _ _ _)) fun _ => ?_
  refine NdDrC.bind (NdDrC.ofDl (fl4VcpuExtUpdate_dlA _ _)) fun _ => ?_
  refine NdDrC.bind (NdDrC.ofDl (setRunVcpu_dlA _ _)) fun _ => ?_
  refine NdDrC.bind (setThreadState_drC ct _ (Or.inr rfl)) fun _ => ?_
  refine NdDrC.bind (fl4VcpuCheck_drC ct) fun _ => ?_
  exact NdDrC.ofDl (NdDlA.pure _)

theorem archPerformVcpu_memA {i : Fl4VcpuInvocation} {σ σ' : State Unit} {ws : List Data}
    (h : (.ok ws, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu i)).run σ).1) :
    (ws, σ') ∈ (fl4PerformVcpuInv (Z := Unit) i σ).1 := by
  have e : fl4ArchPerformInvocation (Z := Unit) (.vcpu i) = NonDetE.liftE (fl4PerformVcpuInv i) := rfl
  rw [e] at h
  exact liftE_run_memA h

/-! ## The body-end facts -/

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

open Fl4ProofsA64.P3.Sched in
/-- **`BodyOKA.ofEntry` with the current thread's state any `ActivateStateOKA` one** (a VCPU run leaves the caller in
`runningVM`). -/
theorem Sched.BodyOKA.ofEntryA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hact : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread) (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState) :
    BodyOKA σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, fun t e => ?_, fun h => ?_, fun y' k hk _ _ _ o ho => ?_⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hsc] at hk
    obtain ⟨y, hy, e1, e2, -⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hsc ▸ h)
  · exact hrun h x (hthr ▸ hx)
  · rcases hact with h | h
    · rw [h, J.act] at e; cases e
    · rw [h] at e; cases e
  · rw [hsc] at h ⊢; exact J.curScNotIdle h
  · rw [hsc] at hk
    obtain ⟨y, hy, -, -, e3⟩ := hobj y' k hk
    obtain ⟨x, hx, hxs, -⟩ := J.curInv.tcb
    obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ x _ hx hxs
    rw [hy] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [e3, hzt] at ho
    rw [hrel, ← Option.some.inj ho]
    exact J.curInv.notRel

/-- **The body-end facts after `Restart` and a `DrA` step** (module docstring). -/
theorem Sched.BodyOKA.ofDr
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (K : DrA (stUpdA σ σ.curThread x .restart) σ') :
    Sched.BodyOKA σ' m ∧ σ'.curThread = σ.curThread := by
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y, j, hy'⟩ := J.curInv.sc
    rw [e, hk] at hy'; cases hy'
  refine ⟨Sched.BodyOKA.ofEntryA J K.act K.time K.last K.cur K.csc K.cons K.rel (fun y' k hy => ?_)
    (fun _ x' hx' => ?_), K.cur⟩
  · have h1 := K.sc _ _ _ hy
    simp only [stUpdA, setObjA, Function.update_of_ne ne] at h1
    exact ⟨y', h1, rfl, rfl, rfl⟩
  · obtain ⟨x0, hx0, e⟩ := K.ct x' hx'
    simp only [stUpdA, setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx0
    subst hx0
    rcases e with e | e | e
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inr (Or.inr rfl))

/-- **`SetTCB`'s body-end facts** from its perform. -/
theorem Sched.BodyOKA.ofVcpuSetTcb
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {vc t : ObjRef}
    (h : (.ok [], σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.setTcb vc t))).run
      (stUpdA σ σ.curThread x .restart)).1) : Sched.BodyOKA σ' m ∧ σ'.curThread = σ.curThread :=
  Sched.BodyOKA.ofDr J hk (DcA.toDr (fl4PerformSetTcb_dcA vc t _ notRunVm_restartA ([], σ')
    (archPerformVcpu_memA h)))

/-- **`Run`'s body-end facts** from its perform (the caller `ct` is the current thread). -/
theorem Sched.BodyOKA.ofVcpuRun
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {vc frame : ObjRef}
    {offset inMask outMask : Fl4SpecA64.Word} {vg : Fl4SpecA64.Word × List Fl4SpecA64.Word}
    (h : (.ok [], σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
      (.vcpu (.run vc σ.curThread frame offset inMask outMask vg))).run (stUpdA σ σ.curThread x .restart)).1) :
    Sched.BodyOKA σ' m ∧ σ'.curThread = σ.curThread := by
  have hp := archPerformVcpu_memA h
  exact Sched.BodyOKA.ofDr J hk (fl4PerformRun_drC vc σ.curThread frame offset inMask outMask vg
    (stUpdA σ σ.curThread x .restart) rfl ([], σ') hp)

end

end

end Fl4ProofsA64.P3
