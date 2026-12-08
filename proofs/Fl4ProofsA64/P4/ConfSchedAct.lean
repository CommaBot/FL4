/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, `activateThread`** (l4v `activate_thread`, the last step of `call_kernel`).

With no pending yield (`tcbYieldTo = none`; **[S] scope, `completeYieldTo` is deferred**) `activateThread` reads the current thread's state: `running` and `idleThreadState` do nothing, `restart` copies the
restart PC to the next PC and makes the thread `running` (`stsAct`), any other state fails (no result). `activate_eval` is the one-run form of that.

Two cases, as for the scheduler: the current thread is **readable** (equal in both runs: the writes are the same object, `write_same`, and `stsAct` decides by `schedulable`, equal when the thread's context
is readable: `activate_lock`), or **silent** in both runs (it may differ between the runs: the writes are to silent TCBs, `activate_silent`, so each run is `SchedEq` and `AffectsEquiv` to its own start).
No [J]/[P]/[W]. The only premises are the [S] above and `hsc` (a readable thread's context is readable, `PasRefined.canRead_scZ`).
-/
import Fl4ProofsA64.P4.ConfSchedChk
import Fl4ProofsA64.P4.ConfInvRestart
import Fl4ProofsA64.P4.ConfInvTcbSusp

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The user context of the thread after `setNextPC (getRestartPC)`. -/
def uNext (x : Tcb) : UserContext :=
  ⟨(archTcbContextGet x.tcbArch).userFpuState, Function.update (archTcbContextGet x.tcbArch).userRegs .nextIP ((archTcbContextGet x.tcbArch).userRegs .faultIP)⟩

/-- The TCB after the restart PC is copied to the next PC. -/
def xNext (x : Tcb) : Tcb := { x with tcbArch := archTcbContextSet (uNext x) x.tcbArch }

/-- The state after the `restart` arm of `activateThread` for the current thread `c`. -/
def actRes (σ : State DetExt) (c : ObjRef) (x : Tcb) : State DetExt :=
  stsAct (updK (updK σ c (.tcb (xNext x))) c (.tcb { xNext x with tcbState := .running })) c

/-- **`activateThread`, one run**: unchanged, or (a `restart` thread) `actRes`. -/
theorem activate_eval {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) :
    r.2 = if x.tcbState = .restart then actRes σ σ.curThread x else σ := by
  unfold activateThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.curThread, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨x2, hk2, e2⟩ := threadGet_memZ hy2
  rw [hk] at hk2
  have hx2 : x2 = x := KernelObject.tcb.inj (Option.some.inj hk2).symm
  subst hx2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), σ) := by
    rcases when_memS hy3 with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hy hc
    · exact e
  rw [e3] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨x4, hk4, e4⟩ := threadGet_memZ hy4
  rw [hk] at hk4
  have hx4 : x4 = x2 := KernelObject.tcb.inj (Option.some.inj hk4).symm
  subst hx4
  have e4' : y4 = (x4.tcbState, σ) := by rw [e4]
  rw [e4'] at h4
  dsimp only at h4
  cases hs : x4.tcbState <;> rw [hs] at h4
  case running => have : r = ((), σ) := h4; rw [this, if_neg (by simp [hs])]
  case idleThreadState => have : r = ((), σ) := h4; rw [this, if_neg (by simp [hs])]
  case restart =>
    obtain ⟨z1, hz1, g1⟩ := bind_mem h4
    have ez1 : z1 = ((archTcbContextGet x4.tcbArch).userRegs .faultIP, σ) := by
      have := asUser_read_eq (σ := σ) (t := σ.curThread) (x := x4) hk (f := getRestartPC)
        (a := (archTcbContextGet x4.tcbArch).userRegs .faultIP) rfl
      rw [this] at hz1
      exact Set.mem_singleton_iff.mp hz1
    rw [ez1] at g1
    dsimp only at g1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have ez2 : z2 = ((), updK σ σ.curThread (.tcb (xNext x4))) := by
      have := asUser_writeD (σ := σ) (t := σ.curThread) (x := x4) hk (f := setNextPC ((archTcbContextGet x4.tcbArch).userRegs .faultIP))
        (u := uNext x4) rfl
      rw [this] at hz2
      exact Set.mem_singleton_iff.mp hz2
    rw [ez2] at g2
    dsimp only at g2
    rw [if_pos rfl]
    have hk' : (updK σ σ.curThread (.tcb (xNext x4))).kheap σ.curThread = some (.tcb (xNext x4)) := by simp [updK]
    have := setThreadState_eq (Z := DetExt) .running hk'
    rw [this] at g2
    have g2' : r = ((), stsAct (updK (updK σ σ.curThread (.tcb (xNext x4))) σ.curThread
      (.tcb { xNext x4 with tcbState := .running })) (updK σ σ.curThread (.tcb (xNext x4))).curThread) := Set.mem_singleton_iff.mp g2
    rw [g2']
    rfl
  all_goals exact absurd (show r ∈ (∅ : Set (Unit × State DetExt)) from h4) (Set.notMem_empty _)

/-- A write of a non-architecture object at a silent TCB is invisible to both equivalences. -/
theorem silent_write {aag : PASA L} {l : L} {σ : State DetExt} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (hs : Silent aag l p)
    {ko : KernelObject} (hko : NonArch ko) : SchedEq aag σ (updK σ p ko) ∧ AffectsEquiv aag l σ (updK σ p ko) := by
  have h1 := (ReadsEquiv.refl aag σ).write_unobs (NonArch.tcb x) hko hs.1
  have h2 := (AffectsEquiv.refl aag l σ).write_unobs (NonArch.tcb x) hko hs.2
  rw [updK_selfD hk] at h1 h2
  exact ⟨h1.sched, h2⟩

theorem stsAct_silent (aag : PASA L) (l : L) (σ : State DetExt) (t : ObjRef) : SchedEq aag σ (stsAct σ t) ∧ AffectsEquiv aag l σ (stsAct σ t) := by
  unfold stsAct
  split_ifs
  · exact ⟨(SchedEq.refl aag σ).actUpd _, (AffectsEquiv.refl aag l σ).schedUpd_any σ.schedulerAction .chooseNewThread⟩
  · exact ⟨SchedEq.refl aag σ, AffectsEquiv.refl aag l σ⟩

/-- **A silent current thread**: the run is `SchedEq` and `AffectsEquiv` to its own start. -/
theorem activate_silent (aag : PASA L) (l : L) {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hs : Silent aag l σ.curThread) {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 := by
  rw [activate_eval hk hy hr]
  split_ifs
  · unfold actRes
    obtain ⟨a1, b1⟩ := silent_write (aag := aag) (l := l) hk hs (NonArch.tcb (xNext x))
    have hk' : (updK σ σ.curThread (.tcb (xNext x))).kheap σ.curThread = some (.tcb (xNext x)) := by simp [updK]
    obtain ⟨a2, b2⟩ := silent_write (aag := aag) (l := l) hk' hs (NonArch.tcb { xNext x with tcbState := .running })
    obtain ⟨a3, b3⟩ := stsAct_silent aag l (updK (updK σ σ.curThread (.tcb (xNext x))) σ.curThread (.tcb { xNext x with tcbState := .running }))
      σ.curThread
    exact ⟨(a1.trans a2).trans a3, (b1.trans b2).trans b3⟩
  · exact ⟨SchedEq.refl aag σ, AffectsEquiv.refl aag l σ⟩

/-- **A readable current thread** (the same object in both runs): the restart arm writes the same TCBs and `stsAct` decides by `schedulable`, equal in both runs. -/
theorem activate_lock (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {x : Tcb}
    (hs : s.kheap s.curThread = some (.tcb x)) (ht : t.kheap t.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hrd : aag.canRead s.curThread) (hsc : ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1) (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 := by
  have hc : s.curThread = t.curThread := hI.curThread
  rw [activate_eval hs hy ha, activate_eval ht hy hb]
  split_ifs
  · unfold actRes
    rw [← hc]
    have w1 := hI.write_same s.curThread (NonArch.tcb (xNext x))
    have v1 := hA.write_same s.curThread (NonArch.tcb (xNext x))
    have w2 := w1.write_same s.curThread (NonArch.tcb { xNext x with tcbState := .running })
    have v2 := v1.write_same s.curThread (NonArch.tcb { xNext x with tcbState := .running })
    have k1 : (updK (updK s s.curThread (.tcb (xNext x))) s.curThread (.tcb { xNext x with tcbState := .running })).kheap s.curThread =
        some (.tcb { xNext x with tcbState := .running }) := by simp [updK]
    have k2 : (updK (updK t s.curThread (.tcb (xNext x))) s.curThread (.tcb { xNext x with tcbState := .running })).kheap s.curThread =
        some (.tcb { xNext x with tcbState := .running }) := by simp [updK]
    have hsch := schedulable_agree w2 v2 hrd k1 k2 (fun sc h => hsc sc h)
    exact stsAct_equiv w2 v2 hsch
  · exact ⟨hI, hA⟩

theorem actRes_curThread (σ : State DetExt) (c : ObjRef) (x : Tcb) : (actRes σ c x).curThread = σ.curThread := by
  unfold actRes stsAct updK
  split_ifs <;> rfl

theorem activate_curThread {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) : r.2.curThread = σ.curThread := by
  rw [activate_eval hk hy hr]
  split_ifs
  · exact actRes_curThread _ _ _
  · rfl

/-- **`activateThread`** after `schedule` (the action is `resumeCurThread` in both runs): either the current thread is readable and equal in both runs
(then `ReadsEquiv` is kept, with the same thread and action), or it is silent in both runs (then `SchedEq` is kept and the threads stay silent). -/
theorem activateThread_rr (aag : PASA L) (l : L) {s t : State DetExt} (hR : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    {x y : Tcb} (hs : s.kheap s.curThread = some (.tcb x)) (ht : t.kheap t.curThread = some (.tcb y))
    (hys : x.tcbYieldTo = none) (hyt : y.tcbYieldTo = none)
    (hcase : (s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction ∧ aag.canRead s.curThread ∧
        ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∨ (Silent aag l s.curThread ∧ Silent aag l t.curThread))
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1) (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    SchedEq aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 ∧
      ((a.2.curThread = b.2.curThread ∧ a.2.schedulerAction = b.2.schedulerAction) ∨
        (Silent aag l a.2.curThread ∧ Silent aag l b.2.curThread)) := by
  have ca := activate_curThread hs hys ha
  have cb := activate_curThread ht hyt hb
  rcases hcase with ⟨hc, hact, hrd, hsc⟩ | ⟨hss, hst⟩
  · have hI := hR.reads hc hact
    have hxy' : x = y := by
      have e := kheap_eq_of_obs hI hA (Or.inl hrd)
      rw [← hc] at ht
      rw [hs, ht] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxy'
    obtain ⟨h1, h2⟩ := activate_lock aag l hI hA hs ht hys hrd hsc ha hb
    exact ⟨h1.sched, h2, Or.inl ⟨h1.curThread, h1.schedulerAction⟩⟩
  · obtain ⟨e1, f1⟩ := activate_silent aag l hs hys hss ha
    obtain ⟨e2, f2⟩ := activate_silent aag l ht hyt hst hb
    exact ⟨(e1.symm.trans hR).trans e2, (f1.symm.trans hA).trans f2, Or.inr ⟨by rw [ca]; exact hss, by rw [cb]; exact hst⟩⟩

end

end Fl4ProofsA64.P4
