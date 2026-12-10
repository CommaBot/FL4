/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: `activateThread` in two runs** (l4v `activate_thread`).
With no pending yield (**[S] `tcbYieldTo = none`**, `completeYieldTo` is deferred) the current thread is either readable and the
same in both runs (`activate_lockX`: the same writes) or silent in both (`activate_silentX`: each run is invisible).
Port of the A64 `ConfSchedAct`. `hsc` (single state): a readable thread's context is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P3.NtfnSched

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xsa_updK_self {σ : State DetExt} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  unfold updK
  rw [← hk, Function.update_eq_self]

theorem xsa_getRestartPC {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    asUser (Z := DetExt) t getRestartPC σ = ({((archTcbContextGet x.tcbArch).userRegs .faultIP, σ)}, False) := by
  unfold asUser
  show (NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hk)]
  show ((pure _ : NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show NonDet.selectF (σ := State DetExt) (getRestartPC (archTcbContextGet x.tcbArch)) σ =
      ({(((archTcbContextGet x.tcbArch).userRegs .faultIP, archTcbContextGet x.tcbArch), σ)}, False) by
    simp only [NonDet.selectF, getRestartPC, getRegister, NonDet.gets]
    ext ⟨a, b⟩ <;> simp)]
  show ((pure _ : NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  have hx : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := rfl
  rw [hx]
  refine (nd_bind_one (Fl4Proofs.P3.Notif.setObject_eq (o' := KernelObject.tcb x) hk rfl) _).trans ?_
  rw [xsa_updK_self hk]
  rfl

/-- The TCB after the restart PC is copied to the next PC. -/
def xNextX (x : Tcb) : Tcb := setReg x .nextIP ((archTcbContextGet x.tcbArch).userRegs .faultIP)

/-- The state after the `restart` arm of `activateThread` for the current thread `c`. -/
def actResX (σ : State DetExt) (c : ObjRef) (x : Tcb) : State DetExt :=
  stsAct (updK (updK σ c (.tcb (xNextX x))) c (.tcb { xNextX x with tcbState := .running })) c

/-- **`activateThread`, one run**: unchanged, or (a `restart` thread) `actResX`. -/
theorem activate_evalX {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) :
    r.2 = if x.tcbState = .restart then actResX σ σ.curThread x else σ := by
  have same : ∀ y : Tcb, σ.kheap σ.curThread = some (.tcb y) → y = x := fun y h => by
    rw [hk] at h
    exact KernelObject.tcb.inj (Option.some.inj h.symm)
  unfold activateThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.curThread, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨x2, hk2, e2⟩ := threadGet_memZ hy2
  rw [same _ hk2] at e2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), σ) := by
    rcases when_memS hy3 with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hy hc
    · exact e
  rw [e3] at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨x4, hk4, e4⟩ := threadGet_memZ hy4
  rw [same _ hk4] at e4
  rw [e4] at h4
  dsimp only at h4
  cases hs : x.tcbState <;> rw [hs] at h4
  case running =>
    have e : r = ((), σ) := h4
    rw [e, if_neg (by simp)]
  case idleThreadState =>
    have e : r = ((), σ) := h4
    rw [e, if_neg (by simp)]
  case restart =>
    dsimp only at h4
    rw [nd_bind_one (xsa_getRestartPC hk)] at h4
    unfold setNextPC at h4
    rw [nd_bind_one (Fl4Proofs.P3.Notif.asUser_setRegister_eq _ _ hk)] at h4
    have hk' : (updK σ σ.curThread (.tcb (xNextX x))).kheap σ.curThread = some (.tcb (xNextX x)) := by simp
    have e := Fl4Proofs.P3.Notif.setThreadState_eq (Z := DetExt) .running hk'
    rw [if_pos rfl]
    have g : r ∈ (setThreadState (Z := DetExt) σ.curThread .running (updK σ σ.curThread (.tcb (xNextX x)))).1 := h4
    rw [e] at g
    rw [Set.mem_singleton_iff.mp g]
    rfl
  all_goals exact absurd (show r ∈ (∅ : Set (Unit × State DetExt)) from h4) (Set.notMem_empty _)

/-- A write at a silent TCB is invisible to both equivalences. -/
theorem silent_writeX {aag : PASX L} {l : L} {σ : State DetExt} {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x))
    (hs : SilentX aag l p) : SchedEqX aag σ (updK σ p (.tcb y)) ∧ AffectsEquivX aag l σ (updK σ p (.tcb y)) := by
  refine ⟨fun c a => ?_, ?_⟩
  · have h := xcb_reads_write (ReadsEquivX.refl aag (setCAX σ c a)) (p := p) (ko := .tcb x) (ko' := .tcb y) trivial trivial
      (fun r => absurd r hs.1)
    have e : updK (setCAX σ c a) p (.tcb x) = setCAX σ c a := xsa_updK_self hk
    rw [e] at h
    exact h
  · have h := xcb_affects_write (AffectsEquivX.refl aag l σ) (p := p) (ko := .tcb x) (ko' := .tcb y) trivial trivial
      (fun r => absurd r hs.2)
    rw [xsa_updK_self hk] at h
    exact h

theorem stsAct_silentX (aag : PASX L) (l : L) (σ : State DetExt) (t : ObjRef) :
    SchedEqX aag σ (stsAct σ t) ∧ AffectsEquivX aag l σ (stsAct σ t) := by
  unfold stsAct
  split_ifs
  · exact ⟨SchedEqX.actUpd (SchedEqX.refl aag σ) _ .chooseNewThread _ _,
      AffectsEquivX.actUpd (AffectsEquivX.refl aag l σ) _ .chooseNewThread _ _⟩
  · exact ⟨SchedEqX.refl aag σ, AffectsEquivX.refl aag l σ⟩

/-- **A silent current thread**: the run is invisible. -/
theorem activate_silentX (aag : PASX L) (l : L) {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (hy : x.tcbYieldTo = none) (hs : SilentX aag l σ.curThread) {r : Unit × State DetExt}
    (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) : SchedEqX aag σ r.2 ∧ AffectsEquivX aag l σ r.2 := by
  rw [activate_evalX hk hy hr]
  split_ifs
  swap
  · exact ⟨SchedEqX.refl aag σ, AffectsEquivX.refl aag l σ⟩
  unfold actResX
  obtain ⟨a1, b1⟩ := silent_writeX (aag := aag) (l := l) (y := xNextX x) hk hs
  have hk' : (updK σ σ.curThread (.tcb (xNextX x))).kheap σ.curThread = some (.tcb (xNextX x)) := by simp
  obtain ⟨a2, b2⟩ := silent_writeX (aag := aag) (l := l) (y := { xNextX x with tcbState := .running }) hk' hs
  obtain ⟨a3, b3⟩ := stsAct_silentX aag l (updK (updK σ σ.curThread (.tcb (xNextX x))) σ.curThread
    (.tcb { xNextX x with tcbState := .running })) σ.curThread
  exact ⟨(a1.trans a2).trans a3, (b1.trans b2).trans b3⟩

/-- `stsAct` keeps both relations when the two runs agree on the thread, the action and `schedulable`. -/
theorem stsAct_relX (aag : PASX L) (l : L) {σ τ : State DetExt} (t : ObjRef) (hI : ReadsEquivX aag σ τ)
    (hA : AffectsEquivX aag l σ τ) (hsch : schedulable t σ = schedulable t τ) :
    ReadsEquivX aag (stsAct σ t) (stsAct τ t) ∧ AffectsEquivX aag l (stsAct σ t) (stsAct τ t) := by
  unfold stsAct
  have hcond : (t = τ.curThread ∧ τ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t τ = true) ↔
      (t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true) := by
    rw [← hsch, ← hI.curThread, ← hI.schedulerAction]
  by_cases hc : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true
  · rw [if_pos hc, if_pos (hcond.2 hc)]
    have h1 : SchedEqX aag (schedUpd σ .chooseNewThread) (schedUpd τ .chooseNewThread) :=
      SchedEqX.actUpd hI.sched .chooseNewThread .chooseNewThread σ.reprogramTimer τ.reprogramTimer
    have h2 : AffectsEquivX aag l (schedUpd σ .chooseNewThread) (schedUpd τ .chooseNewThread) :=
      AffectsEquivX.actUpd hA .chooseNewThread .chooseNewThread σ.reprogramTimer τ.reprogramTimer
    have h3 : ReadsEquivX aag (schedUpd σ .chooseNewThread) (schedUpd τ .chooseNewThread) :=
      SchedEqX.reads h1 hI.curThread rfl
    exact ⟨h3, h2⟩
  · rw [if_neg hc, if_neg (fun h => hc (hcond.1 h))]
    exact ⟨hI, hA⟩

/-- **A readable current thread**, the same in both runs: the same writes, and `stsAct` decides alike. -/
theorem activate_lockX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {x : Tcb} (hs : s.kheap s.curThread = some (.tcb x)) (ht : t.kheap t.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    (hrd : aag.canRead s.curThread) (hsc : ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) : ReadsEquivX aag a.2 b.2 ∧ AffectsEquivX aag l a.2 b.2 := by
  have hc : s.curThread = t.curThread := hI.curThread
  rw [activate_evalX hs hy ha, activate_evalX ht hy hb]
  split_ifs
  swap
  · exact ⟨hI, hA⟩
  unfold actResX
  rw [← hc]
  have w1 := xcb_reads_write hI (p := s.curThread) (ko := .tcb (xNextX x)) (ko' := .tcb (xNextX x)) trivial trivial (fun _ => rfl)
  have v1 := xcb_affects_write hA (p := s.curThread) (ko := .tcb (xNextX x)) (ko' := .tcb (xNextX x)) trivial trivial (fun _ => rfl)
  have w2 := xcb_reads_write w1 (p := s.curThread) (ko := .tcb { xNextX x with tcbState := .running })
    (ko' := .tcb { xNextX x with tcbState := .running }) trivial trivial (fun _ => rfl)
  have v2 := xcb_affects_write v1 (p := s.curThread) (ko := .tcb { xNextX x with tcbState := .running })
    (ko' := .tcb { xNextX x with tcbState := .running }) trivial trivial (fun _ => rfl)
  have hsch := schedulable_agreeX w2 hrd (fun y sc hk h => by
    have e : y = { xNextX x with tcbState := .running } := by
      simp only [updK_kheap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk
      exact hk.symm
    rw [e] at h
    exact hsc sc h)
  exact stsAct_relX aag l s.curThread w2 v2 hsch

theorem activate_curThreadX {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hy : x.tcbYieldTo = none)
    {r : Unit × State DetExt} (hr : r ∈ ((activateThread : SMonad DetExt Unit) σ).1) : r.2.curThread = σ.curThread := by
  rw [activate_evalX hk hy hr]
  split_ifs
  swap
  · rfl
  unfold actResX stsAct updK
  split_ifs <;> rfl

/-- **`activateThread`** after `schedule`: the current thread is readable and equal in both runs (the action too), or silent in
both; either case is kept. -/
theorem activateThread_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hR : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    {x y : Tcb} (hs : s.kheap s.curThread = some (.tcb x)) (ht : t.kheap t.curThread = some (.tcb y))
    (hys : x.tcbYieldTo = none) (hyt : y.tcbYieldTo = none)
    (hcase : (s.curThread = t.curThread ∧ s.schedulerAction = t.schedulerAction ∧ aag.canRead s.curThread ∧
        ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∨ (SilentX aag l s.curThread ∧ SilentX aag l t.curThread))
    {a b : Unit × State DetExt} (ha : a ∈ ((activateThread : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((activateThread : SMonad DetExt Unit) t).1) :
    SchedEqX aag a.2 b.2 ∧ AffectsEquivX aag l a.2 b.2 ∧
      ((a.2.curThread = b.2.curThread ∧ a.2.schedulerAction = b.2.schedulerAction) ∨
        (SilentX aag l a.2.curThread ∧ SilentX aag l b.2.curThread)) := by
  have ca := activate_curThreadX hs hys ha
  have cb := activate_curThreadX ht hyt hb
  rcases hcase with ⟨hc, hact, hrd, hsc⟩ | ⟨hss, hst⟩
  · have hI := hR.reads hc hact
    have hxy : x = y := by
      have e : s.kheap s.curThread = t.kheap s.curThread := (hI.states _ hrd).kheap _ rfl
      rw [hc] at e
      rw [← hc, hs, hc, ht] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxy
    obtain ⟨h1, h2⟩ := activate_lockX aag l hI hA hs ht hys hrd hsc ha hb
    exact ⟨h1.sched, h2, Or.inl ⟨h1.curThread, h1.schedulerAction⟩⟩
  · obtain ⟨e1, f1⟩ := activate_silentX aag l hs hys hss ha
    obtain ⟨e2, f2⟩ := activate_silentX aag l ht hyt hst hb
    exact ⟨(e1.symm.trans hR).trans e2, (f1.symm.trans hA).trans f2, Or.inr ⟨ca ▸ hss, cb ▸ hst⟩⟩

end

end Fl4Proofs.P4
