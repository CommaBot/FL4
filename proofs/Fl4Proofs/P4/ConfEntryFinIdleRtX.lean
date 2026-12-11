/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 Slot 2, Stage 2a (continued): the reprogram flag** (`ConfEntryFinIdleRtX`, over `ConfEntryFinIdleX`; prefix `cewr_`).

`fl4Awaken` (FL4's TCB timers) may fire any number of timers, each setting `reprogramTimer`; the witness `σ1` has the flag clear, so the two runs of `fl4Awaken`
from the `R`-related pair can be `s` / `t` or `T s` / `T t` or mixed (`T` = flag set), and a mixed pair is not `R`-related. The flag is only read by `scAndTimer`, whose
`switchSchedContext` first sets it (the idle context differs from the root context). This module proves
* `cewr_awaken_cases`: the outcomes of `fl4Awaken` are `s` and `T s`;
* `cewr_sched_pre` / `cewr_choose_out`: the part of `schedule` before `scAndTimer` is deterministic at a `cewf_B` state (`cewr_g`: the idle thread is current, the global
  VSpace root loaded);
* `cewr_ssc`: `scAndTimer` has the same outcomes from `w` and `T w` (the reads before the flag write do not see it);
* `cewr_rest_eq`: `schedule; activateThread` has the same outcomes from `s` and `T s`;
* `cewr_finish`, `cewr_call`, `cewr_pair_conf`: `fl4Awaken; schedule; activateThread` is lockstep (`Rl cewf_B cewf_C`), hence the `ReadsEquivX` / `AffectsEquivX` corollary.
Named premises: none (`numDomains = 1` is a hypothesis). No [J]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryFinIdleX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The state with the reprogram flag set. -/
def cewr_T (s : State Z) : State Z := { s with reprogramTimer := true }

theorem cewr_bind_eq {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} {s s' : State Z} {a : α} (h : Outs m s {(a, s')}) :
    (NonDet.bind m f s).1 = (f a s').1 := by
  ext x
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain rfl := Set.mem_singleton_iff.1 ((h y).1 hy)
    exact hx
  · intro hx
    exact ⟨(a, s'), (h _).2 rfl, hx⟩

theorem cewr_bind_congr {α β : Type} {m m' : SMonad Z α} {f : α → SMonad Z β} {s s' : State Z} (h : (m s).1 = (m' s').1) :
    (NonDet.bind m f s).1 = (NonDet.bind m' f s').1 := by
  ext x
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, by rw [← h]; exact hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, by rw [h]; exact hy, hx⟩

theorem cewr_bind_assoc {α β γ : Type} {m : SMonad Z α} {f : α → SMonad Z β} {g : β → SMonad Z γ} {s : State Z} :
    (NonDet.bind (NonDet.bind m f) g s).1 = (NonDet.bind m (fun a => NonDet.bind (f a) g) s).1 := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hy⟩, hx⟩
    exact ⟨z, hz, y, hy, hx⟩
  · rintro ⟨z, hz, y, hy, hx⟩
    exact ⟨y, ⟨z, hz, hy⟩, hx⟩

/-! ### `fl4Awaken` -/

theorem cewr_awaken_cases {u : State Z} (hnb : ∀ q tc, u.kheap q = some (.tcb tc) → tc.tcbBoundNotification = none) :
    ∀ x ∈ (fl4Awaken u).1, x = ((), u) ∨ x = ((), cewr_T u) := by
  intro x hx
  have key : ∀ t, fl4TimerFires u t → t = u ∨ t = cewr_T u := by
    intro t ht
    induction ht with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      obtain ⟨σ1, h1, rfl⟩ := hbc
      right
      rcases ih with rfl | rfl
      · rcases h1 with rfl | ⟨t', tc, n, bb, hk, hb, -⟩
        · rfl
        · rw [hnb t' tc hk] at hb; cases hb
      · rcases h1 with rfl | ⟨t', tc, n, bb, hk, hb, -⟩
        · rfl
        · rw [hnb t' tc hk] at hb; cases hb
  rcases key x.2 hx with h | h
  · exact Or.inl (Prod.ext (Subsingleton.elim _ _) h)
  · exact Or.inr (Prod.ext (Subsingleton.elim _ _) h)

/-! ### `schedule` before `scAndTimer` is deterministic -/

theorem cewr_awakenQ {s : State Z} (hrq : s.releaseQueue = []) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
  intro x
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, hrq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by rw [e]; simp [the]
  show NonDet.WhileResults _ _ () s x ↔ x = ((), s)
  constructor
  · intro hw
    cases hw with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  · rintro rfl; exact NonDet.WhileResults.done hc

/-- The state after `schedule`'s choice of the idle thread. -/
def cewr_g (u : State Z) : State Z := { cewf_cr3 u with curThread := idT.bv, schedulerAction := .resumeCurThread }

theorem cewr_choose_out {u : State Z} (hB : cewf_B u) : Outs (scheduleChooseNewThread : SMonad Z Unit) u {((), cewr_g u)} := by
  obtain ⟨tc, hk, hv, -, -, -⟩ := hB.itcb
  have hg : Outs (NonDet.gets fun s : State Z => s.idleThread) u {(idT.bv, u)} := by
    rw [← hB.idle]; exact Outs.gets' _ _
  have harb : Outs (archSwitchToIdleThread : SMonad Z Unit) u {((), cewf_cr3 u)} := by
    unfold archSwitchToIdleThread
    exact Outs.bind1 hg (cewf_setVmRoot hk hv)
  have hct : Outs (chooseThread : SMonad Z Unit) u {((), { cewf_cr3 u with curThread := idT.bv })} := by
    unfold chooseThread
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curDomain) u) ?_
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.readyQueues u.curDomain) u) ?_
    rw [if_pos hB.rqs]
    unfold switchToIdleThread
    refine Outs.bind1 hg ?_
    refine Outs.bind1 harb ?_
    exact Outs.modify' _ _
  unfold scheduleChooseNewThread
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.domainTime) u) ?_
  refine Outs.bind1 (Outs.when_false hB.dt u) ?_
  refine Outs.bind1 hct ?_
  exact Outs.modify' _ _

theorem cewr_sched_pre (hnd : numDomains = 1) {u : State Z} (hB : cewf_B u) :
    (NonDet.bind (schedule : SMonad Z Unit) (fun _ => activateThread) u).1 =
      (NonDet.bind (scAndTimer : SMonad Z Unit) (fun _ => activateThread) (cewr_g u)).1 := by
  have h4 : Outs (NonDet.gets (schedulable u.curThread) : SMonad Z Bool) u {(false, u)} := by
    rw [← hB.nsch]; exact Outs.gets' _ _
  have h5 : Outs (NonDet.gets fun s : State Z => s.schedulerAction) u {(.chooseNewThread, u)} := by
    rw [← hB.act]; exact Outs.gets' _ _
  unfold schedule
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq (cewr_awakenQ hB.rq)).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq (outs_checkDomainTime (s := u) hnd)).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq (Outs.gets' (fun s : State Z => s.curThread) u)).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq h4).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq h5).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq (Outs.when_false (c := false = true) (by simp) u)).trans ?_
  refine cewr_bind_assoc.trans ?_
  refine (cewr_bind_eq (cewr_choose_out hB)).trans ?_
  rfl

/-! ### `scAndTimer` does not see the flag -/

/-- What `switchSchedContext` does after the flag write. -/
def cewr_ssc3 (p : ObjRef) : SMonad Z Unit := do
  let reprogram ← NonDet.gets fun s : State Z => s.reprogramTimer
  NonDet.when reprogram commitTime
  NonDet.modify fun s => { s with curSc := p }

theorem cewr_ssc_reads {v : State Z} {tc : Tcb} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : v.kheap v.curThread = some (.tcb tc)) (hp : tc.tcbSchedContext = some p)
    (hsc : v.kheap v.curSc = some (.schedContext sc n)) :
    (switchSchedContext v).1 =
      (NonDet.bind (NonDet.when (p ≠ v.curSc) (NonDet.bind (NonDet.modify fun s : State Z => { s with reprogramTimer := true })
        fun _ => ifConstantBandwidthRefillUnblockCheck (some p))) (fun _ => cewr_ssc3 p) v).1 := by
  have h3 : Outs (getTcbObjRef Tcb.tcbSchedContext v.curThread : SMonad Z (Option ObjRef)) v {(some p, v)} := by
    have := cewf_threadGetO hk Tcb.tcbSchedContext
    rw [hp] at this
    exact this
  have h5 : Outs (getSchedContext v.curSc : SMonad Z SchedContext) v {(sc, v)} := by
    intro x
    constructor
    · intro hx
      obtain ⟨n', hk', e⟩ := cewx2_getSc_mem hx
      rw [hsc] at hk'
      have := (KernelObject.schedContext.inj (Option.some.inj hk')).1
      exact Prod.ext this.symm e
    · intro hx
      obtain rfl := Set.mem_singleton_iff.1 hx
      unfold getSchedContext getObject NonDet.getsThe
      simp [NonDet.assertOpt, NonDet.pure, readObject, hsc, Pure.pure, Bind.bind, NonDet.bind]
  unfold switchSchedContext
  refine (cewr_bind_eq (Outs.gets' (fun s : State Z => s.curSc) v)).trans ?_
  refine (cewr_bind_eq (Outs.gets' (fun s : State Z => s.curThread) v)).trans ?_
  refine (cewr_bind_eq h3).trans ?_
  refine (cewr_bind_eq (m := NonDet.assertOpt (some p)) (a := p) (s' := v) (fun x => Iff.rfl)).trans ?_
  refine (cewr_bind_eq h5).trans ?_
  rfl

theorem cewr_ssw {w : State Z} {tc : Tcb} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : w.kheap w.curThread = some (.tcb tc)) (hp : tc.tcbSchedContext = some p)
    (hsc : w.kheap w.curSc = some (.schedContext sc n)) (hne : p ≠ w.curSc) :
    (switchSchedContext w).1 = (switchSchedContext (cewr_T w)).1 := by
  refine (cewr_ssc_reads hk hp hsc).trans (Eq.trans ?_ (cewr_ssc_reads (v := cewr_T w) hk hp hsc).symm)
  refine cewr_bind_congr ?_
  have hne' : p ≠ (cewr_T w).curSc := hne
  have hM : ∀ v : State Z, (NonDet.bind (NonDet.modify (fun s : State Z => { s with reprogramTimer := true }))
      (fun _ => ifConstantBandwidthRefillUnblockCheck (some p)) v).1 = (ifConstantBandwidthRefillUnblockCheck (some p) (cewr_T v)).1 :=
    fun v => cewr_bind_eq (Outs.modify' (fun s : State Z => { s with reprogramTimer := true }) v)
  unfold NonDet.when
  rw [if_pos hne, if_pos hne', hM w, hM (cewr_T w)]
  rfl

theorem cewr_ssc {w : State Z} {tc : Tcb} {p : ObjRef} {sc : SchedContext} {n : Nat}
    (hk : w.kheap w.curThread = some (.tcb tc)) (hp : tc.tcbSchedContext = some p)
    (hsc : w.kheap w.curSc = some (.schedContext sc n)) (hne : p ≠ w.curSc) :
    (NonDet.bind (scAndTimer : SMonad Z Unit) (fun _ => activateThread) w).1 =
      (NonDet.bind (scAndTimer : SMonad Z Unit) (fun _ => activateThread) (cewr_T w)).1 := by
  refine cewr_bind_congr ?_
  unfold scAndTimer
  exact cewr_bind_congr (cewr_ssw hk hp hsc hne)

/-! ### `schedule; activateThread` does not see the flag -/

theorem cewr_B_T {u : State Z} (hB : cewf_B u) : cewf_B (cewr_T u) :=
  ⟨hB.act, hB.rq, hB.fpu, hB.nb, hB.dt, hB.rqs, by have := hB.nsch; unfold schedulable at this ⊢; exact this, hB.idle, hB.itcb, hB.csc, hB.ne⟩

theorem cewr_rest_eq (hnd : numDomains = 1) {u : State Z} (hB : cewf_B u) :
    (NonDet.bind (schedule : SMonad Z Unit) (fun _ => activateThread) u).1 =
      (NonDet.bind (schedule : SMonad Z Unit) (fun _ => activateThread) (cewr_T u)).1 := by
  refine (cewr_sched_pre hnd hB).trans (Eq.trans ?_ (cewr_sched_pre hnd (cewr_B_T hB)).symm)
  obtain ⟨tc, hk, -, -, -, hsc⟩ := hB.itcb
  obtain ⟨sc, n, hcs⟩ := hB.csc
  exact cewr_ssc (w := cewr_g u) (tc := tc) (p := idleScPtr) (sc := sc) (n := n) hk hsc hcs hB.ne

/-! ### The finish -/

theorem cewr_finish (hnd : numDomains = 1) :
    Rl cewf_B (fun _ s => cewf_C s) (fl4Awaken >>= fun _ => schedule >>= fun _ => activateThread : SMonad Z Unit) := by
  intro s t hR hB x hx y hy
  have hBt := cewf_B_R hR hB
  have hRT : cewx2_R (cewr_T s) (cewr_T t) := by
    obtain ⟨a, r, rfl⟩ := hR
    exact ⟨a, r, rfl⟩
  have hrest : Rl cewf_B (fun _ s => cewf_C s) (schedule >>= fun _ => activateThread : SMonad Z Unit) :=
    Rl.bind (cewf_stepE hnd) fun _ => cewf_stepG
  obtain ⟨x1, hx1, hx⟩ := hx
  obtain ⟨y1, hy1, hy⟩ := hy
  have hx' : x ∈ (NonDet.bind (schedule : SMonad Z Unit) (fun _ => activateThread) (cewr_T s)).1 := by
    rcases cewr_awaken_cases hB.nb x1 hx1 with e | e
    · rw [e] at hx
      rw [← cewr_rest_eq hnd hB]; exact hx
    · rw [e] at hx; exact hx
  have hy' : y ∈ (NonDet.bind (schedule : SMonad Z Unit) (fun _ => activateThread) (cewr_T t)).1 := by
    rcases cewr_awaken_cases hBt.nb y1 hy1 with e | e
    · rw [e] at hy
      rw [← cewr_rest_eq hnd hBt]; exact hy
    · rw [e] at hy; exact hy
  exact hrest _ _ hRT (cewr_B_T hB) x hx' y hy'

/-- **`fl4CallKernel` is lockstep** once the event stage is lockstep and ends in `cewf_B` (the skeleton `.userLevelFault`, `.vmFaultEvent`,
`.unknownSyscall` reuse). -/
theorem cewr_call (hnd : numDomains = 1) {P : State Z → Prop} {ev : Event}
    (hE : Rl P (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true ev) (fun _ => withoutPreemption preemptionPath)))) :
    Rl P (fun _ s => cewf_C s) (fl4CallKernel true ev : SMonad Z Unit) := by
  unfold fl4CallKernel
  exact Rl.bind hE fun _ => cewr_finish hnd

end

/-- **Two-run confidentiality of a blocked-thread fault entry** (`Unit` outcomes, `aagWX`). -/
theorem cewr_pair_conf (hnd : numDomains = 1) {ev : Event} {P : State Unit → Prop}
    (hE : Rl P (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true ev) (fun _ => withoutPreemption preemptionPath))))
    {s t : State Unit} (hR : cewx2_R s t) (hP : P s) (x : DetExt) :
    ∀ a ∈ ((fl4CallKernel true ev : SMonad Unit Unit) s).1, ∀ b ∈ ((fl4CallKernel true ev : SMonad Unit Unit) t).1,
      ReadsEquivX aagWX (liftX a.2 x) (liftX b.2 x) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 x) (liftX b.2 x) := by
  intro a ha b hb
  obtain ⟨-, hR', hC⟩ := cewr_call hnd hE s t hR hP a ha b hb
  exact ⟨cewxc_reads hR' x hC.D.fpu, cewxc_affects hR' x hC.D.fpu⟩

end

end Fl4Proofs.P4
