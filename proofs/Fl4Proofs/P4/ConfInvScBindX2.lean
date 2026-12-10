/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `schedContextBindTcb` in two runs** (A64 `ConfInvTcbBind`, bind half): set both links,
the sporadic refill test (a no-op), `schedContextResume` (a no-op), then enqueue and reschedule when the thread is schedulable.
Premises, single-state, all [S] (`ScbPreX`): the thread has no context; the context is not sporadic, has refills, and its head refill is ready
and sufficient (so nothing is postponed); no `switchThread` is pending. Thread and context are readable. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScX1
import Fl4Proofs.P4.ConfSchedChkX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem ifActive_nopDX {σ : State DetExt} {scp : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicActiveCurScTestRefillUnblockCheck (Z := DetExt) (some scp) σ = ({((), σ)}, False) := by
  unfold ifSporadicActiveCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getSc hk), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun h => by simp [hs] at h)]
  rfl

/-- The state after the two reference writes of `schedContextBindTcb scp t`. -/
def scbMidX (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  updK (updK σ t (.tcb (tcbSchedContextUpdate (fun _ => some scp) x))) scp (.schedContext (scTcbUpdate (fun _ => some t) c) n)

/-- The state after `schedContextBindTcb scp t` (with `RefillOk`, `schedContextResume` is a no-op). -/
def scbStepX (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  if schedulable t (scbMidX σ scp t c n x) = true then
    schedUpd (rqMap (scbMidX σ scp t c n x) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)) .chooseNewThread
  else scbMidX σ scp t c n x

theorem bindMid_ktX {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hne : scp ≠ t) :
    (scbMidX σ scp t c n x).kheap t = some (.tcb (tcbSchedContextUpdate (fun _ => some scp) x)) := by
  unfold scbMidX
  rw [updK_kheap, Function.update_of_ne hne.symm, updK_kheap]
  simp

theorem bindMid_kscX (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) :
    (scbMidX σ scp t c n x).kheap scp = some (.schedContext (scTcbUpdate (fun _ => some t) c) n) := by
  unfold scbMidX
  simp

theorem schedulable_bindX {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hne : scp ≠ t) :
    schedulable t (scbMidX σ scp t c n x) = true ↔ (runnable x.tcbState = true ∧ scActive c = true ∧ t ∉ σ.releaseQueue) := by
  have k := bindMid_ktX (σ := σ) (c := c) (n := n) (x := x) hne
  have s := bindMid_kscX σ scp t c n x
  have e : (scbMidX σ scp t c n x).releaseQueue = σ.releaseQueue := rfl
  have a : scActive (scTcbUpdate (fun _ => some t) c) = scActive c := rfl
  simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4Spec.tcbOf, Fl4Spec.scOf, k, s, e, a, tcbSchedContextUpdate]

/-- The precondition of the bind of `t` to the context `scp`. -/
def ScbPreX (scp t : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x c n, σ.kheap t = some (.tcb x) ∧ σ.kheap scp = some (.schedContext c n) ∧ x.tcbSchedContext = none ∧ c.scSporadic = false ∧ c.scRefills ≠ [] ∧
    refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true ∧ (∀ p, σ.schedulerAction ≠ .switchThread p)

theorem scbRest_eqX {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hxs : x.tcbSchedContext = none) (hst : scp ≠ t) (hspor : c.scSporadic = false) (hne : c.scRefills ≠ [])
    (hr1 : refillReady σ.curTime (refillHd c) = true) (hr2 : refillSufficient 0 (refillHd c) = true) (hq : ∀ p, σ.schedulerAction ≠ .switchThread p) :
    (do ifSporadicActiveCurScTestRefillUnblockCheck (some scp)
        schedContextResume scp
        let sched ← NonDet.gets (schedulable t)
        NonDet.when sched <| do
          tcbSchedAction tcbSchedEnqueue t
          rescheduleRequired : SMonad DetExt Unit) (scbMidX σ scp t c n x) = ({((), scbStepX σ scp t c n x)}, False) := by
  have s2 := bindMid_kscX σ scp t c n x
  have k2 := bindMid_ktX (σ := σ) (c := c) (n := n) (x := x) hst
  have hne' : (scTcbUpdate (fun _ => some t) c).scRefills ≠ [] := hne
  have hsp' : (scTcbUpdate (fun _ => some t) c).scSporadic = false := hspor
  rw [nd_bind_one (ifActive_nopDX s2 hsp')]
  have rd : (getScRefillReady scp : SMonad DetExt Bool) (scbMidX σ scp t c n x) = ({(true, scbMidX σ scp t c n x)}, False) := by
    have h : readScRefillReady scp (scbMidX σ scp t c n x) = some true := by
      have h1 : refillReady (scbMidX σ scp t c n x).curTime (refillHd (scTcbUpdate (fun _ => some t) c)) = true := hr1
      unfold readScRefillReady
      simp [bind, ReaderT.bind, readRefillHead_eq s2, Lookup.asks, Lookup.oreturn, Lookup.oassert, hne']
      exact h1
    show (NonDet.assertOpt (readScRefillReady scp (scbMidX σ scp t c n x)) : SMonad DetExt Bool) _ = _
    rw [h]; rfl
  have su : (getScRefillSufficient scp 0 : SMonad DetExt Bool) (scbMidX σ scp t c n x) = ({(true, scbMidX σ scp t c n x)}, False) := by
    have h : readScRefillSufficient scp 0 (scbMidX σ scp t c n x) = some true := by
      have h2 : refillSufficient 0 (refillHd (scTcbUpdate (fun _ => some t) c)) = true := hr2
      unfold readScRefillSufficient
      simp [bind, ReaderT.bind, readRefillHead_eq s2, Lookup.oreturn, Lookup.oassert, hne']
      exact h2
    show (NonDet.assertOpt (readScRefillSufficient scp 0 (scbMidX σ scp t c n x)) : SMonad DetExt Bool) _ = _
    rw [h]; rfl
  have hres : (schedContextResume scp : SMonad DetExt Unit) (scbMidX σ scp t c n x) = ({((), scbMidX σ scp t c n x)}, False) := by
    unfold schedContextResume
    rw [nd_bind_one (xsc_getSc s2)]
    rw [nd_bind_one (show (NonDet.assertOpt (scTcbUpdate (fun _ => some t) c).scTcb : SMonad DetExt ObjRef) (scbMidX σ scp t c n x) =
      ({(t, scbMidX σ scp t c n x)}, False) from rfl)]
    rw [nd_gets_bind]
    unfold NonDet.when
    by_cases hS : schedulable t (scbMidX σ scp t c n x) = true
    · rw [if_pos hS, nd_bind_one (threadGet_eq _ k2), nd_bind_one rd, nd_bind_one su, if_neg (fun h => h.2.2 ⟨rfl, rfl⟩)]
      rfl
    · rw [if_neg hS]
      rfl
  rw [nd_bind_one hres, nd_gets_bind]
  unfold NonDet.when scbStepX
  by_cases hS : schedulable t (scbMidX σ scp t c n x) = true
  · rw [if_pos hS, if_pos hS]
    rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedEnqueue (show (scbMidX σ scp t c n x).kheap t = some (.tcb (tcbSchedContextUpdate (fun _ => some scp) x)) from k2))]
    have rr : ∀ τ : State DetExt, (∀ p, τ.schedulerAction ≠ .switchThread p) →
        (rescheduleRequired : SMonad DetExt Unit) τ = ({((), schedUpd τ .chooseNewThread)}, False) := fun τ h => by
      unfold rescheduleRequired
      rw [nd_gets_bind]
      cases ha : τ.schedulerAction with
      | switchThread p => exact absurd ha (h p)
      | _ => rfl
    exact rr _ (fun p => hq p)
  · rw [if_neg hS, if_neg hS]
    rfl

theorem schedContextBindTcb_eqX {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hsc : σ.kheap scp = some (.schedContext c n)) (hxs : x.tcbSchedContext = none) (hspor : c.scSporadic = false)
    (hne : c.scRefills ≠ []) (hr1 : refillReady σ.curTime (refillHd c) = true) (hr2 : refillSufficient 0 (refillHd c) = true) (hq : ∀ p, σ.schedulerAction ≠ .switchThread p) :
    schedContextBindTcb (Z := DetExt) scp t σ = ({((), scbStepX σ scp t c n x)}, False) := by
  have hst : scp ≠ t := fun e => by rw [e, hk] at hsc; cases hsc
  unfold schedContextBindTcb
  rw [nd_bind_one (threadSet_eq _ hk)]
  have k1 : (updK σ t (.tcb (tcbSchedContextUpdate (fun _ => some scp) x))).kheap scp = some (.schedContext c n) := by
    rw [updK_kheap, Function.update_of_ne hst]; exact hsc
  rw [nd_bind_one (xsc_updSc _ k1)]
  exact scbRest_eqX hxs hst hspor hne hr1 hr2 hq

theorem bindMid_equivX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {scp tt : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} :
    ReadsEquivX aag (scbMidX s scp tt c n x) (scbMidX t scp tt c n x) ∧ AffectsEquivX aag l (scbMidX s scp tt c n x) (scbMidX t scp tt c n x) := by
  have w1 := xcb_reads_write hI (p := tt) (ko := .tcb (tcbSchedContextUpdate (fun _ => some scp) x))
    (ko' := .tcb (tcbSchedContextUpdate (fun _ => some scp) x)) trivial trivial (fun _ => rfl)
  have v1 := xcb_affects_write hA (p := tt) (ko := .tcb (tcbSchedContextUpdate (fun _ => some scp) x))
    (ko' := .tcb (tcbSchedContextUpdate (fun _ => some scp) x)) trivial trivial (fun _ => rfl)
  exact ⟨xcb_reads_write w1 (p := scp) (ko := .schedContext (scTcbUpdate (fun _ => some tt) c) n)
      (ko' := .schedContext (scTcbUpdate (fun _ => some tt) c) n) trivial trivial (fun _ => rfl),
    xcb_affects_write v1 (p := scp) (ko := .schedContext (scTcbUpdate (fun _ => some tt) c) n)
      (ko' := .schedContext (scTcbUpdate (fun _ => some tt) c) n) trivial trivial (fun _ => rfl)⟩

theorem schedContextBindTcb_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {scp tt : ObjRef} (hr : aag.canRead tt) (hsr : aag.canRead scp) (hps : ScbPreX scp tt s) (hpt : ScbPreX scp tt t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextBindTcb scp tt : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextBindTcb scp tt : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨xs, c, n, hk, hsc, hxs, hspor, hne, hr1, hr2, hq⟩ := hps
  obtain ⟨xt, c', m, hk', hsc', hxs', hspor', hne', hr1', hr2', hq'⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead scp ∨ aag.canAffect l scp)
  rw [hsc, hsc'] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have et := kheap_obsX hI hA (Or.inl hr : aag.canRead tt ∨ aag.canAffect l tt)
  rw [hk, hk'] at et
  obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj et)
  have hst : scp ≠ tt := fun e => by rw [e, hk] at hsc; cases hsc
  rw [schedContextBindTcb_eqX hk hsc hxs hspor hne hr1 hr2 hq] at hx
  rw [schedContextBindTcb_eqX hk' hsc' hxs hspor hne hr1' hr2' hq'] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  have mid := bindMid_equivX (scp := scp) (tt := tt) (c := c) (n := n) (x := xs) hI hA
  have hm : tt ∈ s.releaseQueue ↔ tt ∈ t.releaseQueue := by
    have key : ∀ m : List ObjRef, tt ∈ m ↔ tt ∈ m.filter (fun z => decide (SubjectReads aag.policy aag.subject (aag.objAbs z))) :=
      fun m => ⟨fun h => List.mem_filter.mpr ⟨h, decide_eq_true hr⟩, fun h => (List.mem_filter.mp h).1⟩
    rw [key s.releaseQueue, key t.releaseQueue, hI.releaseQueue]
  unfold scbStepX
  have iff : schedulable tt (scbMidX s scp tt c n xs) = true ↔ schedulable tt (scbMidX t scp tt c n xs) = true := by
    rw [schedulable_bindX hst, schedulable_bindX hst]
    exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr hm))
  by_cases hS : schedulable tt (scbMidX s scp tt c n xs) = true
  · rw [if_pos hS, if_pos (iff.1 hS)]
    have r := rqMap_equiv mid.1.sched mid.2 xs.tcbDomain xs.tcbPriority (tcbSchedEnqueue tt)
    refine ⟨SchedEqX.reads (r.1.actUpd .chooseNewThread .chooseNewThread _ _) mid.1.curThread rfl,
      r.2.actUpd .chooseNewThread .chooseNewThread _ _⟩
  · rw [if_neg hS, if_neg (fun h => hS (iff.2 h))]
    exact mid


end

end Fl4Proofs.P4
