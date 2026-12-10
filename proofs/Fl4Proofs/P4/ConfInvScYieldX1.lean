/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `invokeSchedContext`, the `yieldTo` arm without a pending yield-from** (A64
`ConfInvScYield`). Premises, single-state, all [S]: `YtPreX` (the bound thread, its context and the current thread are readable; the current
thread is not the bound one; no `switchThread` is pending; the head refill is ready and sufficient), `YtNoneX` (no pending yield-from).
No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScX1
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfTopTimeX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The branch of `schedContextYieldTo` after `schedContextResume`, answering `returnNow`. -/
def ytInX (sc : ObjRef) : SMonad DetExt Bool := do
  let scTcbOpt ← getScObjRef SchedContext.scTcb sc
  let tcbPtr ← NonDet.assertOpt scTcbOpt
  let schedulable ← NonDet.gets (schedulable tcbPtr)
  if schedulable then do
    let ctPtr ← NonDet.gets fun s : State DetExt => s.curThread
    let prios ← threadGet Tcb.tcbPriority tcbPtr
    let ctPrios ← threadGet Tcb.tcbPriority ctPtr
    if prios < ctPrios
    then do
      tcbSchedAction tcbSchedDequeue tcbPtr
      tcbSchedAction tcbSchedEnqueue tcbPtr
      pure true
    else do
      setTcbObjRef tcbYieldToUpdate ctPtr (some sc)
      setScObjRef scYieldFromUpdate sc (some ctPtr)
      tcbSchedAction tcbSchedDequeue tcbPtr
      tcbSchedAction tcbSchedEnqueue ctPtr
      tcbSchedAction tcbSchedEnqueue tcbPtr
      rescheduleRequired
      pure false
  else pure true

def ytRestX (sc : ObjRef) : SMonad DetExt (List Data) := do
  schedContextResume sc
  let returnNow ← ytInX sc
  if returnNow then returnConsumed sc else return []

/-- The state after the yield link, the three queue writes and the reschedule. -/
def ytStepX (σ : State DetExt) (sc t ct : ObjRef) (c : SchedContext) (m : Nat) (x xc : Tcb) : State DetExt :=
  schedUpd (rqMap (rqMap (rqMap (updK (updK σ ct (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
    (.schedContext (scYieldFromUpdate (fun _ => some ct) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t))
    xc.tcbDomain xc.tcbPriority (tcbSchedEnqueue ct)) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)) .chooseNewThread

/-- The state of the short branch (`prios < ctPrios`). -/
def ytShortX (σ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt :=
  rqMap (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)

/-- The result of `ytInX`. -/
def ytInOutX (σ : State DetExt) (sc t ct : ObjRef) (c : SchedContext) (m : Nat) (x xc : Tcb) : Bool × State DetExt :=
  if schedulable t σ = true then
    (if x.tcbPriority < xc.tcbPriority then (true, ytShortX σ t x) else (false, ytStepX σ sc t ct c m x xc))
  else (true, σ)

theorem ytResume_nopX {σ : State DetExt} {sc t : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hct : c.scTcb = some t) (hk : σ.kheap t = some (.tcb x)) (hne : c.scRefills ≠ [])
    (h1 : refillReady σ.curTime (refillHd c) = true) (h2 : refillSufficient 0 (refillHd c) = true) :
    (schedContextResume sc : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  have rd : (getScRefillReady sc : SMonad DetExt Bool) σ = ({(true, σ)}, False) := by
    have h : readScRefillReady sc σ = some true := by
      unfold readScRefillReady
      simp [bind, ReaderT.bind, readRefillHead_eq hs, Lookup.asks, Lookup.oreturn, Lookup.oassert, hne]
      exact h1
    show (NonDet.assertOpt (readScRefillReady sc σ) : SMonad DetExt Bool) σ = _
    rw [h]; rfl
  have su : (getScRefillSufficient sc 0 : SMonad DetExt Bool) σ = ({(true, σ)}, False) := by
    have h : readScRefillSufficient sc 0 σ = some true := by
      unfold readScRefillSufficient
      simp [bind, ReaderT.bind, readRefillHead_eq hs, Lookup.oreturn, Lookup.oassert, hne]
      exact h2
    show (NonDet.assertOpt (readScRefillSufficient sc 0 σ) : SMonad DetExt Bool) σ = _
    rw [h]; rfl
  unfold schedContextResume
  rw [nd_bind_one (xsc_getSc hs),
    nd_bind_one (show (NonDet.assertOpt c.scTcb : SMonad DetExt ObjRef) σ = ({(t, σ)}, False) by rw [hct]; rfl), nd_gets_bind]
  unfold NonDet.when
  by_cases hS : schedulable t σ = true
  · rw [if_pos hS, nd_bind_one (threadGet_eq _ hk), nd_bind_one rd, nd_bind_one su, if_neg (fun h => h.2.2 ⟨rfl, rfl⟩)]
    rfl
  · rw [if_neg hS]
    rfl

theorem ytIn_eqX {σ : State DetExt} {sc t ct : ObjRef} {c : SchedContext} {m : Nat} {x xc : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hct : c.scTcb = some t) (hk : σ.kheap t = some (.tcb x)) (hkc : σ.kheap σ.curThread = some (.tcb xc)) (hcur : σ.curThread = ct)
    (hne : ct ≠ t) (hq : (∀ p, σ.schedulerAction ≠ .switchThread p)) :
    (ytInX sc : SMonad DetExt Bool) σ = ({((ytInOutX σ sc t ct c m x xc).1, (ytInOutX σ sc t ct c m x xc).2)}, False) := by
  subst hcur
  have hst : sc ≠ t := fun e => by rw [e, hk] at hs; cases hs
  have hsc : sc ≠ σ.curThread := fun e => by rw [e, hkc] at hs; cases hs
  unfold ytInX
  rw [nd_bind_one (show (getScObjRef SchedContext.scTcb sc : SMonad DetExt (Option ObjRef)) σ = ({(c.scTcb, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (xsc_getSc hs)]; rfl), hct]
  rw [nd_bind_one (show (NonDet.assertOpt (some t) : SMonad DetExt ObjRef) σ = ({(t, σ)}, False) from rfl), nd_gets_bind]
  unfold ytInOutX
  by_cases hS : schedulable t σ = true
  · rw [if_pos hS, if_pos hS, nd_gets_bind, nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hkc)]
    by_cases hp : x.tcbPriority < xc.tcbPriority
    · rw [if_pos hp, if_pos hp, nd_bind_one (tcbSchedAction_eqZ tcbSchedDequeue hk),
        nd_bind_one (tcbSchedAction_eqZ tcbSchedEnqueue (show (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).kheap t = some (.tcb x) from hk))]
      rfl
    · rw [if_neg hp, if_neg hp, nd_bind_one (threadSet_eq _ hkc)]
      have k1 : (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))).kheap sc = some (.schedContext c m) := by
        rw [updK_kheap, Function.update_of_ne hsc]; exact hs
      rw [nd_bind_one (xsc_updSc _ k1)]
      have k2 : (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)).kheap t = some (.tcb x) := by
        rw [updK_kheap, Function.update_of_ne hst.symm, updK_kheap, Function.update_of_ne hne.symm]; exact hk
      rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedDequeue k2)]
      have k3 : (rqMap (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).kheap
          σ.curThread = some (.tcb (tcbYieldToUpdate (fun _ => some sc) xc)) := by
        show (updK (updK σ σ.curThread _) sc _).kheap σ.curThread = _
        rw [updK_kheap, Function.update_of_ne hsc.symm, updK_kheap, Function.update_self]
      rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedEnqueue k3)]
      have k4 : (rqMap (rqMap (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t))
          (tcbYieldToUpdate (fun _ => some sc) xc).tcbDomain (tcbYieldToUpdate (fun _ => some sc) xc).tcbPriority
          (tcbSchedEnqueue σ.curThread)).kheap t = some (.tcb x) := k2
      rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedEnqueue k4)]
      have rr : ∀ τ : State DetExt, (∀ p, τ.schedulerAction ≠ .switchThread p) →
          (rescheduleRequired : SMonad DetExt Unit) τ = ({((), schedUpd τ .chooseNewThread)}, False) := fun τ h => by
        unfold rescheduleRequired
        rw [nd_gets_bind]
        cases ha : τ.schedulerAction with
        | switchThread p => exact absurd ha (h p)
        | _ => rfl
      refine (nd_bind_one (rr _ ?_) _).trans ?_
      · exact fun p => hq p
      · rfl
  · rw [if_neg hS, if_neg hS]
    rfl

/-! ### Two runs -/
def YtPreX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m t x xc, σ.kheap sc = some (.schedContext c m) ∧ c.scTcb = some t ∧ σ.kheap t = some (.tcb x) ∧ σ.kheap σ.curThread = some (.tcb xc) ∧
    aag.canRead t ∧ (∀ p, x.tcbSchedContext = some p → aag.canRead p) ∧ aag.canRead σ.curThread ∧ σ.curThread ≠ t ∧ (∀ p, σ.schedulerAction ≠ .switchThread p) ∧
    c.scRefills ≠ [] ∧ refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true
theorem ytInOut_kheapX {σ : State DetExt} {sc t ct : ObjRef} {c : SchedContext} {m : Nat} {x xc : Tcb}
    (h : (ytInOutX σ sc t ct c m x xc).1 = true) : (ytInOutX σ sc t ct c m x xc).2.kheap = σ.kheap := by
  unfold ytInOutX at h ⊢
  split_ifs at h ⊢ <;> rfl
theorem ytRest_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtPreX aag sc s) (hpt : YtPreX aag sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((ytRestX sc) s).1) (hy : y ∈ ((ytRestX sc) t).1) : x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, tp, xt, xc, hs, hct, hk, hkc, hr, hxr, -, hne, hq, hrf, h1, h2⟩ := hps
  obtain ⟨c', m', tp', xt', xc', hs', hct', hk', hkc', -, -, hrc, -, hq', -, h1', h2'⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  simp only [hs, hs', Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl : tp = tp' := Option.some.inj (hct.symm.trans hct')
  have et := kheap_obsX hI hA (Or.inl hr : aag.canRead tp ∨ aag.canAffect l tp)
  rw [hk, hk'] at et
  obtain rfl : xt = xt' := KernelObject.tcb.inj (Option.some.inj et)
  have ec : s.curThread = t.curThread := hI.curThread
  rw [← ec] at hkc' hrc
  have et2 := kheap_obsX hI hA (Or.inl hrc : aag.canRead s.curThread ∨ aag.canAffect l s.curThread)
  rw [hkc, hkc'] at et2
  obtain rfl : xc = xc' := KernelObject.tcb.inj (Option.some.inj et2)
  unfold ytRestX at hx hy
  rw [nd_bind_one (ytResume_nopX hs hct hk hrf h1 h2), nd_bind_one (ytIn_eqX hs hct hk hkc rfl hne hq)] at hx
  rw [nd_bind_one (ytResume_nopX hs' hct hk' hrf h1' h2'), nd_bind_one (ytIn_eqX hs' hct hk' (by rw [← ec]; exact hkc') ec.symm hne hq')] at hy
  have hsch : schedulable tp s = schedulable tp t := schedulable_agreeX hI hr (fun y p hy hp => by
    have e : y = xt := KernelObject.tcb.inj (Option.some.inj (hy.symm.trans hk))
    exact hxr p (e ▸ hp))
  have E : (ytInOutX s sc tp s.curThread c m xt xc).1 = (ytInOutX t sc tp s.curThread c m xt xc).1 ∧
      ReadsEquivX aag (ytInOutX s sc tp s.curThread c m xt xc).2 (ytInOutX t sc tp s.curThread c m xt xc).2 ∧
      AffectsEquivX aag l (ytInOutX s sc tp s.curThread c m xt xc).2 (ytInOutX t sc tp s.curThread c m xt xc).2 := by
    unfold ytInOutX
    rw [← hsch]
    split_ifs
    · obtain ⟨a1, b1⟩ := rqMap_readsX hI hA xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)
      exact ⟨rfl, rqMap_readsX a1 b1 xt.tcbDomain xt.tcbPriority (tcbSchedEnqueue tp)⟩
    · have w1 := xcb_reads_write hI (p := s.curThread) (ko := .tcb (tcbYieldToUpdate (fun _ => some sc) xc))
        (ko' := .tcb (tcbYieldToUpdate (fun _ => some sc) xc)) trivial trivial (fun _ => rfl)
      have v1 := xcb_affects_write hA (p := s.curThread) (ko := .tcb (tcbYieldToUpdate (fun _ => some sc) xc))
        (ko' := .tcb (tcbYieldToUpdate (fun _ => some sc) xc)) trivial trivial (fun _ => rfl)
      have w2 := xcb_reads_write w1 (p := sc) (ko := .schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m)
        (ko' := .schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m) trivial trivial (fun _ => rfl)
      have v2 := xcb_affects_write v1 (p := sc) (ko := .schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m)
        (ko' := .schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m) trivial trivial (fun _ => rfl)
      obtain ⟨a1, b1⟩ := rqMap_readsX w2 v2 xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)
      obtain ⟨a2, b2⟩ := rqMap_readsX a1 b1 xc.tcbDomain xc.tcbPriority (tcbSchedEnqueue s.curThread)
      obtain ⟨a3, b3⟩ := rqMap_readsX a2 b2 xt.tcbDomain xt.tcbPriority (tcbSchedEnqueue tp)
      exact ⟨rfl, SchedEqX.reads (a3.sched.actUpd .chooseNewThread .chooseNewThread _ _) a3.curThread rfl,
        b3.actUpd .chooseNewThread .chooseNewThread _ _⟩
    · exact ⟨rfl, hI, hA⟩
  rw [← E.1] at hy
  by_cases hb : (ytInOutX s sc tp s.curThread c m xt xc).1 = true
  · rw [if_pos hb] at hx hy
    exact returnConsumed_rrX aag l E.2.1 E.2.2 hsr ⟨c, m, by rw [ytInOut_kheapX hb]; exact hs⟩ ⟨c, m, by rw [ytInOut_kheapX (E.1 ▸ hb)]; exact hs'⟩ hx hy
  · rw [if_neg hb] at hx hy
    obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨rfl, E.2⟩
def YtNoneX (sc : ObjRef) (σ : State DetExt) : Prop := ∀ c m, σ.kheap sc = some (.schedContext c m) → c.scYieldFrom = none

theorem yieldTo_none_eqX {σ : State DetExt} {sc : ObjRef} (hp : ∃ c m, σ.kheap sc = some (.schedContext c m)) (hn : YtNoneX sc σ) :
    (invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) σ = (ytRestX sc) σ := by
  obtain ⟨c, m, hs⟩ := hp
  show (schedContextYieldTo sc : SMonad DetExt (List Data)) σ = _
  unfold schedContextYieldTo
  rw [nd_bind_one (show (getScObjRef SchedContext.scYieldFrom sc : SMonad DetExt (Option ObjRef)) σ = ({(c.scYieldFrom, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (xsc_getSc hs)]; rfl), hn c m hs]
  unfold NonDet.when
  rw [if_neg (fun h => h rfl), nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) σ = ({((), σ)}, False) from rfl)]
  rfl
/-- **`invokeSchedContext` respects the equivalence, `yieldTo` arm without a pending yield-from.** -/
theorem invokeSchedContextYieldTo_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtPreX aag sc s) (hpt : YtPreX aag sc t) (hns : YtNoneX sc s) (hnt : YtNoneX sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have ex : ∀ σ : State DetExt, YtPreX aag sc σ → ∃ c m, σ.kheap sc = some (.schedContext c m) := fun σ ⟨c, m, _, _, _, h, _⟩ => ⟨c, m, h⟩
  rw [yieldTo_none_eqX (ex s hps) hns] at hx
  rw [yieldTo_none_eqX (ex t hpt) hnt] at hy
  exact ytRest_rrX aag l hI hA hsr hps hpt hx hy

end

end Fl4Proofs.P4
