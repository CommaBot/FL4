/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S3b: `invokeSchedContext`, the `yieldTo` arm** (`schedContextYieldTo`).

`ytRest` is the part after the yield-from completion: `schedContextResume`, the schedulable and priority tests, the ready-queue writes (or the yield link and the reschedule), then
`returnConsumed`; `ytRest_rr` is its two-run theorem and `invokeSchedContextYieldTo_rr` the arm when no yield-from is pending. `YtPre` is single-state: [P] the bound thread, its context and the current
thread are readable; [S] the current thread is not the bound one, `NoSwitch`, the head refill is ready and sufficient; `YtNone` [S]: no pending yield-from. No [J]/[W], no `∀ σ` hook.
-/
import Fl4ProofsA64.P4.ConfInvScUnbind
import Fl4ProofsA64.P4.ConfInvSetDomain

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
variable {L : Type}

/-- The branch of `schedContextYieldTo` after `schedContextResume`, answering `returnNow`. -/
def ytIn (sc : ObjRef) : SMonad DetExt Bool := do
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

def ytRest (sc : ObjRef) : SMonad DetExt (List Data) := do
  schedContextResume sc
  let returnNow ← ytIn sc
  if returnNow then returnConsumed sc else return []

/-- The state after the yield link, the three queue writes and the reschedule. -/
def ytStep (σ : State DetExt) (sc t ct : ObjRef) (c : SchedContext) (m : Nat) (x xc : Tcb) : State DetExt :=
  schedUpd (rqMap (rqMap (rqMap (updK (updK σ ct (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
    (.schedContext (scYieldFromUpdate (fun _ => some ct) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t))
    xc.tcbDomain xc.tcbPriority (tcbSchedEnqueue ct)) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)) .chooseNewThread

/-- The state of the short branch (`prios < ctPrios`). -/
def ytShort (σ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt :=
  rqMap (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)

/-- The result of `ytIn`. -/
def ytInOut (σ : State DetExt) (sc t ct : ObjRef) (c : SchedContext) (m : Nat) (x xc : Tcb) : Bool × State DetExt :=
  if schedulable t σ = true then
    (if x.tcbPriority < xc.tcbPriority then (true, ytShort σ t x) else (false, ytStep σ sc t ct c m x xc))
  else (true, σ)

theorem ytResume_nop {σ : State DetExt} {sc t : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hct : c.scTcb = some t) (hk : σ.kheap t = some (.tcb x)) (hne : c.scRefills ≠ [])
    (h1 : refillReady σ.curTime (refillHd c) = true) (h2 : refillSufficient 0 (refillHd c) = true) :
    schedContextResume (Z := DetExt) sc σ = ({((), σ)}, False) := by
  unfold schedContextResume
  rw [nd_bind_one (getSchedContext_eq' hs), nd_bind_one (show NonDet.assertOpt c.scTcb σ = ({(t, σ)}, False) by rw [hct]; rfl),
    nd_gets_bind]
  unfold NonDet.when
  by_cases hS : schedulable t σ = true
  · rw [if_pos hS, nd_bind_one (threadGet_eq _ hk), nd_bind_one (getScRefillReady_eqD hs hne),
      nd_bind_one (getScRefillSufficient_eqD hs hne 0)]
    split
    · rename_i h; exact (h.2.2 ⟨h1, h2⟩).elim
    · exact np _
  · rw [if_neg hS]
    exact np _

theorem ytIn_eq {σ : State DetExt} {sc t ct : ObjRef} {c : SchedContext} {m : Nat} {x xc : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hct : c.scTcb = some t) (hk : σ.kheap t = some (.tcb x)) (hkc : σ.kheap σ.curThread = some (.tcb xc)) (hcur : σ.curThread = ct)
    (hne : ct ≠ t) (hq : NoSwitch σ) :
    ytIn sc σ = ({((ytInOut σ sc t ct c m x xc).1, (ytInOut σ sc t ct c m x xc).2)}, False) := by
  subst hcur
  have hst : sc ≠ t := fun e => by rw [e, hk] at hs; cases hs
  have hsc : sc ≠ σ.curThread := fun e => by rw [e, hkc] at hs; cases hs
  unfold ytIn
  rw [nd_bind_one (show getScObjRef (Z := DetExt) SchedContext.scTcb sc σ = ({(c.scTcb, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (getSchedContext_eq' hs)]; rfl), hct]
  rw [nd_bind_one (show NonDet.assertOpt (some t) σ = ({(t, σ)}, False) from rfl), nd_gets_bind]
  unfold ytInOut
  by_cases hS : schedulable t σ = true
  · rw [if_pos hS, if_pos hS, nd_gets_bind, nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hkc)]
    by_cases hp : x.tcbPriority < xc.tcbPriority
    · rw [if_pos hp, if_pos hp, nd_bind_one (tcbSchedAction_eq _ hk),
        nd_bind_one (tcbSchedAction_eq _ (show (rqMap σ _ _ _).kheap t = some (.tcb x) from hk))]
      rfl
    · rw [if_neg hp, if_neg hp, nd_bind_one (threadSet_eq _ hkc)]
      have k1 : (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))).kheap sc = some (.schedContext c m) := by
        rw [updK_kheap, Function.update_of_ne hsc]; exact hs
      rw [nd_bind_one (updateSchedContext_eq _ k1)]
      have k2 : (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)).kheap t = some (.tcb x) := by
        rw [updK_kheap, Function.update_of_ne hst.symm, updK_kheap, Function.update_of_ne hne.symm]; exact hk
      rw [nd_bind_one (tcbSchedAction_eq _ k2)]
      have k3 : (rqMap (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t)).kheap
          σ.curThread = some (.tcb (tcbYieldToUpdate (fun _ => some sc) xc)) := by
        show (updK (updK σ σ.curThread _) sc _).kheap σ.curThread = _
        rw [updK_kheap, Function.update_of_ne hsc.symm, updK_kheap, Function.update_self]
      rw [nd_bind_one (tcbSchedAction_eq _ k3)]
      have k4 : (rqMap (rqMap (updK (updK σ σ.curThread (.tcb (tcbYieldToUpdate (fun _ => some sc) xc))) sc
          (.schedContext (scYieldFromUpdate (fun _ => some σ.curThread) c) m)) x.tcbDomain x.tcbPriority (tcbSchedDequeue t))
          (tcbYieldToUpdate (fun _ => some sc) xc).tcbDomain (tcbYieldToUpdate (fun _ => some sc) xc).tcbPriority
          (tcbSchedEnqueue σ.curThread)).kheap t = some (.tcb x) := k2
      rw [nd_bind_one (tcbSchedAction_eq _ k4)]
      refine (nd_bind_one (rescheduleRequired_eq ?_) _).trans ?_
      · exact fun p => hq p
      · rfl
  · rw [if_neg hS, if_neg hS]
    rfl

/-! ### Two runs -/
def YtPre (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m t x xc, σ.kheap sc = some (.schedContext c m) ∧ c.scTcb = some t ∧ σ.kheap t = some (.tcb x) ∧ σ.kheap σ.curThread = some (.tcb xc) ∧
    aag.canRead t ∧ (∀ p, x.tcbSchedContext = some p → aag.canRead p) ∧ aag.canRead σ.curThread ∧ σ.curThread ≠ t ∧ NoSwitch σ ∧
    c.scRefills ≠ [] ∧ refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true
theorem ytInOut_kheap {σ : State DetExt} {sc t ct : ObjRef} {c : SchedContext} {m : Nat} {x xc : Tcb}
    (h : (ytInOut σ sc t ct c m x xc).1 = true) : (ytInOut σ sc t ct c m x xc).2.kheap = σ.kheap := by
  unfold ytInOut at h ⊢
  split_ifs at h ⊢ <;> rfl
theorem ytRest_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtPre aag sc s) (hpt : YtPre aag sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((ytRest sc) s).1) (hy : y ∈ ((ytRest sc) t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, m, tp, xt, xc, hs, hct, hk, hkc, hr, hxr, -, hne, hq, hrf, h1, h2⟩ := hps
  obtain ⟨c', m', tp', xt', xc', hs', hct', hk', hkc', -, -, hrc, -, hq', -, h1', h2'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  simp only [hs, hs', Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl : tp = tp' := Option.some.inj (hct.symm.trans hct')
  obtain rfl := tcb_same hI hA hr hk hk'
  have ec : s.curThread = t.curThread := hI.curThread
  rw [← ec] at hkc' hrc
  obtain rfl := tcb_same hI hA hrc hkc hkc'
  unfold ytRest at hx hy
  rw [nd_bind_one (ytResume_nop hs hct hk hrf h1 h2), nd_bind_one (ytIn_eq hs hct hk hkc rfl hne hq)] at hx
  rw [nd_bind_one (ytResume_nop hs' hct hk' hrf h1' h2'), nd_bind_one (ytIn_eq hs' hct hk' (by rw [← ec]; exact hkc') ec.symm hne hq')] at hy
  have hsch := schedulable_agree hI hA hr hk hk' hxr
  have E : (ytInOut s sc tp s.curThread c m xt xc).1 = (ytInOut t sc tp s.curThread c m xt xc).1 ∧
      ReadsEquiv aag (ytInOut s sc tp s.curThread c m xt xc).2 (ytInOut t sc tp s.curThread c m xt xc).2 ∧
      AffectsEquiv aag l (ytInOut s sc tp s.curThread c m xt xc).2 (ytInOut t sc tp s.curThread c m xt xc).2 := by
    unfold ytInOut
    rw [← hsch]
    split_ifs
    · have r1 := rqMap_equiv hI hA xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)
      exact ⟨rfl, rqMap_equiv r1.1 r1.2 xt.tcbDomain xt.tcbPriority (tcbSchedEnqueue tp)⟩
    · have w1 := write2_equiv hI hA s.curThread (NonArch.tcb (tcbYieldToUpdate (fun _ => some sc) xc))
        (NonArch.tcb (tcbYieldToUpdate (fun _ => some sc) xc)) fun _ => rfl
      have w2 := write2_equiv w1.1 w1.2 sc (NonArch.schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m)
        (NonArch.schedContext (scYieldFromUpdate (fun _ => some s.curThread) c) m) fun _ => rfl
      have r1 := rqMap_equiv w2.1 w2.2 xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)
      have r2 := rqMap_equiv r1.1 r1.2 xc.tcbDomain xc.tcbPriority (tcbSchedEnqueue s.curThread)
      have r3 := rqMap_equiv r2.1 r2.2 xt.tcbDomain xt.tcbPriority (tcbSchedEnqueue tp)
      exact ⟨rfl, r3.1.schedUpd_same _, r3.2.schedUpd_any _ _⟩
    · exact ⟨rfl, hI, hA⟩
  rw [← E.1] at hy
  by_cases hb : (ytInOut s sc tp s.curThread c m xt xc).1 = true
  · rw [if_pos hb] at hx hy
    exact returnConsumed_rr aag l E.2.1 E.2.2 hsr ⟨c, m, by rw [ytInOut_kheap hb]; exact hs⟩ ⟨c, m, by rw [ytInOut_kheap (E.1 ▸ hb)]; exact hs'⟩ hx hy
  · rw [if_neg hb] at hx hy
    obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨rfl, E.2⟩
def YtNone (sc : ObjRef) (σ : State DetExt) : Prop := ∀ c m, σ.kheap sc = some (.schedContext c m) → c.scYieldFrom = none

theorem yieldTo_none_eq {σ : State DetExt} {sc : ObjRef} (hp : ∃ c m, σ.kheap sc = some (.schedContext c m)) (hn : YtNone sc σ) :
    invokeSchedContext (Z := DetExt) (.invokeSchedContextYieldTo sc) σ = ytRest sc σ := by
  obtain ⟨c, m, hs⟩ := hp
  show schedContextYieldTo (Z := DetExt) sc σ = _
  unfold schedContextYieldTo
  rw [nd_bind_one (show getScObjRef (Z := DetExt) SchedContext.scYieldFrom sc σ = ({(c.scYieldFrom, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (getSchedContext_eq' hs)]; rfl), hn c m hs]
  unfold NonDet.when
  rw [if_neg (fun h => h rfl), nd_bind_one (np σ)]
  rfl
/-- **`invokeSchedContext` respects the equivalence, `yieldTo` arm without a pending yield-from.** -/
theorem invokeSchedContextYieldTo_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtPre aag sc s) (hpt : YtPre aag sc t) (hns : YtNone sc s) (hnt : YtNone sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ex : ∀ σ : State DetExt, YtPre aag sc σ → ∃ c m, σ.kheap sc = some (.schedContext c m) := fun σ ⟨c, m, _, _, _, h, _⟩ => ⟨c, m, h⟩
  rw [yieldTo_none_eq (ex s hps) hns] at hx
  rw [yieldTo_none_eq (ex t hpt) hnt] at hy
  exact ytRest_rr aag l hI hA hsr hps hpt hx hy

end

end Fl4ProofsA64.P4
