/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: `invokeSchedControlConfigureFlags`, the prefix and the refill stage** (A64 `ConfInvScCtl`).
`cfgPreX` (release removal, ready-queue dequeue, `commitTime` when the context is current) and `cfgRefillX` (`refillNew` / `refillUpdate`) are the
first two stages of the spec; the resume / switch tail and the badge / sporadic writes are in `CtlX2`.
Premises, single-state: [S] `CfgPreX` (the context and its bound thread are readable). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScX1
import Fl4Proofs.P4.ConfSchedCommitX
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfTopBudgetX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

def cfgPreX (p : ObjRef) (sc : SchedContext) : SMonad DetExt Unit :=
  NonDet.when (sc.scTcb ≠ none) <| do
    let tcbPtr ← NonDet.assertOpt sc.scTcb
    tcbReleaseRemove tcbPtr
    tcbSchedAction tcbSchedDequeue tcbPtr
    let curSc ← NonDet.gets fun s : State DetExt => s.curSc
    NonDet.when (curSc = p) commitTime

def cfgRefillX (p : ObjRef) (sc : SchedContext) (budget period : Ticks) (mr : Nat) : SMonad DetExt Unit :=
  if period = budget
  then refillNew p MIN_REFILLS budget 0
  else do
    let active ← getScActive p
    if active ∧ sc.scTcb ≠ none
    then do
      let tcbPtr ← NonDet.assertOpt sc.scTcb
      let st ← getThreadState tcbPtr
      if runnable st
      then refillUpdate p period budget mr
      else refillNew p mr budget period
    else refillNew p mr budget period

/-! ### The context after each refill function -/
def tailFX (c : SchedContext) : SchedContext :=
  if c.scPeriod = 0 then { c with scRefills := c.scRefills ++ [{ rTime := (refillHd c).rTime, rAmount := 0 }] } else c

def newFX (c : SchedContext) (ct : Time) (mr : Nat) (b per : Ticks) : SchedContext :=
  tailFX { c with scPeriod := per, scBudget := b, scRefillMax := mr, scRefills := [{ rTime := ct, rAmount := b }] }

def hdFX (c : SchedContext) (ct : Time) : Refill := if refillReady ct (refillHd c) then { refillHd c with rTime := ct } else refillHd c

def updRFX (c : SchedContext) (ct : Time) (mr : Nat) (b per : Ticks) : SchedContext :=
  if b ≤ (hdFX c ct).rAmount then tailFX { c with scRefillMax := mr, scPeriod := per, scBudget := b, scRefills := [{ hdFX c ct with rAmount := b }] }
  else { c with scRefillMax := mr, scPeriod := per, scBudget := b, scRefills := [hdFX c ct, { rTime := (hdFX c ct).rTime + per, rAmount := b - (hdFX c ct).rAmount }] }

theorem upd_scX (σ : State DetExt) (p : ObjRef) (c : SchedContext) (n : Nat) (f : SchedContext → SchedContext) :
    (updateSchedContext p f : SMonad DetExt Unit) (updK σ p (.schedContext c n)) = ({((), updK σ p (.schedContext (f c) n))}, False) := by
  rw [xsc_updSc f (updK_self_sc σ p c n), updK_updK_sc]

theorem tail_eqX (σ : State DetExt) (p : ObjRef) (c : SchedContext) (n : Nat) (hne : c.scRefills ≠ []) :
    (maybeAddEmptyTail p : SMonad DetExt Unit) (updK σ p (.schedContext c n)) = ({((), updK σ p (.schedContext (tailFX c) n))}, False) := by
  have hk := updK_self_sc σ p c n
  have hh : (getRefillHead p : SMonad DetExt Refill) (updK σ p (.schedContext c n)) = ({(refillHd c, updK σ p (.schedContext c n))}, False) := by
    show (NonDet.assertOpt (readRefillHead p _) : SMonad DetExt Refill) _ = _
    rw [readRefillHead_eq hk, if_neg hne]; rfl
  unfold maybeAddEmptyTail isRoundRobin tailFX
  rw [nd_bind_one (show ((getSchedContext p : SMonad DetExt SchedContext) >>= fun sc => pure (decide (sc.scPeriod = 0))) (updK σ p (.schedContext c n)) =
    ({(decide (c.scPeriod = 0), updK σ p (.schedContext c n))}, False) by rw [nd_bind_one (xsc_getSc hk)]; rfl)]
  unfold NonDet.when
  by_cases h : c.scPeriod = 0
  · rw [if_pos (decide_eq_true h), if_pos h, nd_bind_one hh, nd_pure_bind']
    exact upd_scX σ p c n _
  · rw [if_neg (by simpa using h), if_neg h]; rfl

theorem new_eqX {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hs : σ.kheap p = some (.schedContext c n)) (mr : Nat) (b per : Ticks) :
    (refillNew p mr b per : SMonad DetExt Unit) σ = ({((), updK σ p (.schedContext (newFX c σ.curTime mr b per) n))}, False) := by
  unfold refillNew
  rw [nd_gets_bind, nd_bind_one (xsc_updSc _ hs), nd_bind_one (upd_scX ..), nd_bind_one (upd_scX ..), nd_pure_bind', nd_bind_one (upd_scX ..)]
  exact tail_eqX σ p _ n (by simp [scRefillsUpdate])

theorem cfgUpdate_eqX {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hs : σ.kheap p = some (.schedContext c n)) (mr : Nat) (b per : Ticks) :
    (refillUpdate p per b mr : SMonad DetExt Unit) σ = ({((), updK σ p (.schedContext (updRFX c σ.curTime mr b per) n))}, False) := by
  unfold refillUpdate
  rw [nd_bind_one (xsc_updSc _ hs), nd_bind_one (upd_scX ..), nd_bind_one (upd_scX ..), nd_bind_one (upd_scX ..)]
  let c1 : SchedContext := { c with scRefillMax := mr, scPeriod := per, scBudget := b, scRefills := [refillHd c] }
  have c2 : ∀ r : Refill, ∀ d : SchedContext, d.scRefills = [r] → (getRefillHead p : SMonad DetExt Refill) (updK σ p (.schedContext d n)) = ({(r, updK σ p (.schedContext d n))}, False) :=
    fun r d hd => by
      show (NonDet.assertOpt (readRefillHead p _) : SMonad DetExt Refill) _ = _
      rw [readRefillHead_eq (updK_self_sc σ p d n), if_neg (by simp [hd])]; unfold refillHd; rw [hd]; rfl
  have hr : (NonDet.when (refillReady σ.curTime (refillHd c)) (do
        let curTime ← NonDet.gets fun s : State DetExt => s.curTime
        updateRefillHd p fun refill => { refill with rTime := curTime }) : SMonad DetExt Unit) (updK σ p (.schedContext c1 n)) =
      ({((), updK σ p (.schedContext { c1 with scRefills := [hdFX c σ.curTime] } n))}, False) := by
    unfold NonDet.when hdFX
    by_cases h : refillReady σ.curTime (refillHd c) = true
    · rw [if_pos h, if_pos h, nd_gets_bind]; exact upd_scX ..
    · rw [if_neg h, if_neg h]; rfl
  have rd : (getScRefillReady p : SMonad DetExt Bool) (updK σ p (.schedContext c1 n)) =
      ({(refillReady σ.curTime (refillHd c), updK σ p (.schedContext c1 n))}, False) := by
    have h : readScRefillReady p (updK σ p (.schedContext c1 n)) = some (refillReady σ.curTime (refillHd c)) := by
      have ne : c1.scRefills ≠ [] := by simp [c1]
      unfold readScRefillReady
      simp [bind, ReaderT.bind, readRefillHead_eq (updK_self_sc σ p c1 n), Lookup.asks, Lookup.oreturn, Lookup.oassert, ne]
      rfl
    show (NonDet.assertOpt (readScRefillReady p (updK σ p (.schedContext c1 n))) : SMonad DetExt Bool) _ = _
    rw [h]; rfl
  show (getScRefillReady p >>= _) (updK σ p (.schedContext c1 n)) = _
  rw [nd_bind_one rd]
  refine (nd_bind_one hr _).trans ?_
  rw [nd_bind_one (c2 (hdFX c σ.curTime) _ rfl)]
  unfold updRFX
  by_cases h : b ≤ (hdFX c σ.curTime).rAmount
  · rw [if_pos h, if_pos h]
    unfold updateRefillHd
    rw [nd_bind_one (upd_scX ..)]
    exact tail_eqX σ p _ n (by simp [scRefillsUpdate])
  · rw [if_neg h, if_neg h, nd_pure_bind', nd_pure_bind']
    exact upd_scX ..

def cfgScX (c : SchedContext) (ct : Time) (sc : SchedContext) (run : Bool) (b per : Ticks) (mr : Nat) : SchedContext :=
  if per = b then newFX c ct MIN_REFILLS b 0
  else if scActive c ∧ sc.scTcb ≠ none then (if run then updRFX c ct mr b per else newFX c ct mr b per) else newFX c ct mr b per

theorem cfgRefill_eqX {σ : State DetExt} {p : ObjRef} {c sc : SchedContext} {n : Nat} {run : Bool} (hs : σ.kheap p = some (.schedContext c n))
    (ht : ∀ tp, sc.scTcb = some tp → ∃ x, σ.kheap tp = some (.tcb x) ∧ runnable x.tcbState = run) (b per : Ticks) (mr : Nat) :
    (cfgRefillX p sc b per mr) σ = ({((), updK σ p (.schedContext (cfgScX c σ.curTime sc run b per mr) n))}, False) := by
  unfold cfgRefillX cfgScX
  by_cases h : per = b
  · rw [if_pos h, if_pos h]; exact new_eqX hs _ _ _
  have ga : (getScActive p : SMonad DetExt Bool) σ = ({(scActive c, σ)}, False) := by
    have e : readScActive p σ = some (scActive c) := by
      unfold readScActive readSchedContext readObject
      simp [Bind.bind, ReaderT.bind, Option.bind, hs, Lookup.oreturn]
    show (NonDet.assertOpt (readScActive p σ) : SMonad DetExt Bool) σ = _
    rw [e]; rfl
  rw [if_neg h, if_neg h, nd_bind_one ga]
  by_cases ha : scActive c = true ∧ sc.scTcb ≠ none
  · obtain ⟨tp, htp⟩ := Option.ne_none_iff_exists'.1 ha.2
    obtain ⟨x, hk, hr⟩ := ht tp htp
    rw [if_pos ha, if_pos ha, htp, nd_bind_one (show (NonDet.assertOpt (some tp) : SMonad DetExt ObjRef) σ = ({(tp, σ)}, False) from rfl)]
    unfold getThreadState
    rw [nd_bind_one (threadGet_eq _ hk), hr]
    cases run
    · exact new_eqX hs _ _ _
    · exact cfgUpdate_eqX hs _ _ _
  · rw [if_neg ha, if_neg ha]; exact new_eqX hs _ _ _

/-! ### Two runs -/
def CfgPreX (aag : PASX L) (p : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c n, σ.kheap p = some (.schedContext c n) ∧ ∀ tp, c.scTcb = some tp → aag.canRead tp ∧ ∃ x, σ.kheap tp = some (.tcb x)

theorem cfgPre_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef} (hpr : aag.canRead p)
    {c sc : SchedContext} {n : Nat} (hs : s.kheap p = some (.schedContext c n)) (ht : t.kheap p = some (.schedContext c n))
    (htp : ∀ tp, sc.scTcb = some tp → aag.canRead tp ∧ ∃ x, s.kheap tp = some (.tcb x))
    {x y : Unit × State DetExt} (hx : x ∈ (cfgPreX p sc s).1) (hy : y ∈ (cfgPreX p sc t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ (∃ c', x.2.kheap = Function.update s.kheap p (some (.schedContext c' n))) ∧
      ∃ c', y.2.kheap = Function.update t.kheap p (some (.schedContext c' n)) := by
  have self : ∀ σ : State DetExt, σ.kheap p = some (.schedContext c n) → σ.kheap = Function.update σ.kheap p (some (.schedContext c n)) :=
    fun σ h => by rw [← h, Function.update_eq_self]
  unfold cfgPreX NonDet.when at hx hy
  cases hc : sc.scTcb with
  | none =>
    rw [hc, if_neg (fun h => h rfl)] at hx hy
    obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hI, hA, ⟨c, self s hs⟩, ⟨c, self t ht⟩⟩
  | some tp =>
    obtain ⟨hr, xt, hk⟩ := htp tp hc
    have hk' : t.kheap tp = some (.tcb xt) := by rw [← kheap_obsX hI hA (Or.inl hr)]; exact hk
    rw [hc, if_pos (Option.some_ne_none tp), nd_bind_one (show (NonDet.assertOpt (some tp) : SMonad DetExt ObjRef) _ = ({(tp, _)}, False) from rfl), nd_bind_one (tcbReleaseRemove_eqZ _ tp)] at hx hy
    rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedDequeue (show (relDeq s tp _).kheap tp = some (.tcb xt) from hk)), nd_gets_bind] at hx
    rw [nd_bind_one (tcbSchedAction_eqZ tcbSchedDequeue (show (relDeq t tp _).kheap tp = some (.tcb xt) from hk')), nd_gets_bind] at hy
    generalize (if s.releaseQueue ≠ [] ∧ the s.releaseQueue.head? = tp then true else s.reprogramTimer) = bs at hx
    generalize (if t.releaseQueue ≠ [] ∧ the t.releaseQueue.head? = tp then true else t.reprogramTimer) = bt at hy
    have rd : ReadsEquivX aag (relDeq s tp bs) (relDeq t tp bt) := (hI.sched.relDeq tp bs bt).reads hI.curThread hI.schedulerAction
    have r := rqMap_readsX rd (hA.relDeq tp bs bt) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)
    have cur : s.curSc = p ↔ t.curSc = p := ⟨fun h => (hI.curSc (Or.inl (h ▸ hpr))).symm.trans h, fun h => (hI.curSc (Or.inr (h ▸ hpr))).trans h⟩
    by_cases h : s.curSc = p
    · rw [if_pos (show (rqMap (relDeq s tp bs) _ _ _).curSc = p from h)] at hx
      rw [if_pos (show (rqMap (relDeq t tp bt) _ _ _).curSc = p from cur.1 h)] at hy
      obtain ⟨x1, hx1, ex⟩ := commit_decomp hx
      obtain ⟨y1, hy1, ey⟩ := commit_decomp hy
      have e1 : x1 ∈ ((commitAt p s.idleSc s.consumedTime : SMonad DetExt Unit) (rqMap (relDeq s tp bs) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp))).1 := by
        have := hx1
        change x1 ∈ ((commitAt s.curSc s.idleSc s.consumedTime : SMonad DetExt Unit) _).1 at this
        rw [h] at this; exact this
      have e2 : y1 ∈ ((commitAt p s.idleSc s.consumedTime : SMonad DetExt Unit) (rqMap (relDeq t tp bt) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp))).1 := by
        have := hy1
        change y1 ∈ ((commitAt t.curSc t.idleSc t.consumedTime : SMonad DetExt Unit) _).1 at this
        rw [cur.1 h, ← hI.idleSc, ← hI.consumedTime] at this; exact this
      have q := (scEx_commitAt p s.idleSc s.consumedTime).rrX aag l r.1 r.2 hpr ⟨c, n, hs⟩ e1 e2
      obtain ⟨R, hR⟩ := scEx_commitAt p s.idleSc s.consumedTime
      obtain ⟨c1, -, k1⟩ := hR.step _ c n (show (rqMap (relDeq s tp bs) _ _ _).kheap p = _ from hs) x1 e1
      obtain ⟨c2, -, k2⟩ := hR.step _ c n (show (rqMap (relDeq t tp bt) _ _ _).kheap p = _ from ht) y1 e2
      rw [ex, ey]
      exact ⟨q.2.1.consSet 0, q.2.2.consSet 0, ⟨c1, by show x1.2.kheap = _; rw [k1]; rfl⟩, ⟨c2, by show y1.2.kheap = _; rw [k2]; rfl⟩⟩
    · rw [if_neg (show ¬ (rqMap (relDeq s tp bs) _ _ _).curSc = p from h)] at hx
      rw [if_neg (show ¬ (rqMap (relDeq t tp bt) _ _ _).curSc = p from fun e => h (cur.2 e))] at hy
      obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨r.1, r.2, ⟨c, self s hs⟩, ⟨c, self t ht⟩⟩

/-- **The prefix and the refill stage respect the equivalence.** -/
theorem cfgPreRefill_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef} (hpr : aag.canRead p)
    (hps : CfgPreX aag p s) (b per : Ticks) (mr : Nat) {sc : SchedContext} {n : Nat} (hs : s.kheap p = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((do cfgPreX p sc; cfgRefillX p sc b per mr : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((do cfgPreX p sc; cfgRefillX p sc b per mr : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c0, n0, h0, htp⟩ := hps
  obtain ⟨rfl, rfl⟩ : sc = c0 ∧ n = n0 := by rw [hs] at h0; simpa using h0
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_obsX hI hA (Or.inl hpr)]; exact hs
  obtain ⟨a, ha, hx⟩ := bind_mem hx
  obtain ⟨d, hd, hy⟩ := bind_mem hy
  obtain ⟨I1, A1, ⟨c1, k1⟩, ⟨c2, k2⟩⟩ := cfgPre_rrX aag l hI hA hpr hs ht htp ha hd
  have ka : a.2.kheap p = some (.schedContext c1 n) := by rw [k1, Function.update_self]
  have kd : d.2.kheap p = some (.schedContext c1 n) := by rw [← kheap_obsX I1 A1 (Or.inl hpr)]; exact ka
  have th : ∀ tp, sc.scTcb = some tp → ∃ xt, a.2.kheap tp = some (.tcb xt) ∧ d.2.kheap tp = some (.tcb xt) := fun tp h => by
    obtain ⟨hr, xt, hk⟩ := htp tp h
    have ne : tp ≠ p := fun e => by rw [e, hs] at hk; cases hk
    have e1 : a.2.kheap tp = some (.tcb xt) := by rw [k1, Function.update_of_ne ne]; exact hk
    exact ⟨xt, e1, by rw [← kheap_obsX I1 A1 (Or.inl hr)]; exact e1⟩
  obtain ⟨run, r1, r2⟩ : ∃ run : Bool, (∀ tp, sc.scTcb = some tp → ∃ xt, a.2.kheap tp = some (.tcb xt) ∧ runnable xt.tcbState = run) ∧
      ∀ tp, sc.scTcb = some tp → ∃ xt, d.2.kheap tp = some (.tcb xt) ∧ runnable xt.tcbState = run := by
    cases h : sc.scTcb with
    | none => exact ⟨false, fun _ e => (by cases e), fun _ e => (by cases e)⟩
    | some tp =>
      obtain ⟨xt, e1, e2⟩ := th tp h
      exact ⟨runnable xt.tcbState, fun _ e => by cases e; exact ⟨xt, e1, rfl⟩, fun _ e => by cases e; exact ⟨xt, e2, rfl⟩⟩
  rw [cfgRefill_eqX ka r1] at hx
  rw [cfgRefill_eqX kd r2, ← I1.curTime] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx; obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨xcb_reads_write I1 (p := p) (ko := .schedContext (cfgScX c1 a.2.curTime sc run b per mr) n)
      (ko' := .schedContext (cfgScX c1 a.2.curTime sc run b per mr) n) trivial trivial (fun _ => rfl),
    xcb_affects_write A1 (p := p) (ko := .schedContext (cfgScX c1 a.2.curTime sc run b per mr) n)
      (ko' := .schedContext (cfgScX c1 a.2.curTime sc run b per mr) n) trivial trivial (fun _ => rfl)⟩

end

end Fl4Proofs.P4
