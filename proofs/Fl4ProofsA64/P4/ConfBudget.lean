/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B2, budget charging at `Z = DetExt`**: `chargeBudget`, `checkBudget`, `checkBudgetRestart`
(`handleYield` and `preemptionPath` are in `ConfPreempt2`). Built on `ConfSchedCtx` (the refill steps are scheduling-context-local at the
current context, readable) and `ConfTime` (`endTimeslice_rr`, the `Agree` read-only prefixes).

Single-state premises only: the current context and thread are readable (`canRead`), the context exists, and the premises of `endTimeslice_rr`
(`NoTimeoutPre` [S], `PostponePre`: the release-queue premises of `postpone_rr`) hold in the state after the refill step (stated over the outcomes of
the deterministic prefix `chargeMid`, as `handleInterrupt`'s `IrqSigPre` is).
-/
import Fl4ProofsA64.P4.ConfTime
import Fl4ProofsA64.P4.ConfIpcWait
import Fl4ProofsA64.P4.ConfInvSetDomain

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **The outcome of a scheduling-context-local monad on a readable context**: the same result, and both final states are the initial ones with the
same new context at `p` (`ScEx.rr` with the states spelled out). -/
theorem ScEx.outcome {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p) {sc : SchedContext} {n : Nat}
    (hs : s.kheap p = some (.schedContext sc n)) {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    ∃ sc', x.1 = y.1 ∧ x.2 = updK s p (.schedContext sc' n) ∧ y.2 = updK t p (.schedContext sc' n) := by
  obtain ⟨R, hR⟩ := h
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_eq_of_obs hI hA (Or.inl hp)]; exact hs
  obtain ⟨a, ha, ex⟩ := hR.step s sc n hs x hx
  obtain ⟨b, hb, ey⟩ := hR.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := hR.det _ _ _ _ _ ha hb
  exact ⟨a, e1, ex, by rw [ey, ← e2]⟩

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem consSet (h : StatesEquivFor P Q R S s t) (v v' : Ticks) :
    StatesEquivFor P Q R S { s with consumedTime := v } { t with consumedTime := v' } where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.consSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (v : Ticks) :
    ReadsEquiv aag { s with consumedTime := v } { t with consumedTime := v } :=
  { h with states := fun d hd => (h.states d hd).consSet v v, consumedTime := rfl }

theorem AffectsEquiv.consSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (v : Ticks) :
    AffectsEquiv aag l { s with consumedTime := v } { t with consumedTime := v } := fun hc => StatesEquivFor.consSet (h hc) v v

/-- The refill step of `chargeBudget` at the context `p` (`refillBudgetCheck` read at `p`, as the current context is `p`). -/
def chargeBody (p : ObjRef) (consumed : Ticks) : SMonad DetExt Unit := do
  let robin ← isRoundRobin p
  if robin then refillResetRr p else refillBudgetCheckAt p consumed
  updateSchedContext p (fun sc => { sc with scConsumed := sc.scConsumed + consumed })

macro_rules
  | `(tactic| scx_ext) => `(tactic| first | exact scEx_refillBudgetCheckAt _ _ | exact scEx_refillResetRr _)

theorem scEx_chargeBody (p : ObjRef) (c : Ticks) : ScEx p (chargeBody p c) := by
  unfold chargeBody isRoundRobin; scx

/-- The source's refill step, on a state whose current context is `σ.curSc`, is `chargeBody` there. -/
theorem chargeBody_of {σ : State DetExt} {c : Ticks} {x : Unit × State DetExt}
    (h : x ∈ ((do
      let robin ← isRoundRobin σ.curSc
      if robin then refillResetRr σ.curSc else refillBudgetCheck c
      updateSchedContext σ.curSc (fun sc => { sc with scConsumed := sc.scConsumed + c }) : SMonad DetExt Unit) σ).1) :
    x ∈ ((chargeBody σ.curSc c : SMonad DetExt Unit) σ).1 := by
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have hys : y.2 = σ := (Agree.isRoundRobin (s := σ) (t := σ) rfl y hy y hy).2.1
  rw [hys] at h1
  unfold chargeBody
  refine bind_mem' ⟨y, hy, ?_⟩
  rw [hys]
  dsimp only at h1 ⊢
  by_cases hr : y.1 = true
  · rw [if_pos hr] at h1 ⊢; exact h1
  · rw [if_neg hr] at h1 ⊢
    obtain ⟨z, hz, h2⟩ := bind_mem h1
    refine bind_mem' ⟨z, ?_, h2⟩
    rw [refillBudgetCheck_eq] at hz
    obtain ⟨q, hq, hz2⟩ := bind_mem hz
    have eq : q = (σ.curSc, σ) := hq
    rw [eq] at hz2
    exact hz2

/-- `chargeBudget` up to and including `consumedTime := 0` (the deterministic prefix the premises of the rest are stated over). -/
def chargeMid (c : Ticks) : SMonad DetExt Unit := do
  let cscPtr ← NonDet.gets fun s : State DetExt => s.curSc
  NonDet.when (cscPtr ≠ idleScPtr) <| do
    let robin ← isRoundRobin cscPtr
    if robin then refillResetRr cscPtr else refillBudgetCheck c
    updateSchedContext cscPtr (fun sc => { sc with scConsumed := sc.scConsumed + c })
  NonDet.modify fun s : State DetExt => { s with consumedTime := 0 }

/-- **The prefix of `chargeBudget`**: equivalent states, each the initial one with a rewritten heap (only at the current context) and `consumedTime = 0`. -/
theorem chargeMid_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (c : Ticks)
    (hp : aag.canRead s.curSc) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) {u u' : Unit × State DetExt}
    (hu : u ∈ ((chargeMid c : SMonad DetExt Unit) s).1) (hu' : u' ∈ ((chargeMid c : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag u.2 u'.2 ∧ AffectsEquiv aag l u.2 u'.2 ∧
      (∃ k, u.2 = { s with kheap := k, consumedTime := 0 } ∧ (∀ q, q ≠ s.curSc → k q = s.kheap q) ∧ ∃ sc n, k s.curSc = some (.schedContext sc n)) ∧
      (∃ k', u'.2 = { t with kheap := k', consumedTime := 0 } ∧ (∀ q, q ≠ s.curSc → k' q = t.kheap q)) := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  obtain ⟨sc, n, hs⟩ := hSc
  unfold chargeMid at hu hu'
  obtain ⟨y1, hy1, h1⟩ := bind_mem hu
  obtain ⟨z1, hz1, g1⟩ := bind_mem hu'
  have e1 : y1 = (s.curSc, s) := hy1
  have f1 : z1 = (t.curSc, t) := hz1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have eu : u = ((), { y2.2 with consumedTime := 0 }) := h2
  have eu' : u' = ((), { z2.2 with consumedTime := 0 }) := g2
  by_cases hc : s.curSc ≠ idleScPtr
  · have hc' : t.curSc ≠ idleScPtr := hcs ▸ hc
    rcases when_memT hy2 with ⟨-, hm⟩ | ⟨hn, -⟩
    swap
    · exact absurd hc hn
    rcases when_memT hz2 with ⟨-, hm'⟩ | ⟨hn, -⟩
    swap
    · exact absurd hc' hn
    have b1 := chargeBody_of (σ := s) hm
    have b2 := chargeBody_of (σ := t) hm'
    rw [← hcs] at b2
    obtain ⟨sc', -, ey, ez⟩ := ScEx.outcome aag l (scEx_chargeBody s.curSc c) hI hA hp hs b1 b2
    refine ⟨?_, ?_, ⟨Function.update s.kheap s.curSc (some (.schedContext sc' n)), ?_, ?_, ?_⟩,
      ⟨Function.update t.kheap s.curSc (some (.schedContext sc' n)), ?_, ?_⟩⟩
    · rw [eu, eu', ey, ez]; exact (hI.write_same _ (fun _ h => KernelObject.noConfusion h)).consSet 0
    · rw [eu, eu', ey, ez]; exact (hA.write_same _ (fun _ h => KernelObject.noConfusion h)).consSet 0
    · rw [eu, ey]; rfl
    · intro q hq; exact Function.update_of_ne hq _ _
    · exact ⟨sc', n, by simp⟩
    · rw [eu', ez]; rfl
    · intro q hq; exact Function.update_of_ne hq _ _
  · rcases when_memT hy2 with ⟨h, -⟩ | ⟨-, e⟩
    · exact absurd h hc
    rcases when_memT hz2 with ⟨h, -⟩ | ⟨-, e'⟩
    · exact absurd (hcs ▸ h) hc
    refine ⟨?_, ?_, ⟨s.kheap, ?_, fun _ _ => rfl, ⟨sc, n, hs⟩⟩, ⟨t.kheap, ?_, fun _ _ => rfl⟩⟩
    · rw [eu, eu', e, e']; exact hI.consSet 0
    · rw [eu, eu', e, e']; exact hA.consSet 0
    · rw [eu, e]
    · rw [eu', e']

/-- **`chargeBudget` respects the equivalence.** Single-state premises: the current context and thread are readable, the context exists, the thread's
context is readable, the scheduler action is readable (`SwOk`, with the readable contexts of a switch target), and the premises of `endTimeslice_rr`
hold in the state after the refill step (`hpre`, over the outcomes of `chargeMid`; `PostponePre` per run, `hpre`/`hpreT`). -/
theorem chargeBudget_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (c : Ticks)
    (canTimeout : Bool) (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) s).1, NoTimeoutPre canTimeout u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((chargeBudget c canTimeout : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((chargeBudget c canTimeout : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold chargeBudget at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  have hu : y3 ∈ ((chargeMid c : SMonad DetExt Unit) s).1 := bind_mem' ⟨y1, hy1, bind_mem' ⟨y2, hy2, hy3⟩⟩
  have hu' : z3 ∈ ((chargeMid c : SMonad DetExt Unit) t).1 := bind_mem' ⟨z1, hz1, bind_mem' ⟨z2, hz2, hz3⟩⟩
  obtain ⟨hI1, hA1, ⟨k, hk, hkq, hkc⟩, ⟨k', hk', hkq'⟩⟩ := chargeMid_rr aag l hI hA c hp hSc hu hu'
  obtain ⟨hnto, hrs⟩ := hpre y3 hu
  have hrt := hpreT z3 hu'
  obtain ⟨xt, hxt'⟩ := hxt
  obtain ⟨sc0, n0, hs0⟩ := hSc
  have hxt_t : t.kheap s.curThread = some (.tcb xt) := by rw [← kheap_eq_of_obs hI hA (Or.inl hct)]; exact hxt'
  have hne : s.curThread ≠ s.curSc := fun h => by rw [h, hs0] at hxt'; cases hxt'
  have hSct : y3.2.curThread = s.curThread := by rw [hk]
  have hSct' : z3.2.curThread = s.curThread := by rw [hk']; exact hI.curThread.symm
  have hSk : y3.2.kheap s.curThread = some (.tcb xt) := by rw [hk]; exact (hkq _ hne).trans hxt'
  have hSk' : z3.2.kheap s.curThread = some (.tcb xt) := by rw [hk']; exact (hkq' _ hne).trans hxt_t
  have hSa : y3.2.schedulerAction = s.schedulerAction := by rw [hk]
  refine Agree.rrb (s := y3.2) (t := z3.2) (P := RRP aag l) (Agree.gets (f := fun σ : State DetExt => σ.curThread) (by rw [hSct, hSct'])) ?_ x h3 y g3
  intro ct hc hc' x hx y hy
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, y3.2) = (y3.2.curThread, y3.2) from hc)).1.trans hSct
  refine Agree.rrb (P := RRP aag l) (Agree.gets (f := schedulable s.curThread) (schedulable_agree hI1 hA1 hct hSk hSk' (hctsc xt hxt'))) ?_ x hx y hy
  intro sched hs1 hs1' x hx y hy
  rcases when_memT hx with ⟨hsch, hm⟩ | ⟨hsch, e⟩ <;> rcases when_memT hy with ⟨hsch', hm'⟩ | ⟨hsch', e'⟩
  · obtain ⟨v, hv, hx2⟩ := bind_mem hm
    obtain ⟨v', hv', hy2⟩ := bind_mem hm'
    have hp' : aag.canRead y3.2.curSc := by rw [hk]; exact hp
    have hct' : aag.canRead y3.2.curThread := by rw [hSct]; exact hct
    obtain ⟨hI2, hA2, fk, fa, fk', fa'⟩ := endTimeslice_rr aag l hI1 hA1 canTimeout hp' hct' hnto hrs hrt hv hv'
    obtain ⟨w, hw, hx3⟩ := bind_mem hx2
    obtain ⟨w', hw', hy3⟩ := bind_mem hy2
    have hsw' : SwOk aag v.2 := fun p hpp => hsw p (by rw [← hSa, ← fa]; exact hpp)
    have hsc' : ∀ p xx sc, v.2.schedulerAction = .switchThread p → v.2.kheap p = some (.tcb xx) → xx.tcbSchedContext = some sc →
        aag.canRead sc := by
      intro p xx sc hsa hkk hsc0
      have hSk0 : y3.2.kheap = k := by rw [hk]
      have hkk' : k p = some (.tcb xx) := by rw [fk, hSk0] at hkk; exact hkk
      have hpne : p ≠ s.curSc := by
        intro h
        obtain ⟨sc', n', hh⟩ := hkc
        rw [h, hh] at hkk'
        cases hkk'
      exact hscr p xx sc (by rw [← hSa, ← fa]; exact hsa) ((hkq p hpne).symm.trans hkk') hsc0
    obtain ⟨hI3, hA3, -, -, -, -⟩ := rescheduleRequired_rr aag l hI2 hA2 hsw' hsc' hw hw'
    have e : x = ((), { w.2 with reprogramTimer := true }) := hx3
    have e' : y = ((), { w'.2 with reprogramTimer := true }) := hy3
    rw [e, e']
    exact ⟨hI3.rtSet true true, hA3.rtSet true true⟩
  · exact absurd hsch hsch'
  · exact absurd hsch' hsch
  · rw [e, e']; exact ⟨hI1, hA1⟩

/-- The conclusion for a `Bool`-valued step: the same result and equivalent states. -/
def RRB (aag : PASA L) (l : L) (x y : Bool × State DetExt) : Prop :=
  x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **`checkBudget` respects the equivalence**: the same decision, and (when the budget is insufficient) `chargeBudget`. -/
theorem checkBudget_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {x y : Bool × State DetExt} (hx : x ∈ ((checkBudget : SMonad DetExt Bool) s).1) (hy : y ∈ ((checkBudget : SMonad DetExt Bool) t).1) :
    RRB aag l x y := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_eq_of_obs hI hA (Or.inl hp)
  unfold checkBudget at hx hy
  refine Agree.rrb (P := RRB aag l) (Agree.gets hcs) ?_ x hx y hy
  intro a ha ha' x hx y hy
  obtain rfl : a = s.curSc := (Prod.mk.inj (show (a, s) = (s.curSc, s) from ha)).1
  refine Agree.rrb (P := RRB aag l) (Agree.gets hI.consumedTime) ?_ x hx y hy
  intro cons hc hc' x hx y hy
  obtain rfl : cons = s.consumedTime := (Prod.mk.inj (show (cons, s) = (s.consumedTime, s) from hc)).1
  refine Agree.rrb (P := RRB aag l) (Agree.getScRefillSufficient s.consumedTime hkp) ?_ x hx y hy
  intro suff hs1 hs1' x hx y hy
  by_cases hsu : suff = true
  · rw [if_pos hsu] at hx hy
    obtain ⟨z, hz, hx2⟩ := bind_mem hx
    obtain ⟨z', hz', hy2⟩ := bind_mem hy
    have e1 : z = (isCurDomainExpired s, s) := hz
    have e2 : z' = (isCurDomainExpired t, t) := hz'
    have ex : x = (!isCurDomainExpired s, s) := by rw [e1] at hx2; exact pure_mem hx2
    have ey : y = (!isCurDomainExpired t, t) := by rw [e2] at hy2; exact pure_mem hy2
    have hd : isCurDomainExpired s = isCurDomainExpired t := by unfold isCurDomainExpired; rw [hI.domainTime]
    rw [ex, ey, hd]
    exact ⟨rfl, hI, hA⟩
  · rw [if_neg hsu] at hx hy
    obtain ⟨z, hz, hx2⟩ := bind_mem hx
    obtain ⟨z', hz', hy2⟩ := bind_mem hy
    have e1 : z = (s.consumedTime, s) := hz
    have e2 : z' = (t.consumedTime, t) := hz'
    rw [e1] at hx2
    rw [e2, ← hI.consumedTime] at hy2
    obtain ⟨w, hw, hx3⟩ := bind_mem hx2
    obtain ⟨w', hw', hy3⟩ := bind_mem hy2
    obtain ⟨hI3, hA3⟩ := chargeBudget_rr aag l hI hA s.consumedTime true hp hct hSc hxt hctsc hsw hscr hpre hpreT hw hw'
    have ex : x = (false, w.2) := pure_mem hx3
    have ey : y = (false, w'.2) := pure_mem hy3
    rw [ex, ey]
    exact ⟨rfl, hI3, hA3⟩

/-- `stsAct` of two related states, with `schedulable` agreeing. -/
theorem stsAct_rr (aag : PASA L) (l : L) {a b : State DetExt} (hI : ReadsEquiv aag a b) (hA : AffectsEquiv aag l a b) {tp : ObjRef}
    (hsch : schedulable tp a = schedulable tp b) :
    ReadsEquiv aag (stsAct a tp) (stsAct b tp) ∧ AffectsEquiv aag l (stsAct a tp) (stsAct b tp) := by
  unfold stsAct
  by_cases c : tp = a.curThread ∧ a.schedulerAction = .resumeCurThread ∧ ¬ schedulable tp a = true
  · have c' : tp = b.curThread ∧ b.schedulerAction = .resumeCurThread ∧ ¬ schedulable tp b = true :=
      ⟨c.1.trans hI.curThread, hI.schedulerAction.symm.trans c.2.1, by rw [← hsch]; exact c.2.2⟩
    rw [if_pos c, if_pos c']
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
  · have c' : ¬ (tp = b.curThread ∧ b.schedulerAction = .resumeCurThread ∧ ¬ schedulable tp b = true) := fun h =>
      c ⟨h.1.trans hI.curThread.symm, hI.schedulerAction.trans h.2.1, by rw [hsch]; exact h.2.2⟩
    rw [if_neg c, if_neg c']
    exact ⟨hI, hA⟩

/-- **`setThreadState` of a readable thread** respects the equivalence (the new state equal in both runs; the scheduler action decided by `schedulable`, which agrees). -/
theorem setThreadState_rrb (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hp : aag.canRead p) {xs : Tcb} (hs : s.kheap p = some (.tcb xs)) (hsc : ∀ sc, xs.tcbSchedContext = some sc → aag.canRead sc)
    (ts : ThreadState) {x y : Unit × State DetExt} (hx : x ∈ ((setThreadState p ts : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setThreadState p ts : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ht : t.kheap p = some (.tcb xs) := by rw [← kheap_eq_of_obs hI hA (Or.inl hp)]; exact hs
  rw [setThreadState_eq ts hs] at hx
  rw [setThreadState_eq ts ht] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  have w := write2_equiv hI hA p (NonArch.tcb { xs with tcbState := ts }) (NonArch.tcb { xs with tcbState := ts }) (fun _ => rfl)
  exact stsAct_rr aag l w.1 w.2 (schedulable_agree w.1 w.2 hp (x := { xs with tcbState := ts }) (by simp [updK]) (by simp [updK]) hsc)

/-- **`checkBudgetRestart` respects the equivalence.** `hpost` (single-state, over the outcomes of `checkBudget`): the thread running afterwards is readable and
its scheduling context, if any, is. -/
theorem checkBudgetRestart_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOk aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    (hpost : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) s).1, aag.canRead r.2.curThread ∧
      ∀ xt, r.2.kheap r.2.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Bool × State DetExt} (hx : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) s).1)
    (hy : y ∈ ((checkBudgetRestart : SMonad DetExt Bool) t).1) : RRB aag l x y := by
  unfold checkBudgetRestart at hx hy
  obtain ⟨⟨r, S⟩, hy1, h1⟩ := bind_mem hx
  obtain ⟨⟨r', S'⟩, hz1, g1⟩ := bind_mem hy
  obtain ⟨hr, hI1, hA1⟩ := checkBudget_rr aag l hI hA hp hct hSc hxt hctsc hsw hscr hpre hpreT hy1 hz1
  dsimp only at hr hI1 hA1 h1 g1
  subst hr
  obtain ⟨hcr, hscr'⟩ := hpost _ hy1
  dsimp only at hcr hscr'
  have hkc : S.kheap S.curThread = S'.kheap S.curThread := kheap_eq_of_obs hI1 hA1 (Or.inl hcr)
  refine Agree.rrb (P := RRB aag l) (Agree.gets hI1.curThread) ?_ _ h1 _ g1
  intro cur hc hc' x hx y hy
  obtain rfl : cur = S.curThread := (Prod.mk.inj (show (cur, S) = (S.curThread, S) from hc)).1
  refine Agree.rrb (P := RRB aag l) (Agree.threadGet (f := Tcb.tcbState) hkc) ?_ x hx y hy
  intro st hst hst' x hx y hy
  obtain ⟨w, hw, hx2⟩ := bind_mem hx
  obtain ⟨w', hw', hy2⟩ := bind_mem hy
  have ex : x = (r, w.2) := pure_mem hx2
  have ey : y = (r, w'.2) := pure_mem hy2
  rw [ex, ey]
  rcases when_memT hw with ⟨hc1, hm⟩ | ⟨hc1, e⟩ <;> rcases when_memT hw' with ⟨hc2, hm'⟩ | ⟨hc2, e'⟩
  · obtain ⟨xs, hks, -⟩ := threadGet_memZ hst
    obtain ⟨hI2, hA2⟩ := setThreadState_rrb aag l hI1 hA1 hcr hks (hscr' xs hks) _ hm hm'
    exact ⟨rfl, hI2, hA2⟩
  · exact absurd hc1 hc2
  · exact absurd hc2 hc1
  · rw [e, e']; exact ⟨rfl, hI1, hA1⟩

end

end Fl4ProofsA64.P4
