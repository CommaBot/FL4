/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: budget charging** (A64 `ConfBudget`, first half): `chargeBudget`. Premises, single-state: [S] the current context and thread are readable and exist, the thread's context is readable, a pending
switch target is readable (`SwOkX`, with its context); on the outcomes of the deterministic prefix `chargeMid`: [S] `NoTimeoutPre`,
[S] `PostponePre`. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfTopTimeX
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfSchedRefillX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **The outcome of a scheduling-context-local monad on a readable context**: the same result, and both final states are the initial ones with the
same new context at `p` (`ScEx.rr` with the states spelled out). -/
theorem ScEx.outcomeX {α : Type} (aag : PASX L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hp : aag.canRead p) {sc : SchedContext} {n : Nat}
    (hs : s.kheap p = some (.schedContext sc n)) {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    ∃ sc', x.1 = y.1 ∧ x.2 = updK s p (.schedContext sc' n) ∧ y.2 = updK t p (.schedContext sc' n) := by
  obtain ⟨R, hR⟩ := h
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_obsX hI hA (Or.inl hp)]; exact hs
  obtain ⟨a, ha, ex⟩ := hR.step s sc n hs x hx
  obtain ⟨b, hb, ey⟩ := hR.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := hR.det _ _ _ _ _ ha hb
  exact ⟨a, e1, ex, by rw [ey, ← e2]⟩

theorem ReadsEquivX.consSet {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (v : Ticks) :
    ReadsEquivX aag { s with consumedTime := v } { t with consumedTime := v } :=
  { h with states := fun d hd => { h.states d hd with }, consumedTime := rfl }

theorem AffectsEquivX.consSet {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (v : Ticks) :
    AffectsEquivX aag l { s with consumedTime := v } { t with consumedTime := v } := fun hc => { h hc with }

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
  refine ⟨y, hy, ?_⟩
  rw [hys]
  dsimp only at h1 ⊢
  by_cases hr : y.1 = true
  · rw [if_pos hr] at h1 ⊢; exact h1
  · rw [if_neg hr] at h1 ⊢
    obtain ⟨z, hz, h2⟩ := bind_mem h1
    refine ⟨z, ?_, h2⟩
    rw [refillBudgetCheck_eq] at hz
    obtain ⟨q, hq, hz2⟩ := bind_mem hz
    have eq : q = (σ.curSc, σ) := hq
    rw [eq] at hz2
    exact hz2

/-- `chargeBudget` up to and including `consumedTime := 0` (the deterministic prefix the premises of the rest are stated over). -/
def chargeMid (c : Ticks) : SMonad DetExt Unit := do
  let cscPtr ← NonDet.gets fun s : State DetExt => s.curSc
  let isc ← NonDet.gets fun s : State DetExt => s.idleSc
  NonDet.when (cscPtr ≠ isc) <| do
    let robin ← isRoundRobin cscPtr
    if robin then refillResetRr cscPtr else refillBudgetCheck c
    updateSchedContext cscPtr (fun sc => { sc with scConsumed := sc.scConsumed + c })
  NonDet.modify fun s : State DetExt => { s with consumedTime := 0 }

/-- **The prefix of `chargeBudget`**: equivalent states, each the initial one with a rewritten heap (only at the current context) and `consumedTime = 0`. -/
theorem chargeMid_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (c : Ticks)
    (hp : aag.canRead s.curSc) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) {u u' : Unit × State DetExt}
    (hu : u ∈ ((chargeMid c : SMonad DetExt Unit) s).1) (hu' : u' ∈ ((chargeMid c : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag u.2 u'.2 ∧ AffectsEquivX aag l u.2 u'.2 ∧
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
  obtain ⟨i1, hi1, h1'⟩ := bind_mem h1
  obtain ⟨i2, hi2, g1'⟩ := bind_mem g1
  have ei1 : i1 = (s.idleSc, s) := hi1
  have ei2 : i2 = (t.idleSc, t) := hi2
  rw [ei1] at h1'
  rw [ei2, ← hI.idleSc] at g1'
  dsimp only at h1' g1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1'
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1'
  have eu : u = ((), { y2.2 with consumedTime := 0 }) := h2
  have eu' : u' = ((), { z2.2 with consumedTime := 0 }) := g2
  by_cases hc : s.curSc ≠ s.idleSc
  · have hc' : t.curSc ≠ s.idleSc := hcs ▸ hc
    rcases when_memS hy2 with ⟨-, hm⟩ | ⟨hn, -⟩
    swap
    · exact absurd hc hn
    rcases when_memS hz2 with ⟨-, hm'⟩ | ⟨hn, -⟩
    swap
    · exact absurd hc' hn
    have b1 := chargeBody_of (σ := s) hm
    have b2 := chargeBody_of (σ := t) hm'
    rw [← hcs] at b2
    obtain ⟨sc', -, ey, ez⟩ := ScEx.outcomeX aag l (scEx_chargeBody s.curSc c) hI hA hp hs b1 b2
    refine ⟨?_, ?_, ⟨Function.update s.kheap s.curSc (some (.schedContext sc' n)), ?_, ?_, ?_⟩,
      ⟨Function.update t.kheap s.curSc (some (.schedContext sc' n)), ?_, ?_⟩⟩
    · rw [eu, eu', ey, ez]; exact (xcb_reads_write (ko := .schedContext sc' n) (ko' := .schedContext sc' n) hI trivial trivial (fun _ => rfl)).consSet 0
    · rw [eu, eu', ey, ez]; exact (xcb_affects_write (ko := .schedContext sc' n) (ko' := .schedContext sc' n) hA trivial trivial (fun _ => rfl)).consSet 0
    · rw [eu, ey]; rfl
    · intro q hq; exact Function.update_of_ne hq _ _
    · exact ⟨sc', n, by simp⟩
    · rw [eu', ez]; rfl
    · intro q hq; exact Function.update_of_ne hq _ _
  · rcases when_memS hy2 with ⟨h, -⟩ | ⟨-, e⟩
    · exact absurd h hc
    rcases when_memS hz2 with ⟨h, -⟩ | ⟨-, e'⟩
    · exact absurd (hcs ▸ h) hc
    refine ⟨?_, ?_, ⟨s.kheap, ?_, fun _ _ => rfl, ⟨sc, n, hs⟩⟩, ⟨t.kheap, ?_, fun _ _ => rfl⟩⟩
    · rw [eu, eu', e, e']; exact hI.consSet 0
    · rw [eu, eu', e, e']; exact hA.consSet 0
    · rw [eu, e]
    · rw [eu', e']

/-- **`chargeBudget` respects the equivalence.** Single-state premises: the current context and thread are readable, the context exists, the thread's
context is readable, the scheduler action is readable (`SwOk`, with the readable contexts of a switch target), and the premises of `endTimeslice_rr`
hold in the state after the refill step (`hpre`, over the outcomes of `chargeMid`; `PostponePre` per run, `hpre`/`hpreT`). -/
theorem chargeBudget_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (c : Ticks)
    (canTimeout : Bool) (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOkX aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) s).1, NoTimeoutPre canTimeout u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((chargeBudget c canTimeout : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((chargeBudget c canTimeout : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold chargeBudget at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y2b, hy2b, h2b⟩ := bind_mem h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2b
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨z2b, hz2b, g2b⟩ := bind_mem g2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2b
  have hu : y3 ∈ ((chargeMid c : SMonad DetExt Unit) s).1 := ⟨y1, hy1, y2, hy2, y2b, hy2b, hy3⟩
  have hu' : z3 ∈ ((chargeMid c : SMonad DetExt Unit) t).1 := ⟨z1, hz1, z2, hz2, z2b, hz2b, hz3⟩
  obtain ⟨hI1, hA1, ⟨k, hk, hkq, hkc⟩, ⟨k', hk', hkq'⟩⟩ := chargeMid_rr aag l hI hA c hp hSc hu hu'
  obtain ⟨hnto, hrs⟩ := hpre y3 hu
  have hrt := hpreT z3 hu'
  obtain ⟨xt, hxt'⟩ := hxt
  obtain ⟨sc0, n0, hs0⟩ := hSc
  have hxt_t : t.kheap s.curThread = some (.tcb xt) := by rw [← kheap_obsX hI hA (Or.inl hct)]; exact hxt'
  have hne : s.curThread ≠ s.curSc := fun h => by rw [h, hs0] at hxt'; cases hxt'
  have hSct : y3.2.curThread = s.curThread := by rw [hk]
  have hSct' : z3.2.curThread = s.curThread := by rw [hk']; exact hI.curThread.symm
  have hSk : y3.2.kheap s.curThread = some (.tcb xt) := by rw [hk]; exact (hkq _ hne).trans hxt'
  have hSk' : z3.2.kheap s.curThread = some (.tcb xt) := by rw [hk']; exact (hkq' _ hne).trans hxt_t
  have hSa : y3.2.schedulerAction = s.schedulerAction := by rw [hk]
  refine Agree.rrb (s := y3.2) (t := z3.2) (P := RRP aag l) (Agree.gets (f := fun σ : State DetExt => σ.curThread) (by rw [hSct, hSct'])) ?_ x h3 y g3
  intro ct hc hc' x hx y hy
  obtain rfl : ct = s.curThread := (Prod.mk.inj (show (ct, y3.2) = (y3.2.curThread, y3.2) from hc)).1.trans hSct
  refine Agree.rrb (P := RRP aag l) (Agree.gets (f := schedulable s.curThread) (schedulable_agreeX hI1 hct (fun xx sc hkk hsc0 => by
    have e : xx = xt := KernelObject.tcb.inj (Option.some.inj (hkk.symm.trans hSk))
    exact hctsc xt hxt' sc (e ▸ hsc0)))) ?_ x hx y hy
  intro sched hs1 hs1' x hx y hy
  rcases when_memS hx with ⟨hsch, hm⟩ | ⟨hsch, e⟩ <;> rcases when_memS hy with ⟨hsch', hm'⟩ | ⟨hsch', e'⟩
  · obtain ⟨v, hv, hx2⟩ := bind_mem hm
    obtain ⟨v', hv', hy2⟩ := bind_mem hm'
    have hp' : aag.canRead y3.2.curSc := by rw [hk]; exact hp
    have hct' : aag.canRead y3.2.curThread := by rw [hSct]; exact hct
    obtain ⟨hI2, hA2, fk, fa, fk', fa'⟩ := endTimeslice_rrX aag l hI1 hA1 canTimeout hp' hct' hnto hrs hrt hv hv'
    obtain ⟨w, hw, hx3⟩ := bind_mem hx2
    obtain ⟨w', hw', hy3⟩ := bind_mem hy2
    have hsw' : SwOkX aag v.2 := fun p hpp => hsw p (by rw [← hSa, ← fa]; exact hpp)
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
    obtain ⟨hI3, hA3, -, -, -, -⟩ := rescheduleRequired_rrX aag l hI2 hA2 hsw' hsc' hw hw'
    have e : x = ((), { w.2 with reprogramTimer := true }) := hx3
    have e' : y = ((), { w'.2 with reprogramTimer := true }) := hy3
    rw [e, e']
    exact ⟨hI3.rtSet true true, hA3.rtSet true true⟩
  · exact absurd hsch hsch'
  · exact absurd hsch' hsch
  · rw [e, e']; exact ⟨hI1, hA1⟩

end

end Fl4Proofs.P4
