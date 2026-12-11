/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the full `checkBudget` and `checkBudgetRestart`** (A64 `ConfBudget`, second half).
Premises, single-state: those of `chargeBudget_rrX`; for the restart also [S] `hpost` (on the outcomes of `checkBudget`: the thread running
afterwards and its context are readable). `interrupt_full_rrX` and `hypervisor_full_rrX` replace the budget-left premise of
`ConfTopBudgetX1` by the bundle `BudgetPreX` on the states after `updateTimeStamp`. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfTopBudgetX2
import Fl4Proofs.P4.ConfSchedActX
import Fl4Proofs.P4.ConfTopBudgetX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The conclusion for a `Bool`-valued step: the same result and equivalent states. -/
def RRB (aag : PASX L) (l : L) (x y : Bool × State DetExt) : Prop :=
  x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2

/-- **`checkBudget` respects the equivalence**: the same decision, and (when the budget is insufficient) `chargeBudget`. -/
theorem checkBudget_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOkX aag s)
    (hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (hpre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2)
    (hpreT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2)
    {x y : Bool × State DetExt} (hx : x ∈ ((checkBudget : SMonad DetExt Bool) s).1) (hy : y ∈ ((checkBudget : SMonad DetExt Bool) t).1) :
    RRB aag l x y := by
  have hcs : s.curSc = t.curSc := hI.curSc (Or.inl hp)
  have hkp : s.kheap s.curSc = t.kheap s.curSc := kheap_obsX hI hA (Or.inl hp)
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
    obtain ⟨hI3, hA3⟩ := chargeBudget_rrX aag l hI hA s.consumedTime true hp hct hSc hxt hctsc hsw hscr hpre hpreT hw hw'
    have ex : x = (false, w.2) := pure_mem hx3
    have ey : y = (false, w'.2) := pure_mem hy3
    rw [ex, ey]
    exact ⟨rfl, hI3, hA3⟩

/-- **`setThreadState` of a readable thread** respects the equivalence (the new state equal in both runs; the scheduler action decided by `schedulable`, which agrees). -/
theorem setThreadState_rrbX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    (hp : aag.canRead p) {xs : Tcb} (hs : s.kheap p = some (.tcb xs)) (hsc : ∀ sc, xs.tcbSchedContext = some sc → aag.canRead sc)
    (ts : ThreadState) {x y : Unit × State DetExt} (hx : x ∈ ((setThreadState p ts : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setThreadState p ts : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have ht : t.kheap p = some (.tcb xs) := by rw [← kheap_obsX hI hA (Or.inl hp)]; exact hs
  rw [setThreadState_eq ts hs] at hx
  rw [setThreadState_eq ts ht] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  have w := xcb_reads_write hI (p := p) (ko := .tcb { xs with tcbState := ts }) (ko' := .tcb { xs with tcbState := ts })
    trivial trivial (fun _ => rfl)
  have v := xcb_affects_write hA (p := p) (ko := .tcb { xs with tcbState := ts }) (ko' := .tcb { xs with tcbState := ts })
    trivial trivial (fun _ => rfl)
  exact stsAct_relX aag l p w v (schedulable_agreeX w hp (fun y sc hk hc => by
    have e : y = { xs with tcbState := ts } := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans (by simp [updK])))
    rw [e] at hc
    exact hsc sc hc))

/-- **`checkBudgetRestart` respects the equivalence.** `hpost` (single-state, over the outcomes of `checkBudget`): the thread running afterwards is readable and
its scheduling context, if any, is. -/
theorem checkBudgetRestart_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hp : aag.canRead s.curSc) (hct : aag.canRead s.curThread) (hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n))
    (hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt))
    (hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc) (hsw : SwOkX aag s)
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
  obtain ⟨hr, hI1, hA1⟩ := checkBudget_rrX aag l hI hA hp hct hSc hxt hctsc hsw hscr hpre hpreT hy1 hz1
  dsimp only at hr hI1 hA1 h1 g1
  subst hr
  obtain ⟨hcr, hscr'⟩ := hpost _ hy1
  dsimp only at hcr hscr'
  have hkc : S.kheap S.curThread = S'.kheap S.curThread := kheap_obsX hI1 hA1 (Or.inl hcr)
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
  rcases when_memS hw with ⟨hc1, hm⟩ | ⟨hc1, e⟩ <;> rcases when_memS hw' with ⟨hc2, hm'⟩ | ⟨hc2, e'⟩
  · obtain ⟨xs, hks, -⟩ := threadGet_memZ hst
    obtain ⟨hI2, hA2⟩ := setThreadState_rrbX aag l hI1 hA1 hcr hks (hscr' xs hks) _ hm hm'
    exact ⟨rfl, hI2, hA2⟩
  · exact absurd hc1 hc2
  · exact absurd hc2 hc1
  · rw [e, e']; exact ⟨rfl, hI1, hA1⟩

/-- [S] The premises of `checkBudget_rrX`, bundled. -/
structure BudgetPreX (aag : PASX L) (l : L) (s t : State DetExt) : Prop where
  sc : aag.canRead s.curSc
  ct : aag.canRead s.curThread
  hasSc : ∃ c n, s.kheap s.curSc = some (.schedContext c n)
  hasTcb : ∃ x, s.kheap s.curThread = some (.tcb x)
  ctSc : ∀ x, s.kheap s.curThread = some (.tcb x) → ∀ c, x.tcbSchedContext = some c → aag.canRead c
  sw : SwOkX aag s
  swSc : ∀ p x c, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some c → aag.canRead c
  pre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2
  preT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2

/-- **The `.interrupt` event, any budget**, on a spurious or non-signal interrupt. -/
theorem interrupt_full_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hB : BudgetPreX aag l (tsF s) (tsF t))
    (hok : ∀ c ∈ ((checkBudget : SMonad DetExt Bool) (tsF s)).1, ∀ irq, gaiRes c.2.machineState = some irq → IrqOkX aag c.2 irq) :
    ∀ x ∈ (evStageX .interrupt s).1, ∀ y ∈ (evStageX .interrupt t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  have e : (handleEvent .interrupt : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) := rfl
  obtain ⟨zx, hzx, ex⟩ := evStage_liftX e hx
  obtain ⟨zy, hzy, ey⟩ := evStage_liftX e hy
  obtain ⟨a, ha, h1⟩ := bind_mem hzx
  obtain ⟨b, hb, g1⟩ := bind_mem hzy
  have uab := updateTimeStamp_rrX aag l hI hA ha hb
  rw [uts_mem ha] at h1 uab
  rw [uts_mem hb] at g1 uab
  obtain ⟨hI1, hA1⟩ := uab
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hd, g2⟩ := bind_mem g1
  obtain ⟨-, hI2, hA2⟩ := checkBudget_rrX aag l hI1 hA1 hB.sc hB.ct hB.hasSc hB.hasTcb hB.ctSc hB.sw hB.swSc hB.pre hB.preT hc hd
  rw [ex, ey]
  exact maybeHandleInterrupt_rrX aag l false hI2 hA2 (hok c hc) h2 g2

/-- **The `.hypervisorEvent` event, any budget** (x86 has no hypervisor fault). -/
theorem hypervisor_full_rrX (aag : PASX L) (l : L) (ht : HypFaultType) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hB : BudgetPreX aag l (tsF s) (tsF t))
    (hpost : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (tsF s)).1, aag.canRead r.2.curThread ∧
      ∀ xt, r.2.kheap r.2.curThread = some (.tcb xt) → ∀ c, xt.tcbSchedContext = some c → aag.canRead c) :
    ∀ x ∈ (evStageX (.hypervisorEvent ht) s).1, ∀ y ∈ (evStageX (.hypervisorEvent ht) t).1,
      ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  have e : (handleEvent (.hypervisorEvent ht) : PMonad DetExt Unit) = withoutPreemption (do
      updateTimeStamp
      let restart ← checkBudgetRestart
      NonDet.when restart <| do
        let thread ← NonDet.gets fun s : State DetExt => s.curThread
        handleHypervisorFault thread ht) := rfl
  obtain ⟨zx, hzx, ex⟩ := evStage_liftX e hx
  obtain ⟨zy, hzy, ey⟩ := evStage_liftX e hy
  obtain ⟨a, ha, h1⟩ := bind_mem hzx
  obtain ⟨b, hb, g1⟩ := bind_mem hzy
  have uab := updateTimeStamp_rrX aag l hI hA ha hb
  rw [uts_mem ha] at h1 uab
  rw [uts_mem hb] at g1 uab
  obtain ⟨hI1, hA1⟩ := uab
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hd, g2⟩ := bind_mem g1
  obtain ⟨-, hI2, hA2⟩ := checkBudgetRestart_rrX aag l hI1 hA1 hB.sc hB.ct hB.hasSc hB.hasTcb hB.ctSc hB.sw hB.swSc hB.pre hB.preT
    hpost hc hd
  have fin : ∀ (r : Bool) (σ : State DetExt) (z : Unit × State DetExt), z ∈ ((NonDet.when (r = true) (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleHypervisorFault thread ht) : SMonad DetExt Unit) σ).1 → z.2 = σ := fun r σ z hz => by
    rcases when_memS hz with ⟨-, h3⟩ | ⟨-, e3⟩
    · obtain ⟨g, hg, h4⟩ := bind_mem h3
      have eg : g = (σ.curThread, σ) := hg
      rw [eg] at h4
      cases ht
      have ez : z = ((), σ) := h4
      rw [ez]
    · rw [e3]
  rw [ex, ey, fin _ _ _ h2, fin _ _ _ g2]
  exact ⟨hI2, hA2⟩

end

end Fl4Proofs.P4
