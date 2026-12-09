/-
P4 (DESIGN.md §9), X2 W9, x86: **the interrupt entry's integrity is not vacuous** — the witness state `σw := JBootQ.σ1` (P3's
root-thread state: idle TCB/SC, the root TCB on the root SC, the root CNode, empty IRQ nodes, the three global tables) and the
two-label policy `witAag` (`P4/AcWitPol`) satisfy the state-level premises of `kernelEntryIrq_integrity`:
`NR σw` (`VirtWit10.nr_σ1Q`), `SigInv witAag ∅ σw` and `NodesIn ∅ σw` (the state has no notification, no TCB is bound to one, the
IRQ nodes hold only `nullCap`), and the budget premise. Sections: the heap facts, then the premises.
-/
import Fl4Proofs.P4.AcWitPol
import Fl4Proofs.P4.AcEntryIrq
import Fl4Proofs.P3.VirtWit10
import Fl4Proofs.P3.JBootInv

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ

noncomputable section

/-- **The witness state.** -/
abbrev σw : Fl4Spec.State Unit := JBootQ.σ1

theorem tcbCnodeMap_nil (t : Tcb) : tcbCnodeMap t [] = none := by
  unfold tcbCnodeMap
  simp only [Function.update_apply, tcbCnodeIndex]
  repeat rw [if_neg (by decide)]

/-- Every object of `σw` is the root TCB / SC / CNode, or one of `fInitKheap`'s. -/
theorem σw_noNtfn : ∀ p (x : Notification), σw.kheap p ≠ some (.notification x) := by
  intro p x h
  rcases kh1_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h⟩
  · cases e
  · cases e
  · cases e
  · rcases Fl4Proofs.P3.JBoot.fInit_objs (p := p) (o := .notification x) h with e | e | e | e | e | e <;> cases e

/-- Every TCB of `σw` is the root TCB or the idle TCB, neither of which is bound to a notification or yields. -/
theorem σw_tcb : ∀ p (t : Tcb), σw.kheap p = some (.tcb t) →
    t.tcbBoundNotification = none ∧ t.tcbYieldTo = none := by
  intro p t h
  rcases kh1_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h⟩
  · cases e; exact ⟨rfl, rfl⟩
  · cases e
  · cases e
  · obtain ⟨-, rfl⟩ := Fl4Proofs.P3.JBoot.fInit_tcb_of h
    exact ⟨rfl, rfl⟩

/-- The slot `(p, [])` of `σw` holds nothing but `nullCap`. -/
theorem σw_capsNil : ∀ p c, capsOfState σw (p, []) = some c → c = .nullCap := by
  intro p c h
  unfold capsOfState at h
  cases hk : σw.kheap p with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    simp only at h
    rcases kh1_some hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h2⟩
    · subst e; simp [Fl4Spec.capOf, tcbCnodeMap_nil] at h
    · subst e; simp [Fl4Spec.capOf] at h
    · subst e; simp [Fl4Spec.capOf, rootCs] at h
    · rcases Fl4Proofs.P3.JBoot.fInit_objs (p := p) (o := ko) h2 with e | e | e | e | e | e <;> subst e <;>
        simp [Fl4Spec.capOf, tcbCnodeMap_nil, cn0, emptyCnode] at h <;> exact h.symm

theorem σw_nodesIn : NodesIn (∅ : Set ObjRef) σw := by
  intro irq _ cap hc hn
  rw [σw_capsNil _ cap hc] at hn
  cases hn

theorem σw_sigInv : SigInv witAag (∅ : Set ObjRef) σw where
  pas := witAag_refined _
  qb := fun n x q hn => absurd hn (Set.notMem_empty _)
  bs := fun n hn => absurd hn (Set.notMem_empty _)
  bnd := fun t tc n hk hb => by rw [(σw_tcb t tc hk).1] at hb; cases hb


/-! ## `BudgetSuff` after `updateTimeStamp` -/

/-- What `updateTimeStamp` does to the fields `BudgetSuff` reads: the objects and the current context are kept, and the consumed time
grows by `cur - curTime`, where `cur` is what the machine's clock reports. -/
theorem updateTimeStamp_shape {σ : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1) :
    ∃ cur ms', (cur, ms') ∈ (getCurrentTime σ.machineState).1 ∧ x.2.kheap = σ.kheap ∧ x.2.curSc = σ.curSc ∧
      x.2.consumedTime = σ.consumedTime + (cur - σ.curTime) := by
  unfold updateTimeStamp at h
  obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (p, s1) = (σ.curTime, σ) := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨⟨c, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨ms', e2, hm⟩ := doMachineOp_mem h3
  have e2' : s2 = { s1 with machineState := ms' } := e2
  obtain ⟨⟨cn, s3⟩, h5, h6⟩ := bind_mem h4
  have e3 : (cn, s3) = (c - s1.curTime, s2) := pure_mem h5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  obtain ⟨⟨u4, s4⟩, h7, h8⟩ := bind_mem h6
  have e4 : (u4, s4) = ((), { s3 with curTime := c }) := h7
  obtain ⟨-, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨u5, s5⟩, h9, h10⟩ := bind_mem h8
  have e5 : (u5, s5) = ((), { { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) }) := h9
  obtain ⟨-, rfl⟩ := Prod.mk.inj e5
  obtain ⟨⟨dt, s6⟩, h11, h12⟩ := bind_mem h10
  have e6 : (dt, s6) = (({ { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) } : State Unit).domainTime,
      ({ { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) } : State Unit)) := h11
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e6
  refine ⟨c, ms', hm, ?_⟩
  unfold NonDet.when at h12
  split_ifs at h12 with c1 c2
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl, rfl⟩
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl, rfl⟩
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl, rfl⟩

/-- **[P] the platform clock at the witness**: the time the machine reports at the entry is at most `MAX_PERIOD - MIN_BUDGET` ticks
after boot (`curTime = 0`), so the root context's first refill still covers the consumed time. `getCurrentTime` reads the opaque
`timeOracle`; this is the oracle's line (A64: `WClock`). Satisfiable: the zero oracle. -/
def WClockX : Prop :=
  ∀ cur ms', (cur, ms') ∈ (getCurrentTime σw.machineState).1 → cur ≤ MAX_PERIOD - MIN_BUDGET

theorem σw_curTime : σw.curTime = 0 := rfl
theorem σw_consumed : σw.consumedTime = 0 := rfl

theorem σw_budgetSuff (hc : WClockX) : ∀ x ∈ (updateTimeStamp σw).1, BudgetSuff x.2 := by
  intro x hx y hy
  obtain ⟨cur, ms', hm, hk, hs, hcon⟩ := updateTimeStamp_shape hx
  have hcur := hc cur ms' hm
  have hr := (getsThe_mem' hy).1
  have hrS : σw.kheap σw.curSc = some (.schedContext rootScV 0) := kh1_rS
  have e : readObject (Z := Unit) σw.curSc x.2 = some (.schedContext rootScV 0) := by
    show x.2.kheap σw.curSc = _
    rw [hk]; exact hrS
  have hMB := Fl4Proofs.P3.SInvR.minBudget_le_maxPeriod
  have hc' := BitVec.le_def.1 hcur
  have hMB' := BitVec.le_def.1 hMB
  rw [BitVec.toNat_sub] at hc'
  have h1 : ¬ MAX_PERIOD < cur := by
    rw [BitVec.lt_def]; omega
  have h2 : MIN_BUDGET ≤ MAX_PERIOD - cur := by
    rw [BitVec.le_def, BitVec.toNat_sub]; omega
  simp only [readScRefillSufficient, readRefillHead, readSchedContext, hs, hcon, σw_curTime, σw_consumed] at hr
  simp [Bind.bind, ReaderT.bind, Option.bind, e, Lookup.oreturn, Lookup.oassert, Lookup.ofail, rootScV, idleScV, refillHd,
    refillSufficient, refillCapacity, h1, h2] at hr
  rw [hr.symm]
  have the_some : ∀ {α : Type} [Inhabited α] (a : α), the (some a) = a := fun _ => rfl
  simp only [the_some, if_neg h1]
  exact decide_eq_true h2

/-! ## The witness -/

/-- **The named premises of the x86 witness** (A64: `OpaqueWA` / `WClock`), all about opaque platform constants, none refutable or provable
in the theory: the hardware class `X86HwP` (`P4/AcX86Hw`; `X86HwP_consistent` shows its law signature is satisfiable), the clock bound
`WClockX`, and the platform agreement `WitAgree` (the spec's `virtKind` constant is the one FL4's witness arch reports: `virtKind = .none`). -/
structure OpaqueWX : Prop where
  hw : X86HwP
  clk : WClockX
  agree : Fl4Proofs.P3.VirtWit10.WitAgree

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntryIrq_integrity` is not vacuous**: at the root-thread state `σw` and the two-label policy (well formed, refining `σw`, the
subject does not control the bystander), every premise holds together and the entry's integrity follows. Discharged concretely:
`NR σw`, `SigInv witAag ∅ σw`, `NodesIn ∅ σw`, `BudgetSuff` after the timestamp (from `WClockX`), `virtKind = .none` (from `WitAgree`),
the four policy flags (`True`). The reserved/timer/signal paths are exercised only vacuously (no notification in `σw`); a richer
witness is an S3b deliverable (as A64's). -/
theorem wit_irq_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (a' : A) (w : U64) (s : S) :
    witAag.PolicyWf ∧ PasRefined witAag σw ∧ (witAag.subject, Auth.control, true) ∉ witAag.policy ∧
      EntryIntegrityX (st := st) witAag (S3Ev.irq a' w) s σw := by
  haveI := O.hw
  refine ⟨witAag_wf, witAag_refined _, witAag_nontrivial, ?_⟩
  exact kernelEntryIrq_integrity (aag := witAag) (Sg := (∅ : Set ObjRef)) trivial trivial trivial trivial
    ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) a' w s σw Fl4Proofs.P3.VirtWit10.nr_σ1Q
    ⟨⟨σw_sigInv, σw_nodesIn⟩, σw_budgetSuff O.clk⟩

end

end Fl4Proofs.P4
