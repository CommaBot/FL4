/-
P4 (DESIGN.md §9), S1, AArch64: **charge frames.** `FrameC σ σ'`: `σ'` agrees with `σ` on everything `Integrity` and
`PasRefined` see, except that scheduling contexts may change their refill list, consumed time and refill maximum
(`ChargeEq`: every other field is kept). Under `mayEditReadyQueues` such a step is one `scCharge` atomic step per
object, so it is integrity-neutral (`Integrity.of_frameC`) and keeps `PasRefined` (`PasRefined.of_frameC`: caps, thread
states and the scheduling-context links are untouched). `FCOp m` says every outcome of `m` is such a step; it is closed
under the monad combinators, which turns the whole scheduler (queues, scheduler action, refills, time) into one
structural check per function (`IV.ofFC`).
No premises beyond `mayEditReadyQueues`.
-/
import Fl4Proofs.P4.AcHist

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type}  {aag : PASX L}
variable {ioAbs : Fl4Spec.IoPort → L}

/-- Two scheduling contexts that differ at most in refills, consumed time and refill maximum. -/
def ChargeEq (sc sc' : SchedContext) : Prop :=
  sc'.scPeriod = sc.scPeriod ∧ sc'.scBudget = sc.scBudget ∧ sc'.scTcb = sc.scTcb ∧ sc'.scNtfn = sc.scNtfn ∧
  sc'.scBadge = sc.scBadge ∧ sc'.scYieldFrom = sc.scYieldFrom ∧ sc'.scReplies = sc.scReplies ∧
  sc'.scSporadic = sc.scSporadic

theorem ChargeEq.refl (sc : SchedContext) : ChargeEq sc sc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ChargeEq.trans {a b c : SchedContext} (h1 : ChargeEq a b) (h2 : ChargeEq b c) : ChargeEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

/-- An object changed by a charge: a scheduling context with `ChargeEq` fields. -/
def ChargeUpd (ko ko' : Option KernelObject) : Prop :=
  ∃ sc n sc', ko = some (.schedContext sc n) ∧ ko' = some (.schedContext sc' n) ∧ ChargeEq sc sc'

structure FrameC (σ σ' : State Z) : Prop where
  kheap : ∀ x, σ'.kheap x = σ.kheap x ∨ ChargeUpd (σ.kheap x) (σ'.kheap x)
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  machine : MachineKeep σ.machineState σ'.machineState
  arch : σ'.archState = σ.archState

theorem FrameC.refl (σ : State Z) : FrameC σ σ :=
  ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩

theorem FrameC.trans {σ σ' σ'' : State Z} (h1 : FrameC σ σ') (h2 : FrameC σ' σ'') : FrameC σ σ'' := by
  refine ⟨fun x => ?_, h2.cdt.trans h1.cdt, h2.orig.trans h1.orig, h2.irqNode.trans h1.irqNode,
    h2.irqState.trans h1.irqState, h1.machine.trans h2.machine, h2.arch.trans h1.arch⟩
  rcases h1.kheap x with e1 | ⟨sc, n, sc', a1, b1, c1⟩
  · rcases h2.kheap x with e2 | u2
    · exact Or.inl (e2.trans e1)
    · rw [e1] at u2; exact Or.inr u2
  · rcases h2.kheap x with e2 | ⟨sc2, n2, sc3, a2, b2, c2⟩
    · exact Or.inr ⟨sc, n, sc', a1, by rw [e2]; exact b1, c1⟩
    · rw [b1] at a2
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at a2
      obtain ⟨rfl, rfl⟩ := a2
      exact Or.inr ⟨sc, n, sc3, a1, b2, c1.trans c2⟩

/-- `IsSc`: a scheduling-context object. -/
def IsSc (ko : KernelObject) : Prop := ∃ sc n, ko = .schedContext sc n

theorem FrameC.back {σ σ' : State Z} (h : FrameC σ σ') {x : ObjRef} {ko : KernelObject}
    (hk : σ'.kheap x = some ko) (hn : ¬ IsSc ko) : σ.kheap x = some ko := by
  rcases h.kheap x with e | ⟨sc, n, sc', a, b, c⟩
  · rw [e] at hk; exact hk
  · rw [hk] at b
    exact absurd ⟨sc', n, (Option.some.inj b)⟩ hn

theorem FrameC.fwd {σ σ' : State Z} (h : FrameC σ σ') {x : ObjRef} {ko : KernelObject}
    (hk : σ.kheap x = some ko) (hn : ¬ IsSc ko) : σ'.kheap x = some ko := by
  rcases h.kheap x with e | ⟨sc, n, sc', a, b, c⟩
  · rw [e]; exact hk
  · rw [hk] at a
    exact absurd ⟨sc, n, (Option.some.inj a)⟩ hn

theorem FrameC.scFwd {σ σ' : State Z} (h : FrameC σ σ') {x : ObjRef} {s : SchedContext} {n : Nat}
    (hk : σ.kheap x = some (.schedContext s n)) : ∃ s', σ'.kheap x = some (.schedContext s' n) := by
  rcases h.kheap x with e | ⟨sc, n0, sc', a, b, c⟩
  · exact ⟨s, by rw [e]; exact hk⟩
  · rw [hk] at a
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at a
    obtain ⟨rfl, rfl⟩ := a
    exact ⟨sc', b⟩

theorem FrameC.sc {σ σ' : State Z} (h : FrameC σ σ') {x : ObjRef} {s : SchedContext} {n : Nat}
    (hk : σ'.kheap x = some (.schedContext s n)) :
    ∃ s0, σ.kheap x = some (.schedContext s0 n) ∧ ChargeEq s0 s := by
  rcases h.kheap x with e | ⟨sc, n0, sc', a, b, c⟩
  · exact ⟨s, by rw [← e]; exact hk, ChargeEq.refl _⟩
  · rw [hk] at b
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at b
    obtain ⟨rfl, rfl⟩ := b
    exact ⟨sc, a, c⟩

theorem ChargeEq.eq_with {sc sc' : SchedContext} (h : ChargeEq sc sc') :
    sc' = { sc with scRefills := sc'.scRefills, scConsumed := sc'.scConsumed, scRefillMax := sc'.scRefillMax } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases sc; cases sc'
  simp_all

/-! ### Integrity of a charge frame -/

theorem Integrity.of_frameC {σ σ' : State Z} (h : FrameC σ σ') (hm : aag.mayEditReadyQueues) :
    Integrity aag ioAbs σ σ' where
  obj x := by
    rcases h.kheap x with e | ⟨sc, n, sc', a, b, c⟩
    · rw [e] <;> exact IntegrityObj.refl _ _
    · rw [a, b]
      refine Relation.ReflTransGen.single ?_
      have := IntegrityAtomic.scCharge (aag := aag) (activate := aag.mayActivate) (subjects := {aag.subject})
        (l := aag.objAbs x) sc n sc'.scRefills sc'.scConsumed sc'.scRefillMax hm
      rw [← c.eq_with] at this
      exact this
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := Or.inl hm
  relq := Or.inl hm
  mem x := .orefl (by rw [h.machine.mem])
  dev x := .orefl (by rw [h.machine.dev])
  asids x a := by
    unfold IntegrityAsids
    rw [h.arch]
    refine ⟨fun hh => absurd rfl hh, fun _ pool hy => ?_⟩
    have hk' : σ'.kheap x = some (.archObj (.asidPool pool)) := h.fwd hy (by rintro ⟨sc, n, e⟩; cases e)
    exact ⟨⟨pool, hk'⟩, fun pool' hh hne => by
      rw [hk'] at hh
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at hh
      exact absurd hh hne⟩
  hyp x := by
    refine ⟨by rw [h.arch], fun _ => ?_⟩
    have hv : vcpuAt σ' x = vcpuAt σ x := by
      unfold vcpuAt
      rcases h.kheap x with e | ⟨sc, n, sc', a, b, c⟩
      · rw [e]
      · rw [a, b]
    rw [hv, h.arch, h.machine.vcpu]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    rw [fpuOfState_eq, fpuOfState_eq, h.machine.fpu]
    rcases h.kheap x with e | ⟨sc, n, sc', a, b, c⟩
    · rw [e]
    · rw [a, b]; simp [objFpu]

end

end Fl4Proofs.P4
