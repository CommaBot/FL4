/-
P4 (DESIGN.md §9), S2b, AArch64: **the base of the Untyped integrity proofs.**

* `NoEdgeObj`: an object (or its absence) that contributes no policy edge: its slots hold null caps, a TCB is inactive
  with no bound notification, VCPU, run VCPU or scheduling context, a VCPU has no TCB and no run caller, a scheduling
  context no TCB, a notification no scheduling context, a Reply no TCB. Fresh objects (`defaultObject`) and the absence
  of an object (`detype`) are such.
* `PasRefined.of_noEdgeHeap`: replacing objects by such objects keeps `PasRefined` (a retype that overwrites a live
  object only removes edges: no `pspace_no_overlap` is needed).
* `Integrity.of_ownedChange`: a state change whose heap, memory, CDT and originality changes are at addresses and slots
  of the subject's label, and that keeps the rest, is integrity-related (l4v `troa_lrefl` / `tmu_*` for the owner).

No premises.
-/
import Fl4ProofsA64.P4.AcCsDecodeInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ## Objects without policy edges -/

/-- An object that contributes no edge to `StateObjsToPolicy` (module docstring). -/
def NoEdgeObj : Option KernelObject → Prop
  | none => True
  | some ko =>
    (∀ idx cap, capOf ko idx = some cap → cap = .nullCap) ∧
    (∀ t, ko = .tcb t → tcbStToAuth t.tcbState = ∅ ∧ t.tcbBoundNotification = none ∧ t.tcbArch.tcbVcpu = none ∧
      t.tcbExt.tcbRunVcpu = none ∧ t.tcbSchedContext = none) ∧
    (∀ vc, ko = .archObj (.vcpu vc) → vc.vcpuTcb = none ∧ vc.vcpuExt.runCaller = none) ∧
    (∀ sc n, ko = .schedContext sc n → sc.scTcb = none) ∧
    (∀ n, ko = .notification n → n.ntfnSc = none) ∧
    (∀ r, ko = .reply r → r.replyTcb = none)

theorem NoEdgeObj.none : NoEdgeObj none := trivial

/-- `PasRefined` after replacing objects by no-edge objects. -/
theorem PasRefined.of_noEdgeHeap {σ σ' : State Z} (hp : PasRefined aag σ)
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x))
    (hdom : ∀ x t, σ'.kheap x ≠ σ.kheap x → σ'.kheap x = some (.tcb t) → aag.objAbs x ∈ aag.domainAbs t.tcbDomain)
    (hc : σ'.cdt = σ.cdt) (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : PasRefined aag σ' where
  wf := hp.wf
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t h => by
    by_cases he : σ'.kheap p = σ.kheap p
    · exact hp.domMap p t (he ▸ h)
    · exact hdom p t he h
  objs := fun x a y h => by
    have caps : ∀ ptr cap, capsOfState σ' ptr = some cap → capsOfState σ ptr = some cap ∨ cap = .nullCap := by
      intro ptr cap hc'
      by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
      · left; unfold capsOfState at hc' ⊢; rw [← he]; exact hc'
      · right
        have hn := hk _ he
        unfold capsOfState at hc'
        cases hko : σ'.kheap ptr.1 with
        | none => rw [hko] at hc'; simp at hc'
        | some ko =>
          rw [hko] at hc'
          rw [hko] at hn
          exact hn.1 _ _ hc'
    have tcbs : ∀ o t, tcbOf σ' o = some t → tcbOf σ o = some t ∨
        (tcbStToAuth t.tcbState = ∅ ∧ t.tcbBoundNotification = none ∧ t.tcbArch.tcbVcpu = none ∧
          t.tcbExt.tcbRunVcpu = none ∧ t.tcbSchedContext = none) := by
      intro o t ht
      by_cases he : σ'.kheap o = σ.kheap o
      · left; unfold tcbOf at ht ⊢; rw [← he]; exact ht
      · right
        have hn := hk _ he
        unfold tcbOf at ht
        cases hko : σ'.kheap o with
        | none => rw [hko] at ht; simp at ht
        | some ko =>
          rw [hko] at ht hn
          cases ko <;> simp at ht
          rename_i t0
          subst ht
          exact hn.2.1 _ rfl
    have objk : ∀ o ob, σ'.kheap o = some ob → σ.kheap o = some ob ∨ NoEdgeObj (some ob) := by
      intro o ob ho
      by_cases he : σ'.kheap o = σ.kheap o
      · left; rw [← he]; exact ho
      · right; have := hk _ he; rw [ho] at this; exact this
    cases h with
    | caps ptr cap _ _ h1 h2 h3 =>
      rcases caps ptr cap h1 with h1' | rfl
      · exact hp.objs _ _ _ (.caps ptr cap y a h1' h2 h3)
      · simp [objRefsAc, objRefs] at h2
    | untyped ptr cap _ h1 h2 =>
      rcases caps ptr cap h1 with h1' | rfl
      · exact hp.objs _ _ _ (.untyped ptr cap y h1' h2)
      · simp [untypedRange] at h2
    | threadSt _ _ st _ h1 h2 =>
      obtain ⟨t', ht', hst⟩ : ∃ t', tcbOf σ' x = some t' ∧ t'.tcbState = st := by
        simpa [tcbStates, Option.map_eq_some_iff] using h1
      rcases tcbs x t' ht' with h3 | h3
      · exact hp.objs _ _ _ (.threadSt x y st a (by simp [tcbStates, h3, hst]) h2)
      · rw [← hst, h3.1] at h2; simp at h2
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      rcases tcbs x t' ht' with h3 | h3
      · exact hp.objs _ _ _ (.bound x y a ⟨t', h3, hb⟩ h2)
      · rw [h3.2.1] at hb; simp at hb
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' (hc ▸ h1))
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' (hc ▸ h1))
    | hrefTcb _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases tcbs x x' hx with h3 | h3
      · exact hp.objs _ _ _ (.hrefTcb x y ⟨x', h3, hv⟩)
      · rw [h3.2.2.1] at hv; simp at hv
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      rcases objk x _ hvc with h3 | h3
      · exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc, h3, ht⟩)
      · rw [h3.2.2.1 vc rfl |>.1] at ht; simp at ht
    | runTcb _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases tcbs x x' hx with h3 | h3
      · exact hp.objs _ _ _ (.runTcb x y ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.1] at hv; simp at hv
    | runVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      rcases objk x _ hvc with h3 | h3
      · exact hp.objs _ _ _ (.runVcpu x y ⟨vc, h3, ht⟩)
      · rw [h3.2.2.1 vc rfl |>.2] at ht; simp at ht
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      rcases objk x _ hs with h3 | h3
      · exact hp.objs _ _ _ (.scTcb x y ⟨s0, n, h3, ht⟩)
      · rw [h3.2.2.2.1 s0 n rfl] at ht; simp at ht
    | tcbSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases tcbs y x' hx with h3 | h3
      · exact hp.objs _ _ _ (.tcbSc y x ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.2] at hv; simp at hv
    | ntfnSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases objk x _ hx with h3 | h3
      · exact hp.objs _ _ _ (.ntfnSc x y ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.2.1 x' rfl] at hv; simp at hv
    | replyCapTcb ptr r _ h1 =>
      obtain ⟨r', hcap, rep, hkk, ht⟩ := h1
      rcases caps ptr _ hcap with h1' | h1'
      · rcases objk r _ hkk with h3 | h3
        · exact hp.objs _ _ _ (.replyCapTcb ptr r _ ⟨r', h1', rep, h3, ht⟩)
        · rw [h3.2.2.2.2.2 rep rfl] at ht; simp at ht
      · cases h1'
  asids := fun l a l' h => hp.asids l a l' (by
    cases h with
    | asid ptr ac asid h1 h2 =>
      by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
      · exact .asid ptr ac asid (by unfold capsOfState at h1 ⊢; rw [← he]; exact h1) h2
      · exfalso
        have hn := hk _ he
        unfold capsOfState at h1
        cases hko : σ'.kheap ptr.1 with
        | none => rw [hko] at h1; simp at h1
        | some ko =>
          rw [hko] at h1 hn
          have := hn.1 _ _ h1
          cases this
    | pool asid pp h1 h2 => exact .pool asid pp (by simpa [ha] using h1) h2)
  irqs := fun l a l' h => hp.irqs l a l' (by
    cases h with
    | controlled ptr cap irq h1 h2 =>
      by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
      · exact .controlled ptr cap irq (by unfold capsOfState at h1 ⊢; rw [← he]; exact h1) h2
      · exfalso
        have hn := hk _ he
        unfold capsOfState at h1
        cases hko : σ'.kheap ptr.1 with
        | none => rw [hko] at h1; simp at h1
        | some ko =>
          rw [hko] at h1 hn
          have := hn.1 _ _ h1
          subst this
          simp [capIrqsControlled] at h2)

/-! ## Integrity of an owned change -/

theorem Integrity.of_ownedChange {σ σ' : State Z}
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → aag.objAbs x = aag.subject)
    (hmem : ∀ x, σ'.machineState.underlyingMemory x ≠ σ.machineState.underlyingMemory x →
      aag.objAbs x = aag.subject)
    (hdev : σ'.machineState.deviceState = σ.machineState.deviceState)
    (hvcpu : σ'.machineState.vcpuState = σ.machineState.vcpuState)
    (hfpu : σ'.machineState.fpuState = σ.machineState.fpuState)
    (hirq : σ'.interruptIrqNode = σ.interruptIrqNode) (his : σ'.interruptStates = σ.interruptStates)
    (hrq : σ'.readyQueues = σ.readyQueues) (hrl : σ'.releaseQueue = σ.releaseQueue)
    (ha : σ'.archState = σ.archState)
    (hcdt : ∀ q, (σ'.cdt q ≠ σ.cdt q ∨ σ'.isOriginalCap q ≠ σ.isOriginalCap q) → aag.objAbs q.1 = aag.subject) :
    Integrity aag σ σ' where
  obj x := by
    by_cases he : σ'.kheap x = σ.kheap x
    · rw [he]
    · exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ (show aag.objAbs x ∈ ({aag.subject} : Set L) by
        rw [hk x he]; rfl))
  cdt q := by
    by_cases h : σ'.cdt q = σ.cdt q ∧ σ'.isOriginalCap q = σ.isOriginalCap q
    · exact Or.inl (by simp only [cdtView, h.1, h.2])
    · right
      have : σ'.cdt q ≠ σ.cdt q ∨ σ'.isOriginalCap q ≠ σ.isOriginalCap q := by tauto
      exact ⟨q, Relation.ReflTransGen.refl, show aag.objAbs q.1 ∈ ({aag.subject} : Set L) by
        rw [hcdt q this]; rfl⟩
  irq i := by rw [hirq, his]; exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [hrq]; exact IntegrityRq.refl _ _ _ _
  relq := by rw [hrl]; exact IntegrityRelQ.refl _ _ _ _
  mem x := by
    by_cases he : σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x
    · exact .orefl he.symm
    · exact .lrefl (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [hmem x he]; rfl)
  dev x := .orefl (by rw [hdev])
  asids x a := by
    refine ⟨fun h => absurd (by rw [ha]) h, fun hn pool hy => ?_⟩
    have heq : σ'.kheap x = σ.kheap x := by
      by_contra hne
      exact hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [hk x hne]; rfl)
    refine ⟨⟨pool, by rw [heq]; exact hy⟩, fun pool' h hne => ?_⟩
    rw [heq, hy] at h
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
    exact absurd h hne
  hyp x := by
    refine ⟨by rw [ha], fun hn => ?_⟩
    have heq : σ'.kheap x = σ.kheap x := by
      by_contra hne
      exact hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [hk x hne]; rfl)
    have hv : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, heq]
    rw [hv, ha, hvcpu]
    exact ⟨rfl, rfl⟩
  fpu x := fun hn => by
    have heq : σ'.kheap x = σ.kheap x := by
      by_contra hne
      exact hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [hk x hne]; rfl)
    have : tcbOf σ' x = tcbOf σ x := by simp [tcbOf, heq]
    simp [fpuOfState, this, hfpu]

end

end Fl4ProofsA64.P4
