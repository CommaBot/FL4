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
    (∀ sc n, ko = .schedContext sc n → sc.scTcb = none ∧ sc.scYieldFrom = none) ∧
    (∀ n, ko = .notification n → n.ntfnSc = none) ∧
    (∀ r, ko = .reply r → r.replyTcb = none) ∧
    (∀ sc n, ko = .schedContext sc n → ∀ r, r ∉ sc.scReplies) ∧
    (∀ e, PteIn ko e → e = .invalidPTE) ∧ (∀ r, ¬ PoolEnt ko r)

theorem NoEdgeObj.none : NoEdgeObj none := trivial

/-- A VCPU replaced by one with the same TCB link and no run-caller (`vcpu::init` on a retyped VCPU): it asks for
no edge the old one did not. -/
def VcSub (σ : State Z) (x : ObjRef) (ob : Option KernelObject) : Prop :=
  ∃ vc vc', σ.kheap x = some (.archObj (.vcpu vc)) ∧ ob = some (.archObj (.vcpu vc')) ∧
    vc'.vcpuTcb = vc.vcpuTcb ∧ vc'.vcpuExt.runCaller = none

/-- An object with an edge or a pool entry is not one `of_noEdgeHeap` replaced. -/
theorem noEdge_unchanged {σ σ' : State Z}
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x) ∨ VcSub σ x (σ'.kheap x))
    {q : ObjRef} {ko : KernelObject} (h : σ'.kheap q = some ko)
    (hv : (∃ r, PoolEnt ko r) ∨ ∃ e, PteIn ko e ∧ e ≠ .invalidPTE) : σ.kheap q = some ko := by
  by_contra hne
  have he : σ'.kheap q ≠ σ.kheap q := by rw [h]; exact fun e => hne e.symm
  rcases hk q he with h1 | ⟨vc, vc', -, h2, -⟩
  · rw [h] at h1
    rcases hv with ⟨r, hr⟩ | ⟨e, he', hne'⟩
    · exact h1.2.2.2.2.2.2.2.2 r hr
    · exact hne' (h1.2.2.2.2.2.2.2.1 e he')
  · rw [h] at h2
    cases h2
    rcases hv with ⟨r, hr⟩ | ⟨e, he', -⟩ <;> simp [PoolEnt, PteIn] at *

/-- **`stateVrefs` after replacing objects by no-edge objects**: a changed object contributes no edge, and a
path of the new state only passes through unchanged objects. -/
theorem stateVrefs_subset_noEdge {σ σ' : State Z}
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x) ∨ VcSub σ x (σ'.kheap x))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (q : ObjRef) :
    stateVrefs σ' q ⊆ stateVrefs σ q := by
  have key : ∀ q sh, VsReach σ' q sh → σ'.kheap q = σ.kheap q → VsReach σ q sh := by
    intro q sh hr
    induction hr with
    | pool hi p f hp hf => intro hu; exact .pool hi p f (by rw [← ha]; exact hp) (by rw [← hu]; exact hf)
    | root pl sh0 r ko0 hr' hk' hpe ih =>
      intro hu
      have hu' := noEdge_unchanged hk hk' (Or.inl ⟨r, hpe⟩)
      have := ih (by rw [hk', hu'])
      rw [hu]
      exact .root pl sh0 r ko0 this hu' hpe
    | child q0 sh0 ko e p hr' hk' hpe ht2 hsh hp ih =>
      intro _
      have hne : e ≠ .invalidPTE := by rintro rfl; simp [PTE.isPageTablePTE] at ht2
      have hu' := noEdge_unchanged hk hk' (Or.inr ⟨e, hpe, hne⟩)
      exact .child q0 sh0 ko e p (ih (by rw [hk', hu'])) hu' hpe ht2 hsh hp
  rintro x ⟨sh, ko, hr, hq, hx⟩
  by_cases hqe : σ'.kheap q = σ.kheap q
  · exact ⟨sh, ko, key q sh hr hqe, hqe ▸ hq, hx⟩
  · exfalso
    have h1 := hk q hqe
    simp only [VsEdge, Set.mem_setOf_eq] at hx
    rw [hq] at h1
    rcases h1 with h1 | ⟨vc, vc', -, h2, -⟩
    · rcases hx with ⟨r, hr', -⟩ | ⟨e, he, -, hc⟩
      · exact h1.2.2.2.2.2.2.2.2 r hr'
      · have e0 := h1.2.2.2.2.2.2.2.1 e he
        subst e0
        rcases hc with ⟨pa, sm, ab, rt, h, -⟩ | ⟨h, -⟩ <;> simp_all [PTE.isPageTablePTE]
    · cases h2
      rcases hx with ⟨r, hr', -⟩ | ⟨e, he, -⟩ <;> simp [PoolEnt, PteIn] at *

theorem noEdge_nonVcpu {σ σ' : State Z}
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x) ∨ VcSub σ x (σ'.kheap x)) :
    ∀ o ko, σ'.kheap o ≠ σ.kheap o → σ'.kheap o = some ko → (∀ vc, ko ≠ .archObj (.vcpu vc)) →
      NoEdgeObj (some ko) := by
  intro o ko he hko hnv
  rcases hk o he with h1 | ⟨vc, vc', -, h2, -⟩
  · rw [hko] at h1; exact h1
  · rw [hko] at h2; exact absurd (Option.some.inj h2) (hnv vc')

theorem noEdge_caps {σ σ' : State Z}
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x) ∨ VcSub σ x (σ'.kheap x)) :
    ∀ ptr cap, capsOfState σ' ptr = some cap → capsOfState σ ptr = some cap ∨ cap = .nullCap := by
  have hkN := noEdge_nonVcpu hk
  intro ptr cap hc'
  by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
  · left; unfold capsOfState at hc' ⊢; rw [← he]; exact hc'
  · right
    unfold capsOfState at hc'
    cases hko : σ'.kheap ptr.1 with
    | none => rw [hko] at hc'; simp at hc'
    | some ko =>
      rw [hko] at hc'
      by_cases hv : ∃ vc, ko = .archObj (.vcpu vc)
      · obtain ⟨vc, rfl⟩ := hv; simp [capOf] at hc'
      · exact (hkN _ ko he hko (fun vc h => hv ⟨vc, h⟩)).1 _ _ hc'

/-- `PasRefined` after replacing objects by no-edge objects. -/
theorem PasRefined.of_noEdgeHeap {σ σ' : State Z} (hp : PasRefined aag σ)
    (hk : ∀ x, σ'.kheap x ≠ σ.kheap x → NoEdgeObj (σ'.kheap x) ∨ VcSub σ x (σ'.kheap x))
    (hdom : ∀ x t, σ'.kheap x ≠ σ.kheap x → σ'.kheap x = some (.tcb t) → aag.objAbs x ∈ aag.domainAbs t.tcbDomain)
    (hc : σ'.cdt = σ.cdt) (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : PasRefined aag σ' where
  wf := hp.wf
  replyCapLabel := fun sl r rr h => by
    rcases noEdge_caps hk sl _ h with h1 | h1
    · exact hp.replyCapLabel sl r rr h1
    · cases h1
  replyGrantLabel := fun sl r rr h hg => by
    rcases noEdge_caps hk sl _ h with h1 | h1
    · exact hp.replyGrantLabel sl r rr h1 hg
    · cases h1
  recvReplyLabel := fun t x ep r pl h hst => by
    by_cases he : σ'.kheap t = σ.kheap t
    · exact hp.recvReplyLabel t x ep r pl (he ▸ h) hst
    · exfalso
      have hn := noEdge_nonVcpu hk t _ he h (fun vc h' => by cases h')
      have := hn.2.1 x rfl
      rw [hst] at this
      have hm : (ep, Auth.receive) ∈ tcbStToAuth (.blockedOnReceive ep (some r) pl) := Or.inl rfl
      rw [this.1] at hm
      simp at hm
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t h => by
    by_cases he : σ'.kheap p = σ.kheap p
    · exact hp.domMap p t (he ▸ h)
    · exact hdom p t he h
  objs := fun x a y h => by
    have hkN := noEdge_nonVcpu hk
    have caps := noEdge_caps hk
    have tcbs : ∀ o t, tcbOf σ' o = some t → tcbOf σ o = some t ∨
        (tcbStToAuth t.tcbState = ∅ ∧ t.tcbBoundNotification = none ∧ t.tcbArch.tcbVcpu = none ∧
          t.tcbExt.tcbRunVcpu = none ∧ t.tcbSchedContext = none) := by
      intro o t ht
      by_cases he : σ'.kheap o = σ.kheap o
      · left; unfold tcbOf at ht ⊢; rw [← he]; exact ht
      · right
        unfold tcbOf at ht
        cases hko : σ'.kheap o with
        | none => rw [hko] at ht; simp at ht
        | some ko =>
          rw [hko] at ht
          cases ko <;> simp at ht
          rename_i t0
          subst ht
          exact (hkN _ (.tcb t0) he hko (fun vc h => by cases h)).2.1 _ rfl
    have objk : ∀ o ob, σ'.kheap o = some ob →
        σ.kheap o = some ob ∨ NoEdgeObj (some ob) ∨ VcSub σ o (some ob) := by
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
      rcases objk x _ hvc with h3 | h3 | ⟨vc0, vc1, ho, hk1, hs1⟩
      · exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc, h3, ht⟩)
      · rw [h3.2.2.1 vc rfl |>.1] at ht; simp at ht
      · have e : vc1 = vc := by
          have := Option.some.inj hk1.symm
          simp only [KernelObject.archObj.injEq, ArchKernelObj.vcpu.injEq] at this
          exact this
        subst e
        exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc0, ho, by rw [← hs1.1]; exact ht⟩)
    | runTcb _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases tcbs x x' hx with h3 | h3
      · exact hp.objs _ _ _ (.runTcb x y ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.1] at hv; simp at hv
    | runVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      rcases objk x _ hvc with h3 | h3 | ⟨vc0, vc1, ho, hk1, hs1⟩
      · exact hp.objs _ _ _ (.runVcpu x y ⟨vc, h3, ht⟩)
      · rw [h3.2.2.1 vc rfl |>.2] at ht; simp at ht
      · have e : vc1 = vc := by
          have := Option.some.inj hk1.symm
          simp only [KernelObject.archObj.injEq, ArchKernelObj.vcpu.injEq] at this
          exact this
        subst e
        rw [hs1.2] at ht; simp at ht
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      rcases objk x _ hs with h3 | h3 | ⟨_, _, _, hk1, _⟩
      · exact hp.objs _ _ _ (.scTcb x y ⟨s0, n, h3, ht⟩)
      · rw [(h3.2.2.2.1 s0 n rfl).1] at ht; simp at ht
      · simp at hk1
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      rcases objk x _ hs with h3 | h3 | ⟨_, _, _, hk1, _⟩
      · exact hp.objs _ _ _ (.scYieldFrom x y ⟨s0, n, h3, ht⟩)
      · rw [(h3.2.2.2.1 s0 n rfl).2] at ht; simp at ht
      · simp at hk1
    | tcbSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases tcbs y x' hx with h3 | h3
      · exact hp.objs _ _ _ (.tcbSc y x ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.2] at hv; simp at hv
    | ntfnSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      rcases objk x _ hx with h3 | h3 | ⟨_, _, _, hk1, _⟩
      · exact hp.objs _ _ _ (.ntfnSc x y ⟨x', h3, hv⟩)
      · rw [h3.2.2.2.2.1 x' rfl] at hv; simp at hv
      · simp at hk1
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref _ _ _ (stateVrefs_subset_noEdge hk ha _ h1))
    | scReply _ _ h1 =>
      obtain ⟨s0, n, hs, hr⟩ := h1
      rcases objk x _ hs with h3 | h3 | ⟨_, _, _, hk1, _⟩
      · exact hp.objs _ _ _ (.scReply x y ⟨s0, n, h3, hr⟩)
      · exact absurd hr (h3.2.2.2.2.2.2.1 s0 n rfl y)
      · simp at hk1
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      rcases objk _ _ hkk with h3 | h3 | ⟨_, _, _, hk1, _⟩
      · exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, h3, ht⟩)
      · rw [h3.2.2.2.2.2.1 rep rfl] at ht; simp at ht
      · simp at hk1
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha', rep, hkk, ht⟩ := h1
      rcases caps ptr _ hcap with h1' | h1'
      · rcases objk r _ hkk with h3 | h3 | ⟨_, _, _, hk1, _⟩
        · exact hp.objs _ _ _ (.replyCapTcb ptr r _ a ⟨r', h1', ha', rep, h3, ht⟩)
        · rw [h3.2.2.2.2.2.1 rep rfl] at ht; simp at ht
        · simp at hk1
      · cases h1'
  asids := fun l a l' h => hp.asids l a l' (by
    cases h with
    | asid ptr ac asid h1 h2 =>
      by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
      · exact .asid ptr ac asid (by unfold capsOfState at h1 ⊢; rw [← he]; exact h1) h2
      · exfalso
        unfold capsOfState at h1
        cases hko : σ'.kheap ptr.1 with
        | none => rw [hko] at h1; simp at h1
        | some ko =>
          rw [hko] at h1
          by_cases hv : ∃ vc, ko = .archObj (.vcpu vc)
          · obtain ⟨vc, rfl⟩ := hv; simp [capOf] at h1
          · have := (noEdge_nonVcpu hk _ ko he hko (fun vc h => hv ⟨vc, h⟩)).1 _ _ h1
            cases this
    | pool asid pp h1 h2 => exact .pool asid pp (by simpa [ha] using h1) h2
    | lookup asid pp root h1 h2 =>
      obtain ⟨f, hf, he⟩ := h2
      exact .lookup asid pp root (by rw [← ha]; exact h1)
        ⟨f, noEdge_unchanged hk hf (Or.inl ⟨root, asidLowBitsOf asid, he⟩), he⟩)
  irqs := fun l a l' h => hp.irqs l a l' (by
    cases h with
    | controlled ptr cap irq h1 h2 =>
      by_cases he : σ'.kheap ptr.1 = σ.kheap ptr.1
      · exact .controlled ptr cap irq (by unfold capsOfState at h1 ⊢; rw [← he]; exact h1) h2
      · exfalso
        unfold capsOfState at h1
        cases hko : σ'.kheap ptr.1 with
        | none => rw [hko] at h1; simp at h1
        | some ko =>
          rw [hko] at h1
          by_cases hv : ∃ vc, ko = .archObj (.vcpu vc)
          · obtain ⟨vc, rfl⟩ := hv; simp [capOf] at h1
          · have := (noEdge_nonVcpu hk _ ko he hko (fun vc h => hv ⟨vc, h⟩)).1 _ _ h1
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
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun hn => by
    have heq : σ'.kheap x = σ.kheap x := by
      by_contra hne
      exact hn (show aag.objAbs x ∈ ({aag.subject} : Set L) by rw [hk x hne]; rfl)
    have : tcbOf σ' x = tcbOf σ x := by simp [tcbOf, heq]
    simp [fpuOfState, this, hfpu]

end

end Fl4ProofsA64.P4
