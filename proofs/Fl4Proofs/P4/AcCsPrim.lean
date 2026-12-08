/-
P4 (DESIGN.md §9), S2a, AArch64: **the CSpace primitives keep `Integrity` and `PasRefined`**: `setCap`,
`setUntypedCapAsFull`, the CDT / originality / extended-state updates, and `capInsert`.

Authority premises (l4v `authorised_cnode_inv`): the source and destination slots are in objects of the subject's label
(`aag.objAbs _ = aag.subject`); the cap inserted is authority-derived from the cap in the source slot (`AuthDerived`).
No other premises.
-/
import Fl4Proofs.P4.AcCsMon

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-! ## Integrity and `PasRefined` of a CDT / originality / extended-state change -/

/-- A state change that keeps everything `Integrity` reads except the CDT and the originality bits, and moves those
only at slots of the subject's own objects. -/
theorem Integrity.of_keep {σ σ' : State Z} (hk : σ'.kheap = σ.kheap) (hirq : σ'.interruptIrqNode = σ.interruptIrqNode)
    (his : σ'.interruptStates = σ.interruptStates) (hrq : σ'.readyQueues = σ.readyQueues)
    (hrl : σ'.releaseQueue = σ.releaseQueue) (hm : MachineKeep σ.machineState σ'.machineState)
    (ha : σ'.archState = σ.archState)
    (hown : ∀ q, (σ'.cdt q ≠ σ.cdt q ∨ σ'.isOriginalCap q ≠ σ.isOriginalCap q) → aag.objAbs q.1 = aag.subject) :
    Integrity aag σ σ' where
  obj x := by rw [hk]
  cdt q := by
    by_cases h : σ'.cdt q = σ.cdt q ∧ σ'.isOriginalCap q = σ.isOriginalCap q
    · exact Or.inl (by simp only [cdtView, h.1, h.2])
    · right
      have : σ'.cdt q ≠ σ.cdt q ∨ σ'.isOriginalCap q ≠ σ.isOriginalCap q := by tauto
      exact ⟨q, Relation.ReflTransGen.refl, show aag.objAbs q.1 ∈ ({aag.subject} : Set L) by rw [hown q this]; rfl⟩
  irq i := by rw [hirq, his]; exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [hrq]; exact IntegrityRq.refl _ _ _ _
  relq := by rw [hrl]; exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [hm.mem])
  dev x := .orefl (by rw [hm.dev])
  asids x a := IntegrityAsids.of_eq hk ha x a
  hyp x := fun _ v hv => by
    have e : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, hk]
    rw [e]; exact Or.inl hv
  fpu x := fun _ => by
    refine fpuOfState_congr ?_ (by rw [ha]) hm.fpu
    have : tcbOf σ' x = tcbOf σ x := by simp [tcbOf, hk]
    rw [this]
  io q := Or.inl (by rw [ha])

/-- The policy edge a CDT link `slot ← slot'` asks for. -/
def CdtEdgeOk (aag : PASX L) (slot slot' : CslotPtr) : Prop :=
  (aag.objAbs slot.1, .control, aag.objAbs slot'.1) ∈ aag.policy ∧
  (aag.objAbs slot.1, .deleteDerived, aag.objAbs slot'.1) ∈ aag.policy

/-- A link between objects labelled like the ends of an old link. -/
theorem CdtEdgeOk.old {σ : State Z} (hp : PasRefined aag σ) {s0 s0' slot slot' : CslotPtr} (h : σ.cdt s0' = some s0)
    (e1 : aag.objAbs s0.1 = aag.objAbs slot.1) (e2 : aag.objAbs s0'.1 = aag.objAbs slot'.1) : CdtEdgeOk aag slot slot' := by
  unfold CdtEdgeOk
  rw [← e1, ← e2]
  exact ⟨hp.objs _ _ _ (.cdt s0 s0' h), hp.objs _ _ _ (.cdtDel s0 s0' h)⟩

/-- A link between two objects of the subject's label. -/
theorem CdtEdgeOk.owned {σ : State Z} (hp : PasRefined aag σ) {slot slot' : CslotPtr}
    (h1 : aag.objAbs slot.1 = aag.subject) (h2 : aag.objAbs slot'.1 = aag.subject) : CdtEdgeOk aag slot slot' := by
  unfold CdtEdgeOk
  rw [h1, h2]
  exact ⟨hp.wf.2.1 _, hp.wf.2.1 _⟩

/-- A child of a slot of the subject's objects is in an object of the subject's label. -/
theorem PasRefined.cdt_child_owned {σ : State Z} (hp : PasRefined aag σ) {q r : CslotPtr} (h : σ.cdt r = some q)
    (hq : aag.objAbs q.1 = aag.subject) : aag.objAbs r.1 = aag.subject := by
  have := hp.objs _ _ _ (.cdt q r h)
  rw [hq] at this
  exact (hp.wf.1 _ this).symm

theorem stateObjsToPolicy_cdtChange {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) {x a y}
    (h : StateObjsToPolicy σ' x a y) :
    StateObjsToPolicy σ x a y ∨ ∃ s s', σ'.cdt s' = some s ∧ x = s.1 ∧ y = s'.1 ∧ (a = .control ∨ a = .deleteDerived) := by
  have cs : capsOfState σ' = capsOfState σ := by funext p; simp [capsOfState, hk]
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tcbOf, hk]
  have tcbo : tcbOf σ' = tcbOf σ := by funext p; simp [tcbOf, hk]
  cases h with
  | caps _ _ _ _ h1 h2 h3 => exact Or.inl (.caps _ _ _ _ (cs ▸ h1) h2 h3)
  | untyped _ _ _ h1 h2 => exact Or.inl (.untyped _ _ _ (cs ▸ h1) h2)
  | threadSt _ _ _ _ h1 h2 => exact Or.inl (.threadSt _ _ _ _ (ts ▸ h1) h2)
  | bound _ _ _ h1 h2 => exact Or.inl (.bound _ _ _ (tcbo ▸ h1) h2)
  | cdt s s' h1 => exact Or.inr ⟨s, s', h1, rfl, rfl, Or.inl rfl⟩
  | cdtDel s s' h1 => exact Or.inr ⟨s, s', h1, rfl, rfl, Or.inr rfl⟩
  | hrefTcb _ _ h1 => exact Or.inl (.hrefTcb _ _ (by obtain ⟨w, a, b⟩ := h1; exact ⟨w, by simpa [vcpuAt, hk] using a, b⟩))
  | hrefVcpu _ _ h1 => exact Or.inl (.hrefVcpu _ _ (by obtain ⟨w, a, b⟩ := h1; exact ⟨w, by simpa [vcpuAt, hk] using a, b⟩))
  | scTcb _ _ h1 => exact Or.inl (.scTcb _ _ (hk ▸ h1))
  | scYieldFrom _ _ h1 => exact Or.inl (.scYieldFrom _ _ (hk ▸ h1))
  | tcbSc _ _ h1 => exact Or.inl (.tcbSc _ _ (tcbo ▸ h1))
  | ntfnSc _ _ h1 => exact Or.inl (.ntfnSc _ _ (hk ▸ h1))
  | replyTcb _ _ h1 => exact Or.inl (.replyTcb _ _ (hk ▸ h1))
  | replyCapTcb _ _ _ _ h1 => exact Or.inl (.replyCapTcb _ _ _ _ (by simpa [cs, hk] using h1))
  | scReply _ _ h1 => exact Or.inl (.scReply _ _ (hk ▸ h1))
  | vref _ _ _ h1 => exact Or.inl (.vref_of_keep (VsKeepA.of_heap hk ha) h1)

/-- A state with the same heap, IRQ nodes and ASID table, whose CDT links are all `CdtEdgeOk`, keeps `PasRefined`. -/
theorem PasRefined.of_sameHeap {σ σ' : State Z} (hp : PasRefined aag σ) (hk : σ'.kheap = σ.kheap)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (hcd : ∀ s s', σ'.cdt s' = some s → CdtEdgeOk aag s s') : PasRefined aag σ' where
  wf := hp.wf
  replyCapLabel := fun sl r rr h => hp.replyCapLabel sl r rr (by simpa [capsOfState, hk] using h)
  replyGrantLabel := fun sl r rr h hg => hp.replyGrantLabel sl r rr (by simpa [capsOfState, hk] using h) hg
  recvReplyLabel := fun t x ep r pl h => hp.recvReplyLabel t x ep r pl (hk ▸ h)
  irqMap := fun i => by rw [hi]; exact hp.irqMap i
  domMap := fun p t h => hp.domMap p t (hk ▸ h)
  objs := fun x a y h => by
    rcases stateObjsToPolicy_cdtChange (σ := σ) hk ha h with h1 | ⟨s, s', h1, rfl, rfl, ha'⟩
    · exact hp.objs x a y h1
    · rcases ha' with rfl | rfl
      · exact (hcd s s' h1).1
      · exact (hcd s s' h1).2
  asids := fun l a l' h => hp.asids l a l' (by
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [capsOfState, hk] using h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp (by simpa [ha] using h1) h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep (VsKeepA.of_heap hk ha) h1 h2)
  irqs := fun l a l' h => hp.irqs l a l' (by
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [capsOfState, hk] using h1) h2)
  io := fun l a l' h => hp.io l a l' (by
    cases h with
    | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by simpa [capsOfState, hk] using h1) h2 h3
    | ctl ptr q h1 => exact .ctl ptr q (by simpa [capsOfState, hk] using h1))

/-! ## The steps -/

/-- The reply objects after a step are those before. -/
def ReplyKeep (σ σ' : State Z) : Prop := ∀ r rep, σ'.kheap r = some (.reply rep) → σ.kheap r = some (.reply rep)

theorem ReplyKeep.refl (σ : State Z) : ReplyKeep σ σ := fun _ _ h => h

theorem ReplyKeep.trans {σ σ' σ'' : State Z} (h1 : ReplyKeep σ σ') (h2 : ReplyKeep σ' σ'') : ReplyKeep σ σ'' :=
  fun r rep h => h1 r rep (h2 r rep h)

theorem CapSlotUpd.replyKeep {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject}
    (h : CapSlotUpd cref c ko ko') : ReplyKeep σ (updHeap σ p ko') := by
  intro r rep hr
  by_cases hrp : r = p
  · subst hrp
    simp only [updHeap, Function.update_self, Option.some.injEq] at hr
    subst hr
    rcases h.other with ⟨sz, cn, e⟩ | ⟨t, e⟩ <;> cases e
  · simpa [updHeap, Function.update_of_ne hrp] using hr

/-- **`setCap` into an object of the subject's label.** -/
theorem setCap_step {σ : State Z} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs p = aag.subject) (hc : CapPolicyOk aag σ p c)
    (h : x ∈ ((setCap c (p, cref) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 ∧ x.2.cdt = σ.cdt ∧
      x.2.isOriginalCap = σ.isOriginalCap ∧ (∀ q, q ≠ (p, cref) → capsOfState x.2 q = capsOfState σ q) := by
  obtain ⟨ko, ko', hk, hup, rfl⟩ := setCap_mem h
  refine ⟨Integrity.of_ownedUpd σ p ko' hown, PasRefined.of_setCap hp hk hup hc, hup.replyKeep, rfl, rfl,
    fun q hq => ?_⟩
  rw [capsOfState_updHeap]
  by_cases hq1 : q.1 = p
  · rw [if_pos hq1]
    have hq2 : q.2 ≠ cref := fun e => hq (Prod.ext hq1 e)
    rw [hup.capOf_ne hq2]
    unfold capsOfState
    rw [hq1, hk]
  · rw [if_neg hq1]

/-- `setCdt`-style change: only slots of the subject's objects change their parent. -/
theorem updateCdt_step {σ : State Z} {f : Cdt → Cdt} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : ∀ q, f σ.cdt q ≠ σ.cdt q → aag.objAbs q.1 = aag.subject)
    (hcd : ∀ s s', f σ.cdt s' = some s → CdtEdgeOk aag s s')
    (h : x ∈ ((updateCdt f : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  rw [updateCdt_mem h]
  refine ⟨Integrity.of_keep rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl (fun q hq => ?_),
    PasRefined.of_sameHeap hp rfl rfl rfl hcd, ReplyKeep.refl _⟩
  rcases hq with hq | hq
  · exact hown q hq
  · exact absurd rfl hq

theorem setOriginal_step {σ : State Z} {slot : CslotPtr} {v : Bool} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs slot.1 = aag.subject) (h : x ∈ ((setOriginal slot v : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  rw [setOriginal_mem h]
  refine ⟨Integrity.of_keep rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl (fun q hq => ?_),
    PasRefined.of_sameHeap hp rfl rfl rfl (fun s s' h => ⟨hp.objs _ _ _ (.cdt s s' h), hp.objs _ _ _ (.cdtDel s s' h)⟩),
    ReplyKeep.refl _⟩
  rcases hq with hq | hq
  · exact absurd rfl hq
  · by_cases hqs : q = slot
    · subst hqs; exact hown
    · exact absurd (by simp [Function.update_of_ne hqs]) hq

theorem doExtendedOp_step {σ : State Z} {eop : DetExtMonad Unit} {x : Unit × State Z} (hp : PasRefined aag σ)
    (h : x ∈ ((doExtendedOp eop : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  obtain ⟨e, rfl⟩ := doExtendedOp_mem h
  exact ⟨Integrity.of_keep rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl (fun q hq => by
      rcases hq with hq | hq <;> exact absurd rfl hq),
    PasRefined.of_sameHeap hp rfl rfl rfl (fun s s' h => ⟨hp.objs _ _ _ (.cdt s s' h), hp.objs _ _ _ (.cdtDel s s' h)⟩),
    ReplyKeep.refl _⟩

end

end Fl4Proofs.P4
