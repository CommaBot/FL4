/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, what one step of `rec_del` needs** (port of the head of the A64 `ConfInvRecDel`):
`emptySlot` with any cleanup cap, `capSwapForDelete`, and the premise bundle `RdCtxX` of the recursion.

**Named premises** (`RdCtxX`; every clause is guarded by `PasRefined` and the loop invariant `K` of the states it speaks of).
**[W]** the unary loop invariants of the AC line at `DetExt` (`good`, `fin`, `setCap`, `pp`): `AcFinRec` proves them for `State Unit`
only. **[P]** `finAgree` (finality is observed), `curSc` (the running context is the subject's). **[W]** `pre` / `irq`: what
`finaliseCap_rr` needs (`XfcPre`, `XirqPre`) holds in every state of the loop. The finaliser's two-run statement itself is proved.
-/
import Fl4Proofs.P4.ConfFinCapX2
import Fl4Proofs.P4.ConfDelRecAX
import Fl4Proofs.P4.AcFinRec
import Fl4Proofs.P4.ConfPreemptX2
import Fl4Proofs.P4.ConfCsMoveX
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.ConfIoCtlX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `getCap` succeeds only in a TCB or a well-formed CNode (`getCap_holder` at `DetExt`). -/
theorem getCap_holderX {σ : State DetExt} {ptr : CslotPtr} {y : Cap × State DetExt}
    (h : y ∈ ((getCap ptr : SMonad DetExt Cap) σ).1) : HolderOkA σ ptr.1 := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, -⟩ := bind_mem h1
    exact Or.inr ⟨sz, cn, hk, hy2.1⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, -⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- After `setCap c slot` the slot holds `c`. -/
theorem setCap_holds {σ : State DetExt} {c : Cap} {slot : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((setCap c slot : SMonad DetExt Unit) σ).1) : capsOfState x.2 slot = some c := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', -, hu, rfl⟩ := setCap_mem h
  rw [capsOfState_updHeap, if_pos rfl]
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hu
  case cnode.cnode =>
    obtain ⟨-, rfl, -⟩ := hu
    simp [capOf]
  case tcb.tcb =>
    obtain ⟨i, hi, rfl, rfl⟩ := hu
    rw [show ∀ x : Tcb, capOf (.tcb x) (tcbCnodeIndex i) = tcbCnodeMap x (tcbCnodeIndex i) from fun _ => rfl, tcbCnodeMap_field _ hi]
    interval_cases i <;> rfl

/-- A Zombie in a slot of the subject's objects may only name the subject's objects. -/
theorem zombie_ownedX {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {x p : ObjRef} {b : Option Nat} {n : Nat}
    (h : CapPolicyOk aag σ x (.zombie p b n)) (hx : aag.objAbs x = aag.subject) : aag.objAbs p = aag.subject := by
  have := h.objs .control p (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred])
  rw [hx] at this
  exact (hp.wf.1 _ this).symm

/-- **`post_cap_deletion_reads_respects`**: the same cleanup in both runs. -/
theorem postCapDeletion_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cl : Cap) : ERun aag l (postCapDeletion cl : SMonad DetExt Unit) s t := by
  have skip : ERun aag l (pure () : SMonad DetExt Unit) s t := pureRR hI hA ()
  cases cl with
  | irqHandlerCap irq => exact setIrqState_rr hI hA _ irq
  | archObjectCap a =>
    cases a with
    | ioPortCap f u o => exact setIoportMask_rr hI hA f u false
    | _ => exact skip
  | _ => exact skip

/-- **`empty_slot` at an observed slot**, with any cleanup cap. -/
theorem emptySlot_rr_any {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} {cl : Cap} (hsl : aag.canRead slot.1) (hs : CdtLab aag s) (ht : CdtLab aag t) {x y : Unit × State DetExt}
    (hx : x ∈ ((emptySlot slot cl : SMonad DetExt Unit) s).1) (hy : y ∈ ((emptySlot slot cl : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  rcases emptySlot_pair hI hA hsl hs ht hx hy with ⟨ex, ey⟩ | ⟨s2, t2, hz, hz', hI2, hA2, -⟩
  · rw [ex, ey]; exact ⟨hI, hA⟩
  · exact (postCapDeletion_rr hI2 hA2 cl x hz y hz').2

/-- **`cap_swap_for_delete`** of two observed slots of one label. -/
theorem capSwapForDelete_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {s1 s2 : CslotPtr} (h1 : aag.canRead s1.1) (h2 : aag.canRead s2.1) (hlab : aag.objAbs s1.1 = aag.objAbs s2.1)
    (cs : CdtLab aag s) (ct : CdtLab aag t) {x y : Unit × State DetExt}
    (hx : x ∈ ((capSwapForDelete s1 s2 : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capSwapForDelete s1 s2 : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold capSwapForDelete at hx hy
  rcases when_memS hx with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS hy with ⟨hc', hm'⟩ | ⟨hc', e'⟩
  · obtain ⟨⟨c1, a1⟩, w1, v1⟩ := bind_mem hm
    obtain ⟨⟨c1', a1'⟩, w1', v1'⟩ := bind_mem hm'
    obtain ⟨hc1, ha1, ha1'⟩ := getCap_pair hI hA h1 w1 w1'
    dsimp only at hc1 ha1 ha1'
    subst hc1 ha1 ha1'
    obtain ⟨⟨c2, a2⟩, w2, v2⟩ := bind_mem v1
    obtain ⟨⟨c2', a2'⟩, w2', v2'⟩ := bind_mem v1'
    obtain ⟨hc2, ha2, ha2'⟩ := getCap_pair hI hA h2 w2 w2'
    dsimp only at hc2 ha2 ha2'
    subst hc2 ha2 ha2'
    exact (capSwap_rr hI hA _ _ h1 h2 hlab (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) v2 v2').2
  · exact absurd hc hc'
  · exact absurd hc' hc
  · have e1 : x = ((), s) := e
    have e2 : y = ((), t) := e'
    rw [e1, e2]; exact ⟨hI, hA⟩

/-- The premises of the `rec_del` theorem (module docstring). -/
structure RdCtxX (aag : PASX L) (K : State DetExt → Prop) : Prop where
  wf : PolicyWfNI aag
  /-- **[W]** every `rec_del` call (a `reduceZombie` call: of the Zombie its slot holds) keeps `PasRefined` and `K`. -/
  good : ∀ (c : RecDelCall) (σ : State DetExt) (y : Except Unit (Bool × Cap) × State DetExt), y ∈ ((recDel c).run σ).1 →
    PasRefined aag σ → K σ → RdPre aag c → (∀ z sl e, c = .reduceZombieCall z sl e → capsOfState σ sl = some z) →
    (PasRefined aag y.2 ∧ K y.2) ∧ RdRes aag c y.1
  /-- **[W]** the finaliser keeps `PasRefined` and `K`; its remainder is null or a Zombie of the subject's. -/
  fin : ∀ (cap : Cap) (σ : State DetExt) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 → capsOfState σ slot = some cap →
    aag.objAbs slot.1 = aag.subject → ∀ x ∈ ((finaliseCap cap (decide (isFinalCap' cap σ)) : SMonad DetExt (Cap × Cap)) σ).1,
      PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧ CapPolicyOk aag x.2 slot.1 x.1.1
  /-- **[W]** writing the finaliser's remainder, when the slot is not removable, keeps `PasRefined` and `K`. -/
  setCap : ∀ (cap : Cap) (σ : State DetExt) (slot : CslotPtr), PasRefined aag σ → K σ → capsOfState σ slot = some cap →
    aag.objAbs slot.1 = aag.subject → ∀ x ∈ ((finaliseCap cap (decide (isFinalCap' cap σ)) : SMonad DetExt (Cap × Cap)) σ).1,
    ¬ capRemoveable x.1.1 slot → ∀ y ∈ ((setCap x.1.1 slot : SMonad DetExt Unit) x.2).1, PasRefined aag y.2 ∧ K y.2
  /-- **[W]** the preemption point keeps `PasRefined` and `K`. -/
  pp : ∀ (σ : State DetExt) (y : Except Unit Unit × State DetExt), PasRefined aag σ → K σ →
    y ∈ ((preemptionPoint : PMonad DetExt Unit) σ).1 → PasRefined aag y.2 ∧ K y.2
  /-- **[P]** finality of readable slots agrees, for two states that read-agree (`hI`: without it, a delete that finalises an object cap in one run only would break it). -/
  finAgree : ∀ s t, ReadsEquivX aag s t → PasRefined aag s → PasRefined aag t → K s → K t → FinalAgree aag s t
  /-- **[P]** the running scheduling context is readable. -/
  curSc : ∀ σ, PasRefined aag σ → K σ → aag.canRead σ.curSc
  /-- **[W]** what `finaliseCap_rr` needs of one run. -/
  pre : ∀ (σ : State DetExt) (cap : Cap) (slot : CslotPtr), PasRefined aag σ → K σ → capsOfState σ slot = some cap →
    aag.objAbs slot.1 = aag.subject → XfcPre aag σ cap (decide (isFinalCap' cap σ))
  /-- **[W]** and of the two runs, for a final IRQ handler cap. -/
  irq : ∀ (s t : State DetExt) (irq : Irq) (slot : CslotPtr), PasRefined aag s → PasRefined aag t → K s → K t →
    capsOfState s slot = some (.irqHandlerCap irq) → aag.objAbs slot.1 = aag.subject → XirqPre aag s t irq

end

end Fl4Proofs.P4
