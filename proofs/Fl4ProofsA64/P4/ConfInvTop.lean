/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`: the arms on `State DetExt`** (l4v `perform_invocation_reads_respects`, `invoke_cnode_reads_respects`).

`ConfInvTop` collects the invoke-side arms proved at `DetExt` into one statement per arm shape. **`invokeCnode_rr`** is the full `invoke_cnode`: Insert/Move/Rotate (`invokeCnodeSimple_rr`), Delete
(`capDelete_rr`) and Revoke (`capRevoke_rr`), under the recursive-delete context `RdCtx` ([W]/[P] premises as in `ConfInvRecDel`). The badged-send cancel (`cancelBadgedSendsCall`) is a declared limit
(a scheduler loop like `cancelAllIpc`, not covered): the precondition `CnodeOk` excludes it.
-/
import Fl4ProofsA64.P4.ConfInvRevoke
import Fl4ProofsA64.P4.ConfInvCNode
import Fl4ProofsA64.P4.ConfInvIrqInv
import Fl4ProofsA64.P4.ConfInvSetDomain

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The invocations of `invoke_cnode` that are covered, and the ownership of their slots (the decode gives it: `lookupSlotForCnodeOp` of an owned root). -/
def CnodeOk (aag : PASA L) : CnodeInvocation → Prop
  | .revokeCall d => aag.objAbs d.1 = aag.subject
  | .deleteCall d => aag.objAbs d.1 = aag.subject
  | .insertCall c src dest => SimpleCn aag (.insertCall c src dest)
  | .moveCall c src dest => SimpleCn aag (.moveCall c src dest)
  | .rotateCall c1 c2 s1 s2 s3 => SimpleCn aag (.rotateCall c1 c2 s1 s2 s3)
  | .cancelBadgedSendsCall _ => False

/-- **`invoke_cnode` respects the equivalence** (l4v `invoke_cnode_reads_respects`), except the badged-send cancel (declared limit). -/
theorem invokeCnode_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (ps : PasRefined aag s) (pt : PasRefined aag t) (ks : K s) (kt : K t) (cs : CdtLab aag s) (ct : CdtLab aag t)
    {i : CnodeInvocation} (hi : CnodeOk aag i) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((invokeCnode i : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeCnode i : PMonad DetExt Unit) t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  cases i with
  | revokeCall d =>
    exact capRevoke_rr ctx { rd := hI, af := hA, ps := ps, pt := pt, ks := ks, kt := kt, pre := hi } hx hy
  | deleteCall d =>
    exact capDelete_rr ctx { rd := hI, af := hA, ps := ps, pt := pt, ks := ks, kt := kt, pre := hi } hx hy
  | cancelBadgedSendsCall c => exact hi.elim
  | insertCall c src dest => exact invokeCnodeSimple_rr aag l hI hA (i := .insertCall c src dest) cs ct hi hx hy
  | moveCall c src dest => exact invokeCnodeSimple_rr aag l hI hA (i := .moveCall c src dest) cs ct hi hx hy
  | rotateCall c1 c2 s1 s2 s3 => exact invokeCnodeSimple_rr aag l hI hA (i := .rotateCall c1 c2 s1 s2 s3) cs ct hi hx hy

/-! ### The arms of `performInvocation` on `DetExt` -/

/-- **An arm of `performInvocation` respects the equivalence** under the unary precondition `Pre` (the same on both runs): equal results, `ReadsEquiv`, `AffectsEquiv`. -/
def PerfArm (aag : PASA L) (l : L) (Pre : State DetExt → Prop) (m : PMonad DetExt (List Data)) : Prop :=
  ∀ s t : State DetExt, ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t →
    ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- `m` then `returnOk []` (the shape of the `invokeCNode`, `invokeIRQControl`, `invokeUntyped` arms). -/
theorem perfSeq_rr (aag : PASA L) (l : L) {m : PMonad DetExt Unit} {s t : State DetExt}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((m >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) s).1,
      ∀ y ∈ ((m >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩ <;> rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
  · obtain ⟨-, hI1, hA1⟩ := hm _ h1 _ g1
    have ex := returnOkE_mem hx1
    have ey := returnOkE_mem hy1
    subst ex ey
    exact ⟨rfl, hI1, hA1⟩
  · have hv := (hm _ h1 _ g1).1
    cases hv
  · have hv := (hm _ h1 _ g1).1
    cases hv
  · obtain ⟨-, hI1, hA1⟩ := hm _ h1 _ g1
    exact ⟨by cases e; cases e'; rfl, hI1, hA1⟩

/-- `liftE n` then `returnOk []` (the `invokeIRQHandler` arm). -/
theorem perfLift_rr (aag : PASA L) (l : L) {n : SMonad DetExt Unit} {s t : State DetExt}
    (hn : ∀ x ∈ (n s).1, ∀ y ∈ (n t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((NonDetE.liftE n >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) s).1,
      ∀ y ∈ ((NonDetE.liftE n >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  perfSeq_rr aag l (m := NonDetE.liftE n) fun x hx y hy => by
    obtain ⟨a, s1, h1, ex⟩ := liftE_mem hx
    obtain ⟨b, t1, g1, ey⟩ := liftE_mem hy
    rw [ex, ey]
    exact ⟨rfl, hn _ h1 _ g1⟩

/-- `liftE (n; return [])` (the `invokeDomain` arm). -/
theorem perfLiftRet_rr (aag : PASA L) (l : L) {n : SMonad DetExt Unit} {s t : State DetExt}
    (hn : ∀ x ∈ (n s).1, ∀ y ∈ (n t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((NonDetE.liftE (do n; return ([] : List Data)) : PMonad DetExt (List Data)) s).1,
      ∀ y ∈ ((NonDetE.liftE (do n; return ([] : List Data)) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  obtain ⟨a, s1, h1, ex⟩ := liftE_mem hx
  obtain ⟨b, t1, g1, ey⟩ := liftE_mem hy
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hd, g2⟩ := bind_mem g1
  have e1 : (a, s1) = (([] : List Data), c.2) := pure_mem h2
  have e2 : (b, t1) = (([] : List Data), d.2) := pure_mem g2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rw [ex, ey]
  exact ⟨rfl, hn _ hc _ hd⟩

/-- **`invokeCNode`** (`CnodeOk`: every invocation but the badged-send cancel). -/
theorem perf_cnode (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool) {i : CnodeInvocation}
    (hi : CnodeOk aag i) : PerfArm aag l (fun s => PasRefined aag s ∧ K s) (performInvocation block call canDonate (.invokeCNode i)) := by
  intro s t hI hA ⟨ps, ks⟩ ⟨pt, kt⟩
  exact perfSeq_rr aag l (m := invokeCnode i) fun x hx y hy =>
    invokeCnode_rr aag l ctx hI hA ps pt ks kt (CdtLab.ofPas ps ctx.wf) (CdtLab.ofPas pt ctx.wf) hi hx hy

/-- **`invokeIRQControl` (`irqControl`)**: the IRQ and the two slots observed, in one label. -/
theorem perf_irqControl (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool) {irq : Irq}
    {handlerSlot controlSlot : CslotPtr} (hc : aag.canRead controlSlot.1) (hh : aag.canRead handlerSlot.1)
    (hlab : aag.objAbs controlSlot.1 = aag.objAbs handlerSlot.1) :
    PerfArm aag l (fun s => PasRefined aag s ∧ K s) (performInvocation block call canDonate (.invokeIRQControl (.irqControl irq handlerSlot controlSlot))) := by
  intro s t hI hA ⟨ps, ks⟩ ⟨pt, kt⟩
  exact perfSeq_rr aag l (m := invokeIrqControl (.irqControl irq handlerSlot controlSlot)) fun x hx y hy => by
    obtain ⟨a, s1, h1, ex⟩ := liftE_mem hx
    obtain ⟨b, t1, g1, ey⟩ := liftE_mem hy
    rw [ex, ey]
    exact ⟨rfl, irqControl_rr aag l hI hA ps pt ctx.wf hc hh hlab h1 g1⟩

/-- **`[W] FfArm`**: the final reply / endpoint / notification arms of `fastFinalise` respect the equivalence (the `hF` of `capDeleteOne_rr`): `fastFinalise` of a final cap held in an observed slot. -/
def FfArm (aag : PASA L) (l : L) (K : State DetExt → Prop) : Prop :=
  ∀ (s t : State DetExt) (cap : Cap) (q : CslotPtr), ReadsEquiv aag s t → AffectsEquiv aag l s t → PasRefined aag s → PasRefined aag t → K s → K t →
    aag.canRead q.1 → capsOfState s q = some cap → isFinalCap' cap s →
    ∀ x ∈ ((fastFinalise cap true : SMonad DetExt Unit) s).1, ∀ y ∈ ((fastFinalise cap true : SMonad DetExt Unit) t).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **The preconditions of the IRQ-handler arms**: the IRQ and its CNode are observed. -/
def IrqHdlPre (aag : PASA L) (K : State DetExt → Prop) (irq : Irq) (s : State DetExt) : Prop :=
  PasRefined aag s ∧ K s ∧ aag.canReadIrq irq ∧ aag.canRead (s.interruptIrqNode irq)

theorem perf_ackIrq (aag : PASA L) (l : L) (block call canDonate : Bool) (irq : Irq) :
    PerfArm aag l (fun _ => True) (performInvocation block call canDonate (.invokeIRQHandler (.aCKIrq irq))) := by
  intro s t hI hA _ _
  exact perfLift_rr aag l (n := invokeIrqHandler (.aCKIrq irq)) fun x hx y hy => ackIrq_rr aag l hI hA hx hy

theorem perf_clearIrq (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hF : FfArm aag l K) (block call canDonate : Bool) (irq : Irq) :
    PerfArm aag l (IrqHdlPre aag K irq) (performInvocation block call canDonate (.invokeIRQHandler (.clearIRQHandler irq))) := by
  intro s t hI hA ⟨ps, ks, hirq, hnode⟩ ⟨pt, kt, _, _⟩
  exact perfLift_rr aag l (n := invokeIrqHandler (.clearIRQHandler irq)) fun x hx y hy =>
    clearIrqHandler_rr aag l hI hA ps pt ctx.wf hirq hnode (fun cap h => ctx.silc s _ cap ks h hnode) (fun cap h => ctx.silc t _ cap kt h hnode)
      (fun cap h hfin x hx y hy => hF s t cap _ hI hA ps pt ks kt hnode h hfin x hx y hy) hx hy

theorem perf_setIrq (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hF : FfArm aag l K) (block call canDonate : Bool) (irq : Irq)
    (cap : Cap) (slot : CslotPtr) :
    PerfArm aag l (fun s => IrqHdlPre aag K irq s ∧ aag.canRead slot.1 ∧ aag.objAbs slot.1 = aag.objAbs (s.interruptIrqNode irq))
      (performInvocation block call canDonate (.invokeIRQHandler (.setIRQHandler irq cap slot))) := by
  intro s t hI hA ⟨⟨ps, ks, hirq, hnode⟩, hslot, hlab⟩ ⟨⟨pt, kt, _, _⟩, _, _⟩
  exact perfLift_rr aag l (n := invokeIrqHandler (.setIRQHandler irq cap slot)) fun x hx y hy =>
    setIrqHandler_rr aag l hI hA ps pt ctx.wf hirq hnode hslot hlab (fun c h => ctx.silc s _ c ks h hnode) (fun c h => ctx.silc t _ c kt h hnode)
      (fun c h hfin x hx y hy => hF s t c _ hI hA ps pt ks kt hnode h hfin x hx y hy) hx hy

/-- **`invokeDomain`, the two schedule arms** (`invokeDomainSet` needs the arch step `archPrepareSetDomain`, `[W]`). -/
theorem perf_domainConfigure (aag : PASA L) (l : L) (block call canDonate : Bool) (index : Nat) (domain : Domain) (duration : DomainDuration) :
    PerfArm aag l (fun _ => True) (performInvocation block call canDonate (.invokeDomain (.invokeDomainScheduleConfigure index domain duration))) := by
  intro s t hI hA _ _
  exact perfLiftRet_rr aag l (n := invokeDomain (.invokeDomainScheduleConfigure index domain duration)) fun x hx y hy =>
    domainScheduleConfigure_rr aag l hI hA hx hy

theorem perf_domainSetStart (aag : PASA L) (l : L) (block call canDonate : Bool) (index : Nat) :
    PerfArm aag l NoSwitch (performInvocation block call canDonate (.invokeDomain (.invokeDomainScheduleSetStart index))) := by
  intro s t hI hA hs ht
  exact perfLiftRet_rr aag l (n := invokeDomain (.invokeDomainScheduleSetStart index)) fun x hx y hy =>
    domainSetStart_rr aag l hI hA hs ht hx hy

end

end Fl4ProofsA64.P4
