/-
P4 (DESIGN.md §9), S3b, AArch64: **more arms of `fl4PerformInvocation`**: Untyped, CNode, Domain, SchedControl,
SchedContext and IRQHandler. The decode facts are taken at the decode state `σ` and carried to the perform state `σp`
(`Carry`, `AcIpcCarry`).

Hooks left in statements (none may reach the entry top): S2f's `FinRest` (CNode delete / revoke) and `hDel`/`hDelSrc`
(IRQHandler); the yield arm's `YieldPre`/`hrescur`. `ArchFinOk` **[W]** (S4). **[P]** `ResetChunkBitsP`,
(x86: the two scheduling constants are the spec's own).
Not covered: `cancelBadgedSends` (no theorem exists yet).
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcFinDel
import Fl4Proofs.P4.AcFinKppCarry
import Fl4Proofs.P4.AcPerformS3b
import Fl4Proofs.P4.AcS3bTops
-- (dropped: AcUtFinal)
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P4.AcCsInv
import Fl4Proofs.P4.AcFinArms
import Fl4Proofs.P4.AcFinInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

theorem HeldOwned.carry {c : Cap} (h : HeldOwned aag σ c) (C : Carry t0 σ σp) : HeldOwned aag σp c := by
  obtain ⟨sl, hs, hc⟩ := h
  exact ⟨sl, hs, by rw [C.caps]; exact hc⟩

/- x86: the Untyped arm (`perform_untyped`) is S2f's (W6 `AcUt*`). -/

/-- An arm of the form `m; returnOk []`. -/
theorem arm_unit {m : PMonad Unit Unit} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((m >>= fun _ => NonDetE.returnOk [] : PMonad Unit (List Data)) σ).1)
    (step : ∀ z ∈ (m σ).1, Integrity aag σ z.2 ∧ PasRefined aag z.2) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have e2 : y.2 = s1 := by rw [returnOkE_mem h2]
    rw [e2]
    exact step _ h1
  · have e2 : y.2 = s1 := (Prod.mk.inj h2).2
    rw [e2]
    exact step _ h1

theorem CnodeAuth.carry {i : CnodeInvocation} (h : CnodeAuth aag σ i) (C : Carry t0 σ σp) : CnodeAuth aag σp i := by
  cases h with
  | insert cap src dest hs hd hder => exact .insert cap src dest hs hd (by rw [C.caps]; exact hder)
  | move cap src dest hs hd hder => exact .move cap src dest hs hd (by rw [C.caps]; exact hder)
  | rotate c1 c2 s1 s2 s3 h1 h2 h3 d1 d2 ne =>
    exact .rotate c1 c2 s1 s2 s3 h1 h2 h3 (by rw [C.caps]; exact d1) (by rw [C.caps]; exact d2) ne

/-- **CNode insert / move / rotate.** `ha` is `decodeCnodeInvocation_auth`'s. -/
theorem perform_cnode (hpp : PasRefined aag σp) (C : Carry t0 σ σp) {i : CnodeInvocation} (ha : CnodeAuth aag σ i)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeCNode i) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have ha' := ha.carry C
  have e : (invokeCnode i : PMonad Unit Unit) = invokeCnode i := by cases ha <;> rfl
  unfold fl4PerformInvocation at h
  dsimp only at h
  rw [e] at h
  exact arm_unit h fun z hz => invokeCnode_step hpp ha' hz

/-- **CNode delete.** `hr` is S2f's hook. -/
theorem perform_cnode_delete (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'') (hpp : PasRefined aag σp)
    (I : FinK'' σ) (C : Carry t0 σ σp) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeCNode (.deleteCall slot)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  refine arm_unit h fun z hz => ?_
  have P := fl4CapDelete_fin hr ha (finStable_k'' aag) hpp (I.carry C) hown hz
  exact ⟨P.1, P.2.1⟩

/-- **CNode revoke.** -/
theorem perform_cnode_revoke (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'') (hpp : PasRefined aag σp)
    (I : FinK'' σ) (C : Carry t0 σ σp) {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeCNode (.revokeCall slot)) :
      PMonad Unit (List Data)) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  refine arm_unit h fun z hz => ?_
  have P := fl4CapRevoke_fin hr ha (finStable_k'' aag) hpp (I.carry C) hown hz
  exact ⟨P.1, P.2.1⟩

/-- **Domain invocation** (`DomainSet`). -/
theorem perform_domain [X86HwP] (hmq : aag.mayEditReadyQueues) (hm : aag.mayChangeDomains) (hp : PasRefined aag σ)
    (hpp : PasRefined aag σp) (C : Carry t0 σ σp) {args : List Data} {ex : List (Cap × CslotPtr)}
    {inv : DomainInvocation} {s' : State Unit} (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hdec : (Except.ok inv, s') ∈ ((decodeDomainSet args ex : SEMonad Unit DomainInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeDomain inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ptr, d, hinv, hown⟩ := decodeDomainSet_owned hp hx hdec
  subst hinv
  unfold fl4PerformInvocation at h
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  have ey : y.2 = s' := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s' = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact invokeDomain_of_mayChange hmq hpp.wf hm _ (fun t d' e => by
    simp only [DomainInvocation.invokeDomainSet.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hown) σp hpp _ h1

/-- **SchedControl invocation.** -/
theorem perform_schedControl (hmq : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hpp : PasRefined aag σp) {label : Data}
    {args : List Data} {ex : List Cap} {inv : SchedControlInvocation} {s' : State Unit}
    (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hdec : (Except.ok inv, s') ∈ ((decodeSchedControlInvocationFlags label args ex :
      SEMonad Unit SchedControlInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeSchedControl inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, p, b, pr, m, bd, fl, hi, hown⟩ := decodeSchedControlInvocationFlags_owned hp hx hdec
  subst hi
  unfold fl4PerformInvocation at h
  dsimp only at h
  refine arm_unit h fun z hz => ?_
  obtain ⟨a, s', ha, e⟩ := liftE_mem hz
  have ey : z.2 = s' := (Prod.mk.inj e).2
  rw [ey]
  exact invokeSchedControlConfigureFlags_piv hmq hown b pr m bd fl σp hpp _ ha

theorem ScAux.carry {sc : ObjRef} (h : ScAux aag sc σ) (C : Carry t0 σ σp) : ScAux aag sc σp := by
  refine ⟨fun s k n hk hn => ?_, fun s k r0 rs hk hr z hz => ?_⟩
  · obtain ⟨s0, h0, ce⟩ := C.scB sc s k hk
    exact h.1 s0 k n h0 (ce.2.2.2.1 ▸ hn)
  · obtain ⟨s0, h0, ce⟩ := C.scB sc s k hk
    exact h.2 s0 k r0 rs h0 (ce.2.2.2.2.2.2.1 ▸ hr) z ((C.reply _ _).1 hz)

theorem ScInvAuth.carry {i : SchedContextInvocation} (h : ScInvAuth aag σ i) (C : Carry t0 σ σp) :
    ScInvAuth aag σp i := by
  cases i with
  | invokeSchedContextConsumed sc => exact h
  | invokeSchedContextBind sc c => cases c <;> exact h
  | invokeSchedContextUnbindObject sc c =>
    cases c <;> first
      | exact h
      | exact ⟨h.1, ScAux.carry h.2 C⟩
  | invokeSchedContextUnbind sc => exact ⟨h.1, ScAux.carry h.2 C⟩
  | invokeSchedContextYieldTo sc => exact h

/-- **SchedContext invocation.** `hsb` is the notification's `schedBind` edge, `hAux` is `ScAux.of_inv`; the yield arm's
`hpre`/`hrescur` are still hooks. -/
theorem perform_schedContext (hmq : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hpp : PasRefined aag σp)
    (C : Carry t0 σ σp) (hcur : aag.objAbs σ.curThread = aag.subject) {label : Data} {sc : ObjRef} {ex : List Cap}
    {inv : SchedContextInvocation} {s' : State Unit} (hs : aag.objAbs sc = aag.subject)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c) (hAux : ScAux aag sc σ)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (hpre : ∀ sc', inv = .invokeSchedContextYieldTo sc' → YieldPre aag sc' σp)
    (hrescur : ∀ sc', inv = .invokeSchedContextYieldTo sc' → ∀ σ' (y : Unit × State Unit),
      y ∈ ((schedContextResume sc' : SMonad Unit Unit) σ').1 → y.2.curThread = σ'.curThread)
    (hdec : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex :
      SEMonad Unit SchedContextInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeSchedContext inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeSchedContextInvocation_auth hp hs hx hAux hsb hdec
  unfold fl4PerformInvocation at h
  obtain ⟨a, ha'⟩ := arm_lift h
  exact invokeSchedContext_full hmq hpp (ha.carry C) (by rw [C.cur]; exact hcur) hpre hrescur ha'

theorem IrqHdlAuth.carry {i : IrqHandlerInvocation} (h : IrqHdlAuth aag σ i) (C : Carry t0 σ σp) :
    IrqHdlAuth aag σp i := by
  cases i with
  | aCKIrq _ => exact h
  | setIRQHandler irq cap slot => exact ⟨HeldOwned.carry h.1 C, h.2.1, by rw [C.caps]; exact h.2.2.1, h.2.2.2⟩
  | clearIRQHandler irq => exact HeldOwned.carry (σ := σ) h C

/-- **IRQHandler invocation.** the delete is S2f's `capDeleteOne_guarded`. -/
theorem perform_irqHandler [X86HwP] (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (C : Carry t0 σ σp) {label : Data}
    {irq : Irq} {cps : List (Cap × CslotPtr)} {inv : IrqHandlerInvocation} {s' : State Unit}
    (hh : HeldOwned aag σ (.irqHandlerCap irq))
    (hx : ∀ c ∈ cps, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1)
    (hm : aag.mayEditReadyQueues) (hk : FinK'' σp)
    (hdec : (Except.ok inv, s') ∈ ((decodeIrqHandlerInvocation label irq cps :
      SEMonad Unit IrqHandlerInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeIRQHandler inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeIrqHandler_auth hp hh hx hdec
  have ha' := ha.carry C
  unfold fl4PerformInvocation at h
  refine arm_unit h fun z hz => ?_
  obtain ⟨a, s1, h1, e⟩ := liftE_mem hz
  have ey : z.2 = s1 := (Prod.mk.inj e).2
  rw [ey]
  have del : ∀ sl : CslotPtr, aag.objAbs sl.1 = aag.subject → ∀ s : State Unit, PasRefined aag s → FinK'' s →
      ∀ x ∈ ((capDeleteOne sl : SMonad Unit Unit) s).1, Integrity aag s x.2 ∧ PasRefined aag x.2 :=
    fun _ o _ p k _ hx => ⟨(capDeleteOne_guarded hm p k o hx).1, (capDeleteOne_guarded hm p k o hx).2.1⟩
  cases inv with
  | aCKIrq i =>
    have hk : MKp (maskInterrupt false i) := by
      unfold maskInterrupt; exact MKp.modify _ fun _ => ⟨rfl, rfl, rfl⟩
    exact PIV.doMachineOp hk σp hpp _ h1
  | setIRQHandler i c sl => exact invokeIrqHandler_step hpp ha' (G := FinK'') del hk h1
  | clearIRQHandler i => exact invokeIrqHandler_step hpp ha' (G := FinK'') del hk h1

end

end Fl4Proofs.P4
