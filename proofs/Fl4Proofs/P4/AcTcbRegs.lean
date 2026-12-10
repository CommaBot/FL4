/-
P4 (DESIGN.md §9), S2c, x86 (rows c2): **the register invocations keep `Integrity` and
`PasRefined`**: `TCBReadRegisters`, `TCBWriteRegisters`, `TCBCopyRegisters`, `TCBSetTLSBase` as `invokeTcb` runs them
(l4v `invoke_tcb_respects` / `invoke_tcb_pas_refined`, `as_user_integrity_autarch`), (x86: no `fl4CancelRun`, no VCPU).

Authority (l4v `authorised_tcb_inv`): every thread whose registers are read or written is the subject's
(`aag.objAbs t = aag.subject`); `asUser` is then `lrefl` on its TCB. `rescheduleRequired` needs S0's
`mayEditReadyQueues` (`hmq`).

**c1 interface (not an assumption of the model):** the arms with `suspendSource` / `resumeTarget` call `suspend` and
`restart` (c1, which needs S2f's `cancelIpc`). Their theorems here take the c1 triples `hSusp` / `hRestart` as
hypotheses, to be discharged by c1; the register parts are fully proved.

New module; no existing statement changed.
-/
import Fl4Proofs.P4.AcTcbSched

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem PIV.mapMx {α : Type} {f : α → SMonad Z Unit} (h : ∀ a, PIV aag (f a)) :
    ∀ l : List α, PIV aag (NonDet.mapMx f l : SMonad Z Unit)
  | [] => PIV.pure ()
  | a :: l => PIV.bind (h a) fun _ => PIV.mapMx h l

theorem PIV.archThreadGet {α : Type} (f : ArchTcb → α) (t : ObjRef) : PIV aag (Fl4Spec.archThreadGet f t : SMonad Z α) := by
  unfold Fl4Spec.archThreadGet
  exact PIV.bind (PIV.getsThe _) fun _ => PIV.pure _

theorem archGetSanitiseRegisterInfo_piv (t : ObjRef) : PIV aag (archGetSanitiseRegisterInfo t : SMonad Z Bool) := by
  unfold archGetSanitiseRegisterInfo
  exact PIV.pure _

theorem archPostModifyRegisters_piv (cur : ObjRef) {t : ObjRef} (hd : aag.objAbs t = aag.subject) :
    PIV aag (archPostModifyRegisters cur t : SMonad Z Unit) := by
  unfold archPostModifyRegisters
  exact PIV.when _ fun _ => PIV.asUser hd

theorem copyReg_piv {src dest : ObjRef} (hs : aag.objAbs src = aag.subject) (hd : aag.objAbs dest = aag.subject)
    (guest : Bool) (r : Register) :
    PIV aag (do
      let v ← asUser src (getRegister r)
      asUser dest (setRegister r (sanitiseRegister guest r v)) : SMonad Z Unit) :=
  PIV.bind (PIV.asUser hs) fun _ => PIV.asUser hd

/-- `TCBCopyRegisters`. `hSusp` / `hRestart`: the c1 triples (module docstring). -/
theorem fl4InvokeTcb_copyRegisters_pive (hmq : aag.mayEditReadyQueues) {dest src : ObjRef}
    (hs : aag.objAbs src = aag.subject) (hd : aag.objAbs dest = aag.subject)
    {G : State Z → Prop}
    (hSusp : IV aag (fun s => PasRefined aag s ∧ G s) (suspend src : SMonad Z Unit) (fun _ s => PasRefined aag s)) (hRestart : PIV aag (restart dest : SMonad Z Unit))
    (sS rT tF tI : Bool) (arch : ArchCopyRegisterSets) :
    ∀ σ : State Z, PasRefined aag σ → G σ → ∀ y ∈ ((invokeTcb (.copyRegisters dest src sS rT tF tI arch) : PMonad Z (List Data)) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  intro σ hp hg y hy
  simp only [invokeTcb] at hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  refine (?_ : IV aag (fun s => PasRefined aag s ∧ G s) _ (fun _ s => PasRefined aag s)) σ ⟨hp, hg⟩ (a, s') ha
  refine IV.bind (Q' := fun _ s => PasRefined aag s)
    (IV.when _ (fun _ => hSusp) fun _ h _ => h.1) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => hRestart) fun _ => ?_
  refine PIV.bind (archGetSanitiseRegisterInfo_piv _) fun guest => ?_
  refine PIV.bind (PIV.when _ fun _ => ?_) fun _ => ?_
  · exact PIV.bind (PIV.mapMx (fun r => copyReg_piv hs hd guest r) _) fun _ =>
      PIV.bind (PIV.asUser hd) fun _ => PIV.asUser hd
  refine PIV.bind (PIV.when _ fun _ => PIV.mapMx (fun r => copyReg_piv hs hd guest r) _) fun _ => ?_
  refine PIV.bind (PIV.gets _) fun cur => PIV.bind (archPostModifyRegisters_piv cur hd) fun _ => ?_
  exact PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

/-- `TCBWriteRegisters`. -/
theorem fl4InvokeTcb_writeRegisters_pive (hmq : aag.mayEditReadyQueues) {dest : ObjRef}
    (hd : aag.objAbs dest = aag.subject) (hRestart : PIV aag (restart dest : SMonad Z Unit))
    (rT : Bool) (values : List Word) (arch : ArchCopyRegisterSets) :
    PIVE aag (invokeTcb (.writeRegisters dest rT values arch) : PMonad Z (List Data)) := by
  simp only [invokeTcb]
  refine PIVE.liftE ?_
  refine PIV.bind (PIV.gets _) fun cur => PIV.bind (archGetSanitiseRegisterInfo_piv _) fun guest => ?_
  refine PIV.bind (PIV.asUser hd) fun _ => PIV.bind (archPostModifyRegisters_piv cur hd) fun _ => ?_
  refine PIV.bind (PIV.when _ fun _ => hRestart) fun _ => ?_
  exact PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

/-- `TCBReadRegisters`. `hSusp`: the c1 triple. -/
theorem fl4InvokeTcb_readRegisters_pive {src : ObjRef} (hs : aag.objAbs src = aag.subject)
    {G : State Z → Prop}
    (hSusp : IV aag (fun s => PasRefined aag s ∧ G s) (suspend src : SMonad Z Unit) (fun _ s => PasRefined aag s))
    (sS : Bool) (n : Word) (arch : ArchCopyRegisterSets) :
    ∀ σ : State Z, PasRefined aag σ → G σ → ∀ y ∈ ((invokeTcb (.readRegisters src sS n arch) : PMonad Z (List Data)) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  intro σ hp hg y hy
  simp only [invokeTcb] at hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  refine (?_ : IV aag (fun s => PasRefined aag s ∧ G s) _ (fun _ s => PasRefined aag s)) σ ⟨hp, hg⟩ (a, s') ha
  refine IV.bind (Q' := fun _ s => PasRefined aag s)
    (IV.when _ (fun _ => hSusp) fun _ h _ => h.1) fun _ => ?_
  exact PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.pure _) fun _ => PIV.asUser hs

/-- `TCBSetTLSBase`. -/
theorem fl4InvokeTcb_setTLSBase_pive (hmq : aag.mayEditReadyQueues) {tcb : ObjRef}
    (ht : aag.objAbs tcb = aag.subject) (base : Word) :
    PIVE aag (invokeTcb (.setTLSBase tcb base) : PMonad Z (List Data)) := by
  simp only [invokeTcb, invokeTcb]
  refine PIVE.liftE ?_
  refine PIV.bind (archGetSanitiseRegisterInfo_piv _) fun _ => PIV.bind (PIV.asUser ht) fun _ => ?_
  exact PIV.bind (PIV.gets _) fun _ => PIV.bind (PIV.when _ fun _ => rescheduleRequired_piv hmq) fun _ => PIV.pure _

end

end Fl4Proofs.P4
