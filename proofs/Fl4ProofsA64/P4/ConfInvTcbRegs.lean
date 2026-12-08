/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: the register and field arms** (`invokeTcb`, l4v `invoke_tcb_reads_respects`): `setTLSBase` here; the rest of the arms
(read / write / copy registers, flags) follow the same shape.

An arm is a single outcome (`setTLSBase_out`): the target TCB gets one sanitised register written (`asUser`, `sanitiseRegister` at the target's VCPU link), and when the target is
the current thread `rescheduleRequired` sets the scheduler action to `chooseNewThread`. In two related runs the target is the subject's (a thread cap confers `control`, and
`control` stays in one label), so its TCB is equal; the scheduler action is equal (`ReadsEquiv`).

**Scope [S]**: `NoSwitch` in both runs (the scheduler action is not `switchThread`): `rescheduleRequired` otherwise reads the switch target's context; removed by C5 (as C3d).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFaultReply
import Fl4ProofsA64.P4.ConfSched
import Fl4ProofsA64.P4.ConfDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem archGetSanitise_eq {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    archGetSanitiseRegisterInfo (Z := Unit) t σ = ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
  unfold archGetSanitiseRegisterInfo
  rw [nd_bind_singleA (show archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) by
    unfold archThreadGet
    rw [nd_bind_singleA (getTcb_oneA hk)]
    rfl)]
  rfl

/-- The TCB after `setTLSBase`'s register write. -/
def tlsTcb (x : Tcb) (v : Word) : Tcb :=
  { x with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet x.tcbArch) tlsBaseRegister
    (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v)) x.tcbArch }

/-- The state after `setTLSBase tcb v`. -/
def tlsStep (σ : State Unit) (tcb : ObjRef) (x : Tcb) (v : Word) : State Unit :=
  if tcb = σ.curThread then schedUpd (updK σ tcb (.tcb (tlsTcb x v))) .chooseNewThread else updK σ tcb (.tcb (tlsTcb x v))

theorem setTLSBase_out {σ : State Unit} {tcb : ObjRef} {x : Tcb} {v : Word} (hk : σ.kheap tcb = some (.tcb x)) (hs : NoSwitch σ) :
    ExceptT.run (invokeTcb (Z := Unit) (.setTLSBase tcb v)) σ = ({(Except.ok [], tlsStep σ tcb x v)}, False) := by
  have hm : (do
        let sanitiseInfo ← archGetSanitiseRegisterInfo (Z := Unit) tcb
        asUser tcb <| setRegister tlsBaseRegister (Fl4SpecA64.sanitiseRegister sanitiseInfo tlsBaseRegister v)
        let cur ← NonDet.gets fun s : State Unit => s.curThread
        NonDet.when (tcb = cur) rescheduleRequired
        return [] : SMonad Unit (List Data)) σ = ({([], tlsStep σ tcb x v)}, False) := by
    rw [nd_bind_one (archGetSanitise_eq hk)]
    rw [nd_bind_one (asUser_writeA hk (f := setRegister tlsBaseRegister (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v))
      (u := setRegUc (archTcbContextGet x.tcbArch) tlsBaseRegister (Fl4SpecA64.sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister v)) rfl)]
    rw [nd_gets_bind]
    have hc : ∀ o, (updK σ tcb o).curThread = σ.curThread := fun _ => rfl
    have key : ∀ o, rescheduleRequired (Z := Unit) (updK σ tcb o) = ({((), schedUpd (updK σ tcb o) .chooseNewThread)}, False) :=
      fun o => rescheduleRequired_eq (fun p => hs p)
    unfold NonDet.when tlsStep
    simp only [hc]
    by_cases h : tcb = σ.curThread
    · rw [if_pos h, if_pos h, nd_bind_one (key _)]
      rfl
    · rw [if_neg h, if_neg h]
      erw [nd_pure_bind']
      rfl
  unfold invokeTcb
  show NonDet.bind _ (fun a => NonDet.pure (Except.ok a)) σ = _
  rw [nd_bind_one' hm]
  rfl

/-- **`setTLSBase` respects reads**: the target is the subject's, `NoSwitch` in both runs. -/
theorem setTLSBase_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {tcb : ObjRef} {v : Word} (hown : aag.objAbs tcb = aag.subject) {xs xt : Tcb} (hks : s.kheap tcb = some (.tcb xs))
    (hkt : t.kheap tcb = some (.tcb xt)) (hns : NoSwitch s) (hnt : NoSwitch t) :
    ReadsEquiv aag (tlsStep s tcb xs v) (tlsStep t tcb xt v) ∧ AffectsEquiv aag l (tlsStep s tcb xs v) (tlsStep t tcb xt v) := by
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown) : aag.canRead tcb ∨ aag.canAffect l tcb)
  rw [hks, hkt] at e
  obtain rfl : xs = xt := by simpa using e
  have W := write2_equiv hI hA tcb (NonArch.tcb (tlsTcb xs v)) (NonArch.tcb (tlsTcb xs v)) (fun _ => rfl)
  unfold tlsStep
  rw [← hI.curThread]
  by_cases h : tcb = s.curThread
  · rw [if_pos h, if_pos h]
    exact ⟨W.1.schedUpd_same _, W.2.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg h]
    exact W

end

end Fl4ProofsA64.P4
