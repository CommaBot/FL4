/-
P3 (AArch64): the WriteRegisters scheduler continuation over the merged relation.

**`tcbWriteRegisters_contA`**: from the paired state after the register writes and the
`FaultIP -> NextIP` copy, the optional restart refines `fl4TcbRestart` and the current-destination
reschedule is skipped on both sides (the target is not the current thread). The two abstract
equations are the `hRestart` / `hReschedule` inputs of `tcbWriteRegisters_specOutcomeA`.

[S]: `TcbRestartReadyA`, `hidle`. [P]: the platform premises of `restart_refinesA`. No [J].
-/
import Fl4ProofsA64.P3.TcbRegsContA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
open Fl4Spec
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The WriteRegisters scheduler continuation** (module docstring). -/
theorem tcbWriteRegisters_contA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {sIp : S} {a : A} {σ σIp : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack sIp σIp) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {dest : U64} (ht : dest ∈ Z.T) (hOther : dest ≠ L.curW sIp) (resume : Bool)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr dest ≠ m.idleThreadOf c)
    (ready : resume = true → ∃ x, TcbRestartReadyA st Z m κ N E R sIp σIp dest x) :
    (do
      let r ← if resume then sched.restart st ar sIp a dest else ok (sIp, a)
      let t ← sched.cur_thread st r.1
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq dest t
      if b then
        let s' ← sched.reschedule_required st r.1
        ok (s', r.2)
      else ok (r.1, r.2)) ⦃ r => r.2 = a ∧ ∃ σ1 stack',
        (Fl4Spec.NonDet.when resume (fl4TcbRestart (Z := Unit) (specPtr dest))) σIp = ({((), σ1)}, False) ∧
        (Fl4Spec.NonDet.when (specPtr dest = σIp.curThread) (rescheduleRequired (Z := Unit))) σ1 =
          ({((), σ1)}, False) ∧
        TcbIpcViewsA st Z m κ N E R Bf stack' r.1 σ1 ⦄ := by
  refine WP.spec_bind (tcbRestartIf_contA (a := a) hP P hc hmb hmbF hmax htu V hC0 ht resume hidle ready) ?_
  rintro ⟨s1, a1⟩ ⟨ha, σ1, stk1, hR, V1⟩
  have hcur : L.curW s1 = L.curW sIp :=
    specPtr_inj (V1.rel.curThread_curW.symm.trans ((V.rel.curThread_eq V1.rel).trans V.rel.curThread_curW))
  have hne : dest ≠ L.curW s1 := by rw [hcur]; exact hOther
  have hspecNe : specPtr dest ≠ σIp.curThread := by
    rw [V.rel.curThread_curW]
    exact fun e => hOther (specPtr_inj e)
  have hskip : (Fl4Spec.NonDet.when (specPtr dest = σIp.curThread) (rescheduleRequired (Z := Unit))) σ1 =
      ({((), σ1)}, False) := by
    unfold Fl4Spec.NonDet.when
    rw [if_neg hspecNe]
    rfl
  simp only [cur_thread_ok, bind_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq, if_neg hne,
    WP.spec_ok]
  exact ⟨ha, σ1, stk1, hR, hskip, V1⟩

end
end
end Fl4ProofsA64.P3.Endp
