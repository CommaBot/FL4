/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, the premise of the four-class event stage is satisfiable**. `xwc4fl_pre`: on the system-call
worlds `xwsy_st` (`NBSend` on a notification cap) `XflevEvPre2` holds, so `xc4fl_callKernel_rr` / `xc4fl_entry_rr` are not vacuous there.
The invoked cap is shared with l4v, so this exercises the premise's shape only; it does not run Thread, Untyped, IRQControl or arch caps.
**Not witnessed (open): `fl4KernelEntrySyscall` as one theorem.** The worlds have `FaultIP ≠ NextIP - 2`, so the written state of the entry
is not one of them, and the kernel facts (`xwsy_*`, 715 lines) are stated for those concrete states; a world with `FaultIP = NextIP - 2`
needs them rebuilt. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4EvX2
import Fl4Proofs.P4.ConfWitFl4EvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

theorem xwc4fl_pre (b : Bool) : XflevEvPre2 (xwsy_st b) (.syscallEvent .sysNBSend) := by
  intro s1 h1 s2 h2
  have e1 : s1 = xwsy_e0 b := (Prod.mk.inj (uts_mem h1)).2
  rw [e1] at h2
  have e2 : s2 = xwsy_e0 b := (Prod.mk.inj (checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) h2)).2
  rw [e2]
  intro cptr s hc
  have k : (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1 b
  have creg : (getCapReg cap_register : SMonad DetExt CapRef) (xwsy_e0 b) = ({(xwsy_cref, xwsy_e0 b)}, False) :=
    getCapReg_eqX (σ := xwsy_e0 b) (x := xwsy_tcb) k cap_register
  rw [creg] at hc
  obtain ⟨ec, es⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hc)
  rw [ec, es]
  have m : (getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b) = ({(xwsy_mi, xwsy_e0 b)}, False) :=
    getMessageInfo_eq k
  have shared : ∀ info s0, (info, s0) ∈ ((getMessageInfo (xwsy_e0 b).curThread : SMonad DetExt MessageInfo) (xwsy_e0 b)).1 →
      ∀ a s1', (Except.ok a, s1') ∈ ((frontX (xwsy_e0 b).curThread xwsy_cref info : FMonad DetExt _) s0).1 →
        XflevShared a.2.1 := fun info s0 mi a s1' fr => by
    have mi' : (info, s0) ∈ ((getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b)).1 := mi
    rw [m] at mi'
    obtain ⟨-, es0⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp mi')
    rw [es0] at fr
    obtain ⟨slot, cap, ex, buf⟩ := a
    obtain ⟨-, -, -, -, -, look⟩ := frontX_ok (xwsy_frontPre b) fr
    have look' : (Except.ok (cap, slot), xwsy_e0 b) ∈
        ((lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) (xwsy_e0 b)).1 := look
    rw [xwsy_look] at look'
    have e := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp look')).1
    show XflevShared cap
    rw [(Prod.mk.inj e).1]
    exact trivial
  refine ⟨fun info s0 mi a s1' fr args s2' hg => ?_, fun info s0 mi a s1' fr i s2' hi => ?_, fun h => nomatch h⟩
  · have sh := shared info s0 mi a s1' fr
    obtain ⟨slot, cap, ex, buf⟩ := a
    cases cap <;> first | exact sh.elim | trivial
  · have sh := shared info s0 mi a s1' fr
    have Di := (xflev_step (fp := false) (cptr := xwsy_cref) (thread := (xwsy_e0 b).curThread) (info := info) sh s1').2 i s2' hi
    cases i <;> first | exact Di.elim | trivial

end

end Fl4Proofs.P4
