/-
Equivalence proofs for `Fl4SpecA64/Invocations.lean` directly against unmodified
`L4vRefA64.Spec.{ArchInvocation_A, Invocations_A}`.
-/
import L4vRefA64.Equiv.Structures

namespace L4vRefA64.Equiv.Invocations

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open Fl4SpecA64
open Classical

noncomputable section

theorem ptInvCap_eq (i : ArchInvocation_A.page_table_invocation) :
    (embPageTableInv i).ptInvCap = embArchCap i.pt_inv_cap := by
  cases i <;> rfl

theorem ptInvCslot_eq (i : ArchInvocation_A.page_table_invocation) :
    (embPageTableInv i).ptInvCslot = i.pt_inv_cslot := by
  cases i <;> rfl

theorem pgInvCap_eq (i : ArchInvocation_A.page_invocation)
    (h : match i with | .PageMap .. | .PageUnmap .. => True | _ => False) :
    (embPageInv i).pgInvCap = embArchCap i.pg_inv_cap := by
  cases i <;> first | rfl | cases h

theorem pgInvCslot_eq (i : ArchInvocation_A.page_invocation) :
    (embPageInv i).pgInvCslot = i.pg_inv_cslot := by
  cases i <;> rfl

theorem pgInvEntries_eq (i : ArchInvocation_A.page_invocation)
    (h : match i with | .PageMap .. => True | _ => False) :
    (embPageInv i).pgInvEntries =
      (embPTE i.pg_inv_entries.1, i.pg_inv_entries.2.1, i.pg_inv_entries.2.2) := by
  cases i with
  | PageMap c s e => rcases e with ⟨p, r, l⟩; rfl
  | _ => cases h

theorem vcpuInvVcpu_eq (i : ArchInvocation_A.vcpu_invocation) :
    (embVcpuInv i).vcpuInvVcpu = i.vcpu_inv_vcpu := by
  cases i <;> rfl

theorem archDefaultExtraRegisters_eq :
    Fl4SpecA64.ArchDefaultExtraRegisters =
      embArchCopyRegSets ArchInvocation_A.ArchDefaultExtraRegisters := rfl

theorem tcTarget_eq (i : Invocations_A.tcb_invocation) :
    (embTcbInv i).tcTarget = i.tc_target := by
  cases i <;> rfl

theorem tcSlot_eq (i : Invocations_A.tcb_invocation) :
    (embTcbInv i).tcSlot = i.tc_slot := by
  cases i <;> rfl

theorem tcNewFaultHandler_eq (i : Invocations_A.tcb_invocation)
    (h : match i with | .ThreadControlCaps .. | .ThreadControlSched .. => True | _ => False) :
    (embTcbInv i).tcNewFaultHandler =
      i.tc_new_fault_handler.map (fun (c, s) => (embCap c, s)) := by
  cases i <;> first | rfl | cases h

theorem tcNewTimeoutHandler_eq (i : Invocations_A.tcb_invocation)
    (h : match i with | .ThreadControlCaps .. => True | _ => False) :
    (embTcbInv i).tcNewTimeoutHandler =
      i.tc_new_timeout_handler.map (fun (c, s) => (embCap c, s)) := by
  cases i <;> first | rfl | cases h

theorem tcNewCroot_eq (i : Invocations_A.tcb_invocation)
    (h : match i with | .ThreadControlCaps .. => True | _ => False) :
    (embTcbInv i).tcNewCroot =
      i.tc_new_croot.map (fun (c, s) => (embCap c, s)) := by
  cases i <;> first | rfl | cases h

theorem tcNewVroot_eq (i : Invocations_A.tcb_invocation)
    (h : match i with | .ThreadControlCaps .. => True | _ => False) :
    (embTcbInv i).tcNewVroot =
      i.tc_new_vroot.map (fun (c, s) => (embCap c, s)) := by
  cases i <;> first | rfl | cases h

theorem tcNewBuffer_eq (i : Invocations_A.tcb_invocation)
    (h : match i with | .ThreadControlCaps .. => True | _ => False) :
    (embTcbInv i).tcNewBuffer =
      i.tc_new_buffer.map (fun (v, o) => (v, o.map (fun (c, s) => (embCap c, s)))) := by
  cases i <;> first | rfl | cases h

theorem tcNewMcpriority_eq (i : Invocations_A.tcb_invocation) :
    (embTcbInv i).tcNewMcpriority = i.tc_new_mcpriority := by
  cases i <;> rfl

theorem tcNewPriority_eq (i : Invocations_A.tcb_invocation) :
    (embTcbInv i).tcNewPriority = i.tc_new_priority := by
  cases i <;> rfl

theorem tcNewSc_eq (i : Invocations_A.tcb_invocation) :
    (embTcbInv i).tcNewSc = i.tc_new_sc := by
  cases i <;> rfl

theorem domThread_eq (i : Invocations_A.domain_invocation) :
    (embDomainInv i).domThread = i.dom_thread := by
  cases i <;> rfl

theorem domDomain_eq (i : Invocations_A.domain_invocation) :
    (embDomainInv i).domDomain = i.dom_domain := by
  cases i <;> rfl

theorem domIndex_eq (i : Invocations_A.domain_invocation) :
    (embDomainInv i).domIndex = i.dom_index := by
  cases i <;> rfl

theorem domDuration_eq (i : Invocations_A.domain_invocation) :
    (embDomainInv i).domDuration = i.dom_duration := by
  cases i <;> rfl

end
end L4vRefA64.Equiv.Invocations
