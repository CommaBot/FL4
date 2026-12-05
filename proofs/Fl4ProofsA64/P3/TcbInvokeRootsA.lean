/-
P3 (AArch64): the CSpace and VSpace root checks shared by Configure and
SetSpace. [J] The existing capability projection supplies CapWfA at the
result of derivation, including level zero on a Stage-2 root.
-/
import Fl4ProofsA64.P3.TcbInvokeSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

/-- The concrete predicate and the Ext predicate accept precisely the
same derived native and Stage-2 VTable roots. -/
theorem tcbVtableRoot_eqA (c : capability.Cap) (h : CapWfA c) :
    vspace.is_valid_vtable_root c =
      ok (isValidVtableRoot (absCapA c) || fl4MappedStage2Root (absCapA c)) := by
  cases c <;> try rfl
  case Frame p size rights dev mapped stage2 asid va =>
    cases stage2 <;> rfl
  case Pml4 p mapped a =>
    cases mapped <;> rfl
  case Ept p level mapped a v =>
    have hz : level = 0#u64 := UScalar.eq_of_val_eq h.1
    subst level
    cases mapped <;> rfl

section
variable {S : Type} {st : machine.Store S} {s : S}
variable {t cdata vdata cslot vslot ctable vtable : U64}

/-- Given successful derivation, both root decoders use the same VTable
guard, after checking both deletion guards and the derived CNode. -/
theorem tcbDeriveRoots_postA {p radix guardSize guard : U64} {vcap : capability.Cap}
    (hcslot : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok ctable)
    (hvslot : obj.Tcb.slot t layout.tcb.SLOT_VTABLE = ok vtable)
    (hcd : cdt.slot_cap_long_running_delete st s ctable = ok false)
    (hvd : cdt.slot_cap_long_running_delete st s vtable = ok false)
    (hcr : tcb.derive_with_data st s cslot cdata = ok (.Ok (.CNode p radix guardSize guard)))
    (hvr : tcb.derive_with_data st s vslot vdata = ok (.Ok vcap))
    (hwf : CapWfA vcap) :
    tcb.derive_roots st s t cdata vdata cslot vslot =
      if isValidVtableRoot (absCapA vcap) || fl4MappedStage2Root (absCapA vcap) then
        ok (.Ok (.CNode p radix guardSize guard, vcap))
      else ok (.Err (.Sys .IllegalOperation)) := by
  simp only [tcb.derive_roots, hcslot, hvslot, hcd, hvd, hcr, hvr, bind_ok, Bool.false_eq_true,
    ite_false, ite_true, core.result.Result.Insts.CoreOpsTry.branch, tcb.is_cnode,
    tcbVtableRoot_eqA vcap hwf, error.illegal]

end
end Fl4ProofsA64.P3
