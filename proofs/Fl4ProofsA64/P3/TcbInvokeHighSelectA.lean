/-
P3 (AArch64): SetHighVSpace's selection before the actual slot replacement.
[J] S3 supplies the tagged ASID and object observation at lookup.
[S] The target stall has no effects.
-/
import Fl4ProofsA64.P3.TcbInvokeSlotPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
variable {s sRestart : S} {a : A} {t src root hit asid : U64} {ctx : tcb.Ctx}

private theorem setHighVSpace_selectA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      tcb.decode_set_high_vspace st ar s a t ctx := by
  rw [tcbSetHighVSpace_programA hst]
  have h : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by
    rw [fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetPACKeys]
    decide
  simp only [tcb.decode_arch, if_neg h]

theorem tcbSetHighVSpace_truncatedA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok none) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [setHighVSpace_selectA hst]
  simp only [tcb.decode_set_high_vspace, he, bind_ok, error.truncated]

/-- A present Null cap clears the high slot through the real installer. -/
theorem tcbSetHighVSpace_clearA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok (some src))
    (hc : obj.Slot.cap st src s = ok .Null) (hr : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      tcb.install_tcb_cap st ar sRestart a t ctx.slot layout.tcb.SLOT_HIGH_VSPACE .Null src := by
  rw [setHighVSpace_selectA hst]
  simp only [tcb.decode_set_high_vspace, he, hc, hr, bind_ok]

/-- The mapped root must be the exact live object in the tagged high ASID
entry before derivation and Restart. -/
theorem tcbSetHighVSpace_liveA {newCap : capability.Cap}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok (some src))
    (hc : obj.Slot.cap st src s = ok (.HighVSpace root true asid))
    (hfind : vspace.find_high_asid st s asid = ok (.Ok root))
    (hd : objects.derive_cap st s src (.HighVSpace root true asid) = ok (.Ok newCap))
    (hr : tcb.restart_caller st s = ok sRestart) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      tcb.install_tcb_cap st ar sRestart a t ctx.slot layout.tcb.SLOT_HIGH_VSPACE newCap src := by
  rw [setHighVSpace_selectA hst]
  simp only [tcb.decode_set_high_vspace, he, hc, hfind, hd, hr, bind_ok, ite_true,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem tcbSetHighVSpace_lookupErrorA {e : error.LookupFault}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok (some src))
    (hc : obj.Slot.cap st src s = ok (.HighVSpace root true asid))
    (hfind : vspace.find_high_asid st s asid = ok (.Err e)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  rw [setHighVSpace_selectA hst]
  simp only [tcb.decode_set_high_vspace, he, hc, hfind, bind_ok, ite_true, error.invalid_cap]

theorem tcbSetHighVSpace_identityErrorA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (he : tcb.extra ctx 0#usize = ok (some src))
    (hc : obj.Slot.cap st src s = ok (.HighVSpace root true asid))
    (hfind : vspace.find_high_asid st s asid = ok (.Ok hit)) (hne : hit ≠ root) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  rw [setHighVSpace_selectA hst]
  simp only [tcb.decode_set_high_vspace, he, hc, hfind, bind_ok, ite_true, if_neg hne, error.invalid_cap]

end
end Fl4ProofsA64.P3
