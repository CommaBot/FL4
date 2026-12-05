/-
P3 (AArch64): TCB invocation dispatch and rejection.
[S] A quiet second-phase dispatch requires both the target and the
bound guest's RUN_CALLER stall checks to be inactive.
-/
import Fl4ProofsA64.P3.CnodeFrontA
import Fl4ProofsA64.P1.LocalTimerSet

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s : S} {a : A} {lbl len slot buf t : U64} {block call donate first : Bool}
variable {extra : Array obj.Slot 3#usize}

theorem decodeTcb_programA :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) block call donate first buf extra =
      if first then ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a)
      else tcb.decode st ar s a lbl t ⟨len, buf, call, slot, extra⟩ := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
variable {s : S} {a : A} {t cpu here v : U64}

/-- A selected actor is either local or is not current on its own core. -/
def tcbStallGuardA (st : machine.Store S) (s : S) (t cpu here : U64) : Prop :=
  cpu = here ∨ ∃ curr, obj.node_get st s cpu layout.node.CUR_THREAD = ok curr ∧ curr ≠ t

/-- [S] Both checks in the actual extracted stall are quiet. -/
theorem tcb_stall_noneA
    (haff : obj.Tcb.affinity st t s = ok cpu) (hcpu : st.cur_cpu s = ok here)
    (ht : tcbStallGuardA st s t cpu here)
    (hv : vcpu.bound st s t = ok v)
    (hg : v = 0#u64 ∨ ∃ caller,
      st.read s (core.num.U64.wrapping_add v vcpu.RUN_CALLER) = ok caller ∧
      (caller = 0#u64 ∨ ∃ ccpu, obj.Tcb.affinity st caller s = ok ccpu ∧
        tcbStallGuardA st s caller ccpu here)) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) := by
  have firstOk :
      (if (cpu != here) = true then do
        let curr ← obj.node_get st s cpu layout.node.CUR_THREAD
        let (s1, a1) ← if curr = t then do
          let a' ← ar.remote_stall a cpu
          smp.remote_reschedule st ar s a' cpu
        else ok (s, a)
        ok (s1, a1, t)
      else ok (s, a, t)) = ok (s, a, t) := by
    rcases ht with h | ⟨curr, hcurr, hne⟩
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false]
    · by_cases h : cpu = here
      · simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false]
      · simp only [bne_iff_ne, hcurr, bind_ok, if_neg hne, uncurry_apply_pair, ite_self]
  simp only [smp.remote_tcb_stall, haff, hcpu, bind_ok, firstOk, uncurry_apply_pair, hv]
  by_cases h : v = 0#u64
  · simp [h]
  · obtain ⟨caller, hread, hcaller⟩ := hg.resolve_left h
    by_cases hc : caller = 0#u64
    · simp [h, hc, lift, hread, bind_ok]
    · obtain ⟨ccpu, hcaff, hlocal⟩ := hcaller.resolve_left hc
      by_cases heq : ccpu = here
      · simp [h, hc, lift, hread, bind_ok, hcaff, hcpu, heq]
      · obtain ⟨ccur, hccur, hne⟩ := hlocal.resolve_left heq
        simp [h, hc, lift, hread, bind_ok, hcaff, hcpu, heq, hccur, hne]

end

/-- FL4's ABI TCB labels, all of which fit in the 52-bit message label. -/
def tcbLabelNumberA (n : Nat) : Prop := (2 ≤ n ∧ n ≤ 20) ∨ n = 72 ∨ n = 73

instance (n : Nat) : Decidable (tcbLabelNumberA n) := inferInstanceAs
  (Decidable ((2 ≤ n ∧ n ≤ 20) ∨ n = 72 ∨ n = 73))

def tcbLabelA : Fl4Label → Bool
  | .spec (.genInvocationLabel .tcbReadRegisters) => true
  | .spec (.genInvocationLabel .tcbWriteRegisters) => true
  | .spec (.genInvocationLabel .tcbCopyRegisters) => true
  | .spec (.genInvocationLabel .tcbConfigure) => true
  | .spec (.genInvocationLabel .tcbSetPriority) => true
  | .spec (.genInvocationLabel .tcbSetMCPriority) => true
  | .spec (.genInvocationLabel .tcbSetSchedParams) => true
  | .spec (.genInvocationLabel .tcbSetTimeoutEndpoint) => true
  | .spec (.genInvocationLabel .tcbSetIPCBuffer) => true
  | .spec (.genInvocationLabel .tcbSetSpace) => true
  | .spec (.genInvocationLabel .tcbSuspend) => true
  | .spec (.genInvocationLabel .tcbResume) => true
  | .spec (.genInvocationLabel .tcbBindNotification) => true
  | .spec (.genInvocationLabel .tcbUnbindNotification) => true
  | .spec (.genInvocationLabel .tcbSetTLSBase) => true
  | .spec (.genInvocationLabel .tcbSetFlags) => true
  | .ext .tcbReadFpu => true
  | .ext .tcbWriteFpu => true
  | .ext .tcbSetTimer => true
  | .ext .tcbSetPACKeys => true
  | .ext .tcbSetHighVSpace => true
  | _ => false

set_option maxRecDepth 8000 in
private theorem tcbLabel_tableA : ∀ n, n < 74 →
    tcbLabelA ((fl4Numbering[n]?).getD (.spec (.genInvocationLabel .invalidInvocation))) =
      decide (tcbLabelNumberA n) := by
  decide

theorem tcbLabel_eqA (label : Data) :
    tcbLabelA (fl4LabelOf label) = decide (tcbLabelNumberA label.toNat) := by
  unfold fl4LabelOf
  by_cases h : label.toNat < 74
  · exact tcbLabel_tableA _ h
  · rw [List.getElem?_eq_none (by show 74 ≤ label.toNat; omega)]
    have hout : ¬ tcbLabelNumberA label.toNat := by unfold tcbLabelNumberA; omega
    simp [tcbLabelA, hout]

theorem decodeTcb_firstPhase_specA (label : Data) (args : List Data) (t : ObjRef)
    (slot : CslotPtr) (caps : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (call : Bool) (index : CapRef) :
    fl4DecodeInvocation (Z := Unit) call true label args index slot (.threadCap t) caps buf =
      Fl4Spec.NonDetE.throwError (.invalidCapability 0) := rfl

private theorem decodeTcb_unknownLabel_specA (l : Fl4Label) (h : tcbLabelA l = false)
    (args : List Data) (t : ObjRef) (slot : CslotPtr) (caps : List (Cap × CslotPtr))
    (buf : Option ObjRef) :
    fl4DecodeTcbInvocation (Z := Unit) l args (.threadCap t) slot caps buf =
      Fl4Spec.NonDetE.throwError .illegalOperation := by
  have hz : genInvocationType (0#64 : Data) = .invalidInvocation :=
    gen_specWordA (.ext .tcbReadFpu)
  cases l with
  | ext e =>
    cases e <;> simp only [tcbLabelA, Bool.true_eq_false] at h <;>
      simp [fl4DecodeTcbInvocation, decodeFl4TcbExt?, decodeTcbInvocation, hz,
        Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]
  | spec l =>
    cases l with
    | archInvocationLabel g =>
      simp [fl4DecodeTcbInvocation, decodeTcbInvocation, gen_specWordA, fl4GenA,
        Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]
    | genInvocationLabel g =>
      cases g <;> simp only [tcbLabelA, Bool.true_eq_false] at h <;>
        simp [fl4DecodeTcbInvocation, decodeTcbInvocation, gen_specWordA, fl4GenA,
          Fl4Spec.NonDetE.liftME, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]

theorem decodeTcb_unknown_specA {label : Data} (h : ¬ tcbLabelNumberA label.toNat)
    (args : List Data) (t : ObjRef) (slot : CslotPtr) (caps : List (Cap × CslotPtr))
    (buf : Option ObjRef) (call : Bool) (index : CapRef) :
    fl4DecodeInvocation (Z := Unit) call false label args index slot (.threadCap t) caps buf =
      Fl4Spec.NonDetE.throwError .illegalOperation := by
  have hlabel : tcbLabelA (fl4LabelOf label) = false := by rw [tcbLabel_eqA]; simp [h]
  exact decodeTcb_unknownLabel_specA _ hlabel args t slot caps buf

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
variable {s : S} {a : A} {lbl t : U64} {ctx : tcb.Ctx}

private theorem tcbLabel_ne_rangeA (h : ¬ tcbLabelNumberA lbl.val)
    {n : U64} (hn : tcbLabelNumberA n.val) : lbl ≠ n := fun e => h (e ▸ hn)

set_option maxHeartbeats 4000000 in
/-- [S] The unknown-label branch runs the actual target stall before I.
The message label bound excludes the disabled raw u64 sentinels. -/
theorem decodeTcb_unknown_programA (habi : lbl.val < 2 ^ 52)
    (hout : ¬ tcbLabelNumberA lbl.val) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a lbl t ctx = ok (.Err (.Sys .IllegalOperation), s, a) := by
  have hmax : lbl ≠ core.num.U64.MAX := by
    intro e
    rw [e] at habi
    exact (by decide : ¬ core.num.U64.MAX.val < 2 ^ 52) habi
  have hn (n : U64) (h : tcbLabelNumberA n.val) : lbl ≠ n := tcbLabel_ne_rangeA hout h
  unfold tcb.decode
  simp only [hst, bind_ok, uncurry_apply_pair,
    if_neg (hn fl4_abi.label.TCBSetPACKeys (by rw [fl4_abi.label.TCBSetPACKeys]; decide)),
    if_neg (hn fl4_abi.label.TCBSetHighVSpace (by rw [fl4_abi.label.TCBSetHighVSpace]; decide)),
    if_neg (hn fl4_abi.label.TCBReadRegisters (by rw [fl4_abi.label.TCBReadRegisters]; decide)),
    if_neg (hn fl4_abi.label.TCBWriteRegisters (by rw [fl4_abi.label.TCBWriteRegisters]; decide)),
    if_neg (hn fl4_abi.label.TCBCopyRegisters (by rw [fl4_abi.label.TCBCopyRegisters]; decide)),
    if_neg (hn fl4_abi.label.TCBSuspend (by rw [fl4_abi.label.TCBSuspend]; decide)),
    if_neg (hn fl4_abi.label.TCBResume (by rw [fl4_abi.label.TCBResume]; decide)),
    if_neg (hn fl4_abi.label.TCBConfigure (by rw [fl4_abi.label.TCBConfigure]; decide)),
    if_neg (hn fl4_abi.label.TCBSetPriority (by rw [fl4_abi.label.TCBSetPriority]; decide)),
    if_neg (hn fl4_abi.label.TCBSetMCPriority (by rw [fl4_abi.label.TCBSetMCPriority]; decide)),
    if_neg (hn fl4_abi.label.TCBSetSchedParams (by rw [fl4_abi.label.TCBSetSchedParams]; decide)),
    if_neg (hn fl4_abi.label.TCBSetIPCBuffer (by rw [fl4_abi.label.TCBSetIPCBuffer]; decide)),
    if_neg (hn fl4_abi.label.TCBSetSpace (by rw [fl4_abi.label.TCBSetSpace]; decide)),
    if_neg (hn fl4_abi.label.TCBSetTimeoutEndpoint (by rw [fl4_abi.label.TCBSetTimeoutEndpoint]; decide)),
    if_neg (hn fl4_abi.label.TCBBindNotification (by rw [fl4_abi.label.TCBBindNotification]; decide)),
    if_neg (hn fl4_abi.label.TCBUnbindNotification (by rw [fl4_abi.label.TCBUnbindNotification]; decide)),
    if_neg (hn fl4_abi.label.TCBSetTLSBase (by rw [fl4_abi.label.TCBSetTLSBase]; decide)),
    if_neg (hn fl4_abi.label.TCBSetFlags (by rw [fl4_abi.label.TCBSetFlags]; decide)),
    if_neg (hn fl4_abi.label.TCBSetTimer (by rw [fl4_abi.label.TCBSetTimer]; decide)),
    if_neg (hn fl4_abi.label.TCBReadFPU (by rw [fl4_abi.label.TCBReadFPU]; decide)),
    if_neg (hn fl4_abi.label.TCBWriteFPU (by rw [fl4_abi.label.TCBWriteFPU]; decide)),
    fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBConfigureSingleStepping,
    fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint,
    if_neg hmax]

set_option hygiene false in
local macro "tcb_dispatch" : tactic => `(tactic|
  (unfold tcb.decode
   rw [hst]
   simp (config := { decide := true }) only [bind_ok, uncurry_apply_pair,
     fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace,
     fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters,
     fl4_abi.label.TCBCopyRegisters, fl4_abi.label.TCBSuspend,
     fl4_abi.label.TCBResume, fl4_abi.label.TCBConfigure,
     fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
     fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetIPCBuffer,
     fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSetTimeoutEndpoint,
     fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification,
     fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetFlags,
     fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU,
     fl4_abi.label.TCBWriteFPU, fl4_abi.label.TCBSetEPTRoot,
     fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetBreakpoint,
     fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint,
     ↓reduceIte, if_true, if_false]))

theorem tcbReadRegisters_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx =
      tcb.decode_read_registers st ar s a t ctx := by
  tcb_dispatch

theorem tcbWriteRegisters_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters t ctx =
      tcb.decode_write_registers st ar s a t ctx := by
  tcb_dispatch

theorem tcbCopyRegisters_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBCopyRegisters t ctx =
      tcb.decode_copy_registers st ar s a t ctx := by
  tcb_dispatch

theorem tcbConfigure_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBConfigure t ctx =
      tcb.decode_configure st ar s a t ctx := by
  tcb_dispatch

theorem tcbSetPriority_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPriority t ctx =
      tcb.decode_set_priority st ar s a t ctx true := by
  tcb_dispatch <;> rfl

theorem tcbSetMCPriority_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetMCPriority t ctx =
      tcb.decode_set_priority st ar s a t ctx false := by
  tcb_dispatch <;> rfl

theorem tcbSetSchedParams_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetSchedParams t ctx =
      tcb.decode_set_sched_params st ar s a t ctx := by
  tcb_dispatch

theorem tcbSetIPCBuffer_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetIPCBuffer t ctx =
      tcb.decode_set_ipc_buffer st ar s a t ctx := by
  tcb_dispatch

theorem tcbSetSpace_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetSpace t ctx =
      tcb.decode_set_space st ar s a t ctx := by
  tcb_dispatch

theorem tcbSetTimeoutEndpoint_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimeoutEndpoint t ctx =
      tcb.decode_set_timeout_endpoint st ar s a t ctx := by
  tcb_dispatch

theorem tcbSuspend_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSuspend t ctx = (do
      let s1 ← tcb.restart_caller st s
      let (s2, a2) ← sched.suspend st ar s1 a t
      ok (.Ok (), s2, a2)) := by
  tcb_dispatch

theorem tcbResume_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBResume t ctx = (do
      let s1 ← tcb.restart_caller st s
      let (s2, a2) ← sched.restart st ar s1 a t
      ok (.Ok (), s2, a2)) := by
  tcb_dispatch

theorem tcbBindNotification_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBBindNotification t ctx = (do
      let (r, s1) ← tcb.decode_bind_notification st s t ctx
      ok (r, s1, a)) := by
  tcb_dispatch

theorem tcbUnbindNotification_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBUnbindNotification t ctx = (do
      let n ← obj.Tcb.bound_ntfn st t s
      if n = 0#u64 then
        let r ← error.illegal Unit
        ok (r, s, a)
      else
        let s1 ← tcb.restart_caller st s
        let s2 ← notification.unbind_notification st s1 t
        ok (.Ok (), s2, a)) := by
  tcb_dispatch

theorem tcbSetTLSBase_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx = (do
      let (r, s1) ← tcb.decode_set_tls_base st s t ctx
      ok (r, s1, a)) := by
  tcb_dispatch

theorem tcbSetFlags_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetFlags t ctx =
      tcb.decode_set_flags st ar s a t ctx := by
  tcb_dispatch

theorem tcbReadFPU_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBReadFPU t ctx =
      tcb.fpu_transfer st ar s a t ctx true := by
  tcb_dispatch <;> rfl

theorem tcbWriteFPU_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBWriteFPU t ctx =
      tcb.fpu_transfer st ar s a t ctx false := by
  tcb_dispatch <;> rfl

theorem tcbSetPACKeys_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx =
      tcb.decode_arch st ar s a fl4_abi.label.TCBSetPACKeys t ctx := by
  tcb_dispatch

theorem tcbSetHighVSpace_programA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx =
      tcb.decode_arch st ar s a fl4_abi.label.TCBSetHighVSpace t ctx := by
  tcb_dispatch

end

end

end Fl4ProofsA64.P3
