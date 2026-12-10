/-
P4 (DESIGN.md §9), x86_64 confidentiality **W25 Slot 3 (1/4): the words, lookup and decode of `SysCall` with `TCBSuspend` on the root thread's own Thread cap** (`ConfEntrySuspLookX`; prefix `sus_`).
The `CAP` word is `sus_c = 0` (slot `[false]` of the radix-1 root CNode, `threadCap rT`), the `MSG_INFO` word `sus_m` is label `TCBSuspend`, length 0.
`sus_look_gen`: the lookup at any state with that root TCB; `sus_decode`: `fl4DecodeInvocation` returns `.invokeTCB (.suspend rT)`.
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapPinX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif

noncomputable section

/-- The CPtr of the root's Thread cap: all bits clear. -/
def sus_c : Word := 0#64

theorem sus_bl : toBl sus_c = false :: List.replicate 63 false := by decide

/-- The message info word: label `TCBSuspend`, length 0, no extra caps. -/
def sus_m : Word := 12#64 <<< 12

theorem sus_lab : fl4_abi.label.TCBSuspend.bv = 12#64 := by
  unfold fl4_abi.label.TCBSuspend; rfl

theorem sus_gen : genInvocationType (12#64) = .tcbSuspend := by
  have lab : invocationType (12#64) = .genInvocationLabel .tcbSuspend := by
    rw [← sus_lab, Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
      show fl4_abi.label.TCBSuspend.val = 12 by simp [fl4_abi.label.TCBSuspend]]
    first | rfl | decide
  unfold genInvocationType
  rw [lab]

theorem sus_info : (dataToMessageInfo sus_m).miLabel = 12#64 ∧
    (dataToMessageInfo sus_m).miLength = 0 ∧ (dataToMessageInfo sus_m).miExtraCaps = 0 := by
  unfold sus_m
  refine ⟨?_, ?_, ?_⟩ <;> first | decide | rfl

/-- **The lookup, for any state with the root TCB and its Thread cap in slot `[false]`.** -/
theorem sus_look_gen {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) (hc : x.tcbCtable = rootCnCap)
    (hC : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)) :
    r1_D (capFaultOnFailure (Z := Unit) (ofBl (toBl sus_c)) false (lookupCapAndSlot rT.bv (toBl sus_c))) σ
      (.threadCap rT.bv, (rC.bv, [false])) := by
  rw [sus_bl]
  exact r1_lookupCapF _ _ hk hc (by simp) hC rfl

/-- **`fl4DecodeInvocation` at a Thread cap with label `TCBSuspend`** (not the first phase). -/
theorem sus_decode (args : List Data) (cp : CapRef) (slot : CslotPtr) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (σ : State Unit) :
    r1_D (fl4DecodeInvocation (Z := Unit) false (dataToMessageInfo sus_m).miLabel args cp slot (.threadCap rT.bv) ex buf) σ
      (Fl4Invocation.invokeTCB (.suspend rT.bv)) := by
  rw [sus_info.1]
  unfold fl4DecodeInvocation
  simp only [Bool.false_eq_true, if_false]
  unfold fl4DecodeTcbInvocation
  rw [if_neg (by rw [sus_gen]; decide)]
  have hx : fl4TcbExtLabelOf (12#64) = none := by
    unfold fl4TcbExtLabelOf
    rw [if_neg (by rw [sus_gen]; decide)]
  rw [hx]
  unfold NonDetE.liftME
  refine r1_D_bind (a := TcbInvocation.suspend rT.bv) ?_ (fun _ => Iff.rfl)
  unfold decodeTcbInvocation
  simp only [sus_gen]
  exact r1_D_pure _ _

end

end Fl4Proofs.P4
