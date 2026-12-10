/-
P4 (DESIGN.md §9), x86_64 confidentiality **W22 S2 block A: the SC-cap `Call` looks up and decodes deterministically** (`ConfEntryScCapLookX`, over `ConfEntryRadix1LookX` and `ConfEntryRegWrWorldX`; prefix `scl_`).

**This is a lookup/decode module, not a closed non-interference theorem.** In both `cwr_s0 c m` and `cwr_sh c m` with the concrete `c = scl_c` (`2^63`: first bit set, the 63 others clear, so the root CNode slot `[true]`)
and `m = scl_m` (label `SchedContextConsumed`, length 0, no extra caps), the three steps of `handleInvocation` before the perform have exactly one outcome:
* `scl_look0` / `scl_lookH`: `capFaultOnFailure (lookupCapAndSlot rT (toBl scl_c))` returns `(schedContextCap rS 0, (rC, [true]))` (through `r1_lookupCapF`; `scl_look_gen` is it for any world with the same root TCB / slot facts);
* `scl_decode`: `fl4DecodeInvocation false label …` (the dispatcher `fl4HandleInvocationR` uses) at that cap returns `invokeSchedContext (invokeSchedContextConsumed rS)`, for any state and any arguments (the branch reads no state);
* `scl_info`: the message info read back from `scl_m` is label `SchedContextConsumed`, length 0, extra caps 0.
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryRadix1LookX
import Fl4Proofs.P4.ConfEntryRegWrWorldX
import Fl4Proofs.P3.FrontEndLabel

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif

noncomputable section

/-- The CPtr of the SC cap: bit 63 set, the others clear (slot `[true]` of the radix-1 root CNode). -/
def scl_c : Word := BitVec.ofNat 64 (2 ^ 63)

theorem scl_bl : toBl scl_c = true :: List.replicate 63 false := by decide

/-- The message info word: label `SchedContextConsumed`, length 0, no extra caps. -/
def scl_m : Word := 44#64 <<< 12

theorem scl_lab : fl4_abi.label.SchedContextConsumed.bv = 44#64 := by
  unfold fl4_abi.label.SchedContextConsumed; rfl

theorem scl_gen : genInvocationType (44#64) = .schedContextConsumed := by
  have lab : invocationType (44#64) = .genInvocationLabel .schedContextConsumed := by
    rw [← scl_lab, Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
      show fl4_abi.label.SchedContextConsumed.val = 44 by simp [fl4_abi.label.SchedContextConsumed]]
    first | rfl | decide
  unfold genInvocationType
  rw [lab]

/-- The label, length and extra caps read back from `scl_m`. -/
theorem scl_info : (dataToMessageInfo scl_m).miLabel = 44#64 ∧
    (dataToMessageInfo scl_m).miLength = 0 ∧ (dataToMessageInfo scl_m).miExtraCaps = 0 := by
  unfold scl_m
  refine ⟨?_, ?_, ?_⟩ <;> first | decide | rfl

theorem scl_label : genInvocationType (dataToMessageInfo scl_m).miLabel = .schedContextConsumed := by
  rw [scl_info.1]; exact scl_gen

/-! ## The lookup -/

theorem scl_ctable (c m : Word) : (cwr_xr c m).tcbCtable = rootCnCap := rfl

/-- **The lookup, for any state with the root TCB and the SC cap in slot `[true]`.** -/
theorem scl_look_gen {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) (hc : x.tcbCtable = rootCnCap)
    (hC : capOpt (σ.kheap rC.bv) [true] = some (.schedContextCap rS.bv 0)) :
    r1_D (capFaultOnFailure (Z := Unit) (ofBl (toBl scl_c)) false (lookupCapAndSlot rT.bv (toBl scl_c))) σ
      (.schedContextCap rS.bv 0, (rC.bv, [true])) := by
  rw [scl_bl]
  exact r1_lookupCapF _ _ hk hc (by simp) hC rfl

theorem scl_look0 (c m : Word) :
    r1_D (capFaultOnFailure (Z := Unit) (ofBl (toBl scl_c)) false (lookupCapAndSlot rT.bv (toBl scl_c))) (cwr_s0 c m)
      (.schedContextCap rS.bv 0, (rC.bv, [true])) :=
  scl_look_gen (cwr_hkr c m) (scl_ctable c m) (cwr_sc c m)

theorem scl_hkH (c m : Word) : (cwr_sh c m).kheap rT.bv = some (.tcb (cwr_xr c m)) := by
  rw [cwr_sh, rwSt_kheap, Function.update_of_ne (by decide)]
  exact cwr_hkr c m

theorem scl_scH (c m : Word) : capOpt ((cwr_sh c m).kheap rC.bv) [true] = some (.schedContextCap rS.bv 0) := by
  rw [cwr_sh, rwSt_capOpt (cwr_hki c m)]
  exact cwr_sc c m

theorem scl_lookH (c m : Word) :
    r1_D (capFaultOnFailure (Z := Unit) (ofBl (toBl scl_c)) false (lookupCapAndSlot rT.bv (toBl scl_c))) (cwr_sh c m)
      (.schedContextCap rS.bv 0, (rC.bv, [true])) :=
  scl_look_gen (scl_hkH c m) (scl_ctable c m) (scl_scH c m)

/-! ## The decode -/

/-- **`fl4DecodeInvocation` at the SC cap with label `SchedContextConsumed`** (not the first phase) returns the consumed-invocation, at any state. -/
theorem scl_decode {L : Data} (hL : genInvocationType L = .schedContextConsumed) (args : List Data) (cp : CapRef)
    (slot : CslotPtr) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) (σ : State Unit) :
    r1_D (fl4DecodeInvocation (Z := Unit) false L args cp slot (.schedContextCap rS.bv 0) ex buf) σ
      (Fl4Invocation.invokeSchedContext (.invokeSchedContextConsumed rS.bv)) := by
  unfold fl4DecodeInvocation
  rw [if_neg (by simp)]
  unfold NonDetE.liftME
  refine r1_D_bind (a := SchedContextInvocation.invokeSchedContextConsumed rS.bv) ?_ (fun _ => Iff.rfl)
  unfold decodeSchedContextInvocation
  simp only [hL]
  exact r1_D_pure _ _

theorem scl_decode_msg (args : List Data) (cp : CapRef) (slot : CslotPtr) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (σ : State Unit) :
    r1_D (fl4DecodeInvocation (Z := Unit) false (dataToMessageInfo scl_m).miLabel args cp slot (.schedContextCap rS.bv 0) ex buf) σ
      (Fl4Invocation.invokeSchedContext (.invokeSchedContextConsumed rS.bv)) :=
  scl_decode scl_label args cp slot ex buf σ

end

end Fl4Proofs.P4
