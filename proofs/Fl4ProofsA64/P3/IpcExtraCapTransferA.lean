/-
P3 (AArch64): the successful extra-cap transfer obligation.

[J] Stage 3 discharges the selected insert through S3's cap_insert_jA,
including CapWfA for the derived cap and the updated CDT and slot ghosts.
The ordinary zero-extra-cap IPC and fault payload proofs use their
existing leaves.
-/
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.EpXferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section

/-- The selected successful insert at a concrete transfer-loop iteration.
The source remains the slot in the extra-cap array, and the reached
destination is the sole receive slot. The spec reads the same source,
derives the same non-null cap, then continues with no receive slot.
The post keeps IPC, scheduler and object frames in the supplied joint
relation while replacing the actual CDT ghost. -/
def IpcExtraCapInsertA {S A : Type} (st : machine.Store S) [L : LawfulStore st]
    (AR : A → HwRootA → Prop) (Z : XSetsA) (m : McState)
    (a : A) (s : S) (σ : State Unit) (src dest : CslotPtr) (derived : capability.Cap)
    (Joint : MdbGhostA → S → State Unit → Prop) : Prop :=
  cdt.insert st s derived (cslotAddrA src) (cslotAddrA dest) ⦃ s' =>
    ∃ σ' G',
      ((), σ') ∈ (capInsert (Z := Unit) (absCapA derived) src dest σ).1 ∧
      JAtZAX (L := L) AR { Z with G := G' } s' a σ' m ∧ Joint G' s' σ' ⦄

/-- Lifting the checked loop, including its successful insertion and
remaining unwraps, must produce an outcome of the full abstract
transferCaps, with the related returned MessageInfo. -/
def IpcExtraCapTransferA {S A : Type} (st : machine.Store S) [L : LawfulStore st]
    (AR : A → HwRootA → Prop) (Z : XSetsA) (m : McState) (a : A)
    (s : S) (σ : State Unit) (info : msginfo.MessageInfo) (mi : MessageInfo)
    (extra : Array obj.Slot 3#usize) (caps : List (Cap × CslotPtr))
    (ep receiver recvBuf : U64) (ep' : Option ObjRef) (rb : ObjRef)
    (Joint : MdbGhostA → S → State Unit → Prop) : Prop :=
  ipc.transfer_caps st s info extra ep receiver recvBuf ⦃ r =>
    ∃ mi' σ' G',
      (mi', σ') ∈ (transferCaps (Z := Unit) mi caps ep' (specPtr receiver) (some rb) σ).1 ∧
      r.1.length.bv = mi'.miLength ∧ r.1.extra_caps.bv = mi'.miExtraCaps ∧
      r.1.caps_unwrapped.bv = mi'.miCapsUnwrapped ∧ r.1.label.bv = mi'.miLabel ∧
      JAtZAX (L := L) AR { Z with G := G' } r.2 a σ' m ∧ Joint G' r.2 σ' ⦄

end
end Fl4ProofsA64.P3.Endp
