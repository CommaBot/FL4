/-
# P2 (sync, Track D-b): **`BufSH` at the boot witnesses `w0` and `w1`**, and `BufWireRA`'s executions started there

`P2/BufWireRA.lean`'s `serializable_fl4_localVP_bufR` takes `BufSH st K0.toKLayout s0.mem` at the start. At A64-Boot's
witnesses it is proved (as `P2/MdbBootP.lean` does for `MdbSH`):

* **`lookup_buf_null`**: a thread whose buffer cap slot is `Null` has buffer `0`, so `BufOK U` for every `U`.
* **`lookup_buf_frame`**: a thread whose buffer cap slot is a small read-write frame cap `ptr` has buffer
  `ptr + (IPC_BUFFER word mod 4096)`.
* **`w0_bufSH`**: every thread of `w0` is idle with `Null` slots (`boot_null`, `boot_sbW`); `K.user = ∅`.
* **`w1_bufSH`**: the idle threads as at `w0` (`cap_idle`); the root thread's cap is the frame `IPb` and its
  `IPC_BUFFER` word `0x401000` (`cap_rt`, `w1_tR`), so its buffer is `IPb` and its 128 words lie in `w1Ub`
  (`K.user`), `w1_rootBuf`.
* **`w0_serial_buf`** / **`w1_serial_buf`**: `serializable_fl4_localVP_bufR` from `w0` / `w1` (epoch predicate by
  `boot_epochAP` / `w1_epochAP`): `BufSH` of the memory along every `ExecPAR` of `fl4LocPB` from a glue start
  with the witness's memory.

Hypothesis `hSerB` (serial entries keep `BufSH`), as in `BufWireRA`; otherwise no premise: no [J], [P] or [W]. New
module; no existing statement changes.
-/
import Fl4ProofsA64.P2.BufWireRA
import Fl4ProofsA64.P2.BootStartP
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BufBootRA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section gen
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem lookup_buf_null {s : S} {ct : U64} (h : capA st s (sbA ct) = .Null) {U : Set U64} :
    msg.lookup_ipc_buffer st s true ct ⦃ b => BufOK U b ⦄ := by
  unfold msg.lookup_ipc_buffer
  have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbA ct) := by simp [obj.Tcb.slot, lift, sbA]
  rw [ipc_buffer_ok, hs]
  simp only [bind_ok]
  rw [capA_eq, h]
  simp only [bind_ok]
  exact (WP.spec_ok _).2 fun h => absurd rfl h

theorem lookup_buf_frame {s : S} {ct ptr va : U64}
    (h : capA st s (sbA ct) = .Frame ptr .Small 3#u64 false false false 0#u64 va) :
    msg.lookup_ipc_buffer st s true ct ⦃ b => b = wa ptr (L.mem s (ibA ct) &&& 4095#u64) ⦄ := by
  unfold msg.lookup_ipc_buffer
  have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbA ct) := by simp [obj.Tcb.slot, lift, sbA]
  rw [ipc_buffer_ok, hs]
  simp only [bind_ok]
  rw [capA_eq, h]
  simp only [bind_ok]
  have hrw : capability.VM_READ_WRITE = 3#u64 := by unfold capability.VM_READ_WRITE; rfl
  simp only [hrw, Bool.false_eq_true, ↓reduceIte, capability.FrameSize.bits, bind_ok, lift]
  refine WP.spec_bind (shl1_val (x := 12#u64) (by decide)) fun size1 hs1 => ?_
  refine (WP.spec_ok _).2 ?_
  have e : size1 = 4096#u64 := UScalar.eq_of_val_eq (by rw [hs1]; simp)
  subst e
  first | rfl | simp [core.num.U64.wrapping_sub]

end gen

open Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP)
open Fl4ProofsA64.P2.E2EVA (BufSH)

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

/-- **`BufSH` at `w0`**: every thread is idle, its buffer slot is `Null`, so its buffer is `0`. -/
theorem w0_bufSH : BufSH bst (bootKP kb ib nc r now mt).toKLayout (bootS kb ib nc r now mt).m :=
  ⟨bootS kb ib nc r now mt, fun b _ => rfl, fun t ht => lookup_buf_null (boot_null P _ (boot_sbW t ht))⟩

end w0

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- The root thread's buffer lookup returns `IPb`. -/
theorem w1_rootBuf : msg.lookup_ipc_buffer bst (w1S kb ib nc r now mt sl uw) true (bwv RTb) ⦃ b => b = bwv IPb ⦄ := by
  have hc : capA bst (w1S kb ib nc r now mt sl uw) (sbA (bwv RTb)) =
      .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by
    rw [sbA_slotIdx, cap_rt P (by simp)]; simp
  have hw : bL.mem (w1S kb ib nc r now mt sl uw) (ibA (bwv RTb)) = bwv 4198400 :=
    (w1_tR P (K := 3512#u64) (by simp)).trans (by simp [rtW])
  refine WP.spec_mono (lookup_buf_frame hc) fun b hb => ?_
  rw [hb]
  show wa (bwv IPb) (bL.mem _ (ibA (bwv RTb)) &&& 4095#u64) = bwv IPb
  rw [hw]
  have h0 : (bwv 4198400 &&& 4095#u64) = 0#u64 := by unfold bwv; decide
  rw [h0]
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_add_val_eq, vIP, U64.size_def, U64.numBits]

/-- **`BufSH` at `w1`**: the idle threads' buffers are `0`; the root thread's is `IPb`, whose 128 words are in
`w1Ub`. -/
theorem w1_bufSH : BufSH bst (w1KP kb ib nc r now mt sl uw).toKLayout (w1S kb ib nc r now mt sl uw).m := by
  refine ⟨w1S kb ib nc r now mt sl uw, fun b _ => rfl, fun t ht => ?_⟩
  rcases w1T P ht with h | rfl
  · exact lookup_buf_null (cap_idle P (boot_sbW t h))
  · refine WP.spec_mono (w1_rootBuf P) fun b hb => ?_
    subst hb
    intro _ i hi
    have hi' : i.val < 128 := hi
    have hv : (wa (bwv IPb) (core.num.U64.wrapping_mul i 8#u64)).val = IPb + i.val * 8 := by
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, vIP, U64.size_def,
        U64.numBits]
      omega
    refine ⟨?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · show (wa (bwv IPb) (core.num.U64.wrapping_mul i 8#u64)).val % 8 = 0
      rw [hv]; omega
    · rw [hv]; omega
    · rw [hv]; omega

end w1

section serial
variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : Fl4ProofsA64.P2.E2E.MasksWr bst}

open Fl4ProofsA64.P2.E2EVA (EpochAP fl4LocPB serializable_fl4_localVP_bufR)
open Fl4ProofsA64.P2.E2EPA (MapsPA Fl4StepPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv)
open Fl4ProofsA64.P2.BootEpP (boot_epochAP w1_epochAP)

/-- **`BufSH` along an `ExecPAR` from `w0`** (module docstring). -/
theorem w0_serial_buf {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) {s0 s : Cfg U64 U64 U64 U64}
    {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0)
    (hmem : s0.mem = (bootS kb ib nc r now mt).m) (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      BufSH bst K.toKLayout s.mem → BufSH bst K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    BufSH bst K.toKLayout s.mem :=
  serializable_fl4_localVP_bufR bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    (by rw [hmem]; exact w0_bufSH P) hSerB h

/-- **`BufSH` along an `ExecPAR` from `w1`** (module docstring). -/
theorem w1_serial_buf {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0)
    (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m) (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      BufSH bst K.toKLayout s.mem → BufSH bst K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    BufSH bst K.toKLayout s.mem :=
  serializable_fl4_localVP_bufR bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    (by rw [hmem]; exact w1_bufSH P) hSerB h

end serial


end

end Fl4ProofsA64.P2.BufBootRA
