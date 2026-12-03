/-
P1 (aarch64, gen 146): **TCB SetTimeoutEndpoint to `ArmQI ∧ TabKeepOrZero`** (Architect ruling for gen 146, item 2:
a further deletion arm found by the call-graph check, MdbDelArmQ's module docstring).

crates/fl4-core/src/tcb.rs `decode_set_timeout_endpoint`: extra slot 0, its cap a valid fault handler (`Null` or a
send-and-grant endpoint), the caller's restart, then `thread_control_caps` with `UPDATE_TIMEOUT` only: one
`install_tcb_cap` into `SLOT_TIMEOUT_HANDLER` (index 4), which deletes the old slot content. The proof is
MdbTcbArmQ's SetSpace recipe with the one install (the fault-handler cap's `TcbK` by `vfh_tk`, as SetSpace's
fault handler): `tcb.restart_caller.delRP`, `tcb.install_tcb_cap.delRP`, `ArmQI.ofDelR`; error leaves by
`ArmQI.ofStall`.

Tops **`tcb.decode_set_timeout_endpoint.armQI`**, **`tcb.decode.setTmoQ`**,
**`syscall.decode_invocation.setTmo_armQI`**. There was no `SysL` top for this arm; `ArmQI` carries `SysL ∧ SymL`.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`tcb.decode_set_timeout_endpoint.armQIAt`**,
**`tcb.decode.setTmoQAt`**, **`syscall.decode_invocation.setTmo_armQIAt`** post MdbPoolA's `ArmQIAt` (the same facts
at the decode's own `(H, OS)`); each is the body of the name without `At`, moved, and that name is now its
`ArmQIAt.toQI` projection (statement unchanged).

Named premises: none. Case facts: MdbDelIn's `DelIn`; MdbPoolN's ruled `PoolIdx` at the decode's state (`hPI`); the
class fact `FinKZ` (`hKZ`, MdbPoolDelR) — as MdbTcbArmQ's SetSpace top.
-/
import Fl4ProofsA64.P1.MdbTcbArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`, `ArmQIAt.ofStall`; MdbTcbArmQ's `qleaf`). -/
local macro "qleafT" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))))

local macro "lbl_neT" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode_set_timeout_endpoint.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `tcb.decode_set_timeout_endpoint.armQI` its projection). -/
theorem tcb.decode_set_timeout_endpoint.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_set_timeout_endpoint
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x0 | e
  swap
  · qleafT
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm0, hx00⟩ := hx x0 rfl
  have hO0 : x0 ∈ OS := P.ext x0 hxm0 hx00
  clear hx
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x0))) fun b hb => ?_
  split
  swap
  · qleafT
  rename_i hbt
  have hfh : capA st s1 x0 ≠ .Null → TcbK (capA st s1 x0) ∧ CapRt.EncWf (capA st s1 x0) := fun hn =>
    ⟨vfh_tk (hbt ▸ hb.1) hn, CapRt.decodeF_encWf _ _⟩
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun s2 ⟨⟨_, R2⟩, Q2, Z2⟩ => ?_
  refine WP.spec_mono (P₀ := fun r => DelR st H Cs OS Vc Ub Ac Ty ia ie s r.2.1 ∧ PoolR st OS s r.2.1 ∧
      ArmVsZ st H OS Vc s r.2.1 ∧ FrC st OS s r.2.1) ?_
    fun r hr => ArmQIAt.ofDelR hr.1 hr.2.1 hr.2.2.1.toVs
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  exact qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R2 Q2 Z2 ht (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
    (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) P.src (fun _ => hO0) hfh
    (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]))
    (fun s3 a3 R3 => (WP.spec_ok _).2 R3) fun _ h => h

set_option maxHeartbeats 2000000 in
/-- **SetTimeoutEndpoint after the stall to `ArmQI ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode_set_timeout_endpoint.armQI {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode_set_timeout_endpoint.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.setTmoQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.setTmoQ` its projection). -/
theorem tcb.decode.setTmoQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 14
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neT
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_timeout_endpoint.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB SetTimeoutEndpoint to `ArmQI ∧ TabKeepOrZero`** (MdbTcbArmQ's `setSpaceQ` text, one label further). -/
theorem tcb.decode.setTmoQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.setTmoQAt hA I hKZ hPI D P B Y hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.setTmo_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.setTmo_armQI` its projection). -/
theorem syscall.decode_invocation.setTmo_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.setTmoQAt hA I hKZ hPI D P B Y (e.trans hl)

/-- **The Thread arm of `decode_invocation` at SetTimeoutEndpoint to `ArmQI ∧ TabKeepOrZero`.** -/
theorem syscall.decode_invocation.setTmo_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.setTmo_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
