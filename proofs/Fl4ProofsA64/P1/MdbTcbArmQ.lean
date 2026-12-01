/-
P1 (aarch64, gen 145): **the remaining TCB cap-slot tops to `ArmQI ∧ TabKeepOrZero`** (Architect 08:06Z, item 1;
the gen-144 recipe of MdbHiVsArm: `ArmQI.ofPR`, `ArmQI.ofStall`, `install_tcb_cap.delRP`, `restart_caller.delRP`).

* **SetSpace** (MdbSetSpL's `tcb.decode_set_space.sysL` text): the restart, three installs by
  `tcb.install_tcb_cap.delRP` (MdbIpcBuf's `qq_bind` at `DelR ∧ PoolR`), `ArmQI.ofDelR`. Tops
  **`tcb.decode_set_space.armQI`**, **`tcb.decode.setSpaceQ`**, **`syscall.decode_invocation.setSpace_armQI`**.
* **SetIPCBuffer / Configure** (MdbIpcBuf's texts): **`obj.Tcb.set_ipc_buffer.poolR`** (the `IPC_BUFFER` word is a TCB
  field: every `OS` word and every `VsR` word kept), **`DF.osTab`** (a `DF` step from a `BXI ∧ SysL` state keeps every
  `OS` word and the table: MdbArmDf's `ArmQI.ofDFK` argument at any state), **`tcb.install_buffer.armQI`** (the buffer
  slot's deletion by `cdt.delete.delRP`, the write, the frame insert by `cdt.insert_with_cap.poolR` beside MdbInsL's
  `sysLVB` (its `VcCap` kept) and MdbStepF's `lrF` (`BXI` by `Cur0R.capw7`), `reschedule_required` by `DF.osTab`).
  Tops **`tcb.decode_set_ipc_buffer.armQI`**, **`tcb.decode_configure.armQI`**, **`tcb.decode.setIpcBufQ`**,
  **`tcb.decode.configureQ`**, **`syscall.decode_invocation.setIpcBuf_armQI`**,
  **`syscall.decode_invocation.configure_armQI`** (over **`syscall.decode_invocation.tcbG`**: MdbIpcBuf's `tcbL`
  wrapper at any post kept by the unchanged exit).
* **SetEPTRoot** (MdbEptRL's `tcb.decode.setEptL` text): the restart by `restart_caller.delRP`, the slot-5 deletion by
  `cdt.delete.delRP` (with `nullR`, `capK`), the `Ept` insert by `cdt.insert_with_cap.poolR` beside `sysLVE` and
  `lrF`. Tops **`tcb.decode.setEptQ`**, **`syscall.decode_invocation.setEpt_armQI`** (the ruled `hXE`).
* **IrqClear / IrqSet**: the pool-carry step for deleting an IRQ-node slot, **`cdt.delete_one.irqP`** (MdbIrqC's
  `cdt.delete_one.irqLK` traversal over the field `LoopME.poolM` ∘ `LoopME.ciM` ∘ `DelS.fieldI`, as MdbPoolDelR's
  `cdt.delete.poolR`: a notification or `Null` cap, `finXQG` / `finL`, `empty_slot`). Tops
  **`interrupt.decode_irq_handler.clearQ`**, **`syscall.decode_invocation.irqClear_armQI`** (the restart, `irqLK` ∧
  `irqP`), **`interrupt.decode_irq_handler.setQ`**, **`syscall.decode_invocation.irqSet_armQI`** (MdbIrqH's `setL`
  text: then the notification insert by `sysLVN` beside `lrF` and `insert_with_cap.poolR`; the ruled `hSC`).

Every post is `ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s'` from the decode's state `s`.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`tcb.decode_set_space.armQIAt`**,
**`tcb.decode.setSpaceQAt`**, **`syscall.decode_invocation.setSpace_armQIAt`**, **`tcb.install_buffer.armQIAt`**,
**`tcb.decode_set_ipc_buffer.armQIAt`**, **`tcb.decode_configure.armQIAt`**, **`tcb.decode.setIpcBufQAt`**,
**`tcb.decode.configureQAt`**, **`syscall.decode_invocation.setIpcBuf_armQIAt`**,
**`syscall.decode_invocation.configure_armQIAt`**, **`tcb.decode.setEptQAt`**,
**`syscall.decode_invocation.setEpt_armQIAt`**, **`interrupt.decode_irq_handler.clearQAt`**,
**`syscall.decode_invocation.irqClear_armQIAt`**, **`interrupt.decode_irq_handler.setQAt`**,
**`syscall.decode_invocation.irqSet_armQIAt`** post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H,
OS)`); each is the body of the name without `At`, moved, and that name is now its `ArmQIAt.toQI` projection (statement
unchanged).

(A64-S1A gen 37) the three inserts' `hpc` (`insert_with_cap.poolR`) are the source slot's `CapSrc` carry (`CapSrc.al`
for the IPC buffer frame; the `Ept` / `Notification` caps are their sources').

Named premises: none. Case facts: MdbDelIn's `DelIn`; MdbPoolN's ruled `PoolIdx` at the decode's state (`hPI`); the
class fact `FinKZ` (`hKZ`, MdbPoolDelR, discharged for `S2Q` by `finKZ_s2`); `hXE` (SetEPTRoot) and `hSC`
(SetIRQHandler) as ruled for the `SysL` tops; the handler's IRQ below 5376 (`hi`, as `irqClear_sysL` / `irqSet_sysL`).
-/
import Fl4ProofsA64.P1.MdbHiVsArm
import Fl4ProofsA64.P1.MdbEptRL
import Fl4ProofsA64.P1.MdbIrqH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## Shared steps -/

/-- **The Thread arm of `decode_invocation` at a `tcb.decode` label, at any post `Φ` kept by the unchanged exit**
(MdbIpcBuf's `tcbL` text). -/
theorem syscall.decode_invocation.tcbG {Φ : S → Prop} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {t : U64} (h0 : Φ s) (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hd : ∀ (lbl' : U64) (call' : Bool), lbl' = lbl →
      tcb.decode st ar s a lbl' t { length := len, buf, call := call', slot, extra } ⦃ r => Φ r.2.1 ⦄) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ => Φ s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr h0
  · exact WP.spec_mono (hd _ _ rfl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-- **A `DF` step from a `BXI ∧ SysL` state keeps every `OS` word and the table** (MdbArmDf's `ArmQI.ofDFK`
argument, at any state). -/
theorem DF.osTab {Vc' Ub' Pt' : Set U64} {Ko : Set Nat} {c : U64} {s s' : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS)
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (h0 : 0#u64 ∈ Cs)
    (d : DF st H Cs c Ko s s') : OSKeep st OS s s' ∧ TabKeep st s s' := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hSg := hb.blk.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw h0
  have k : OSKeep st OS s s' := OSKeep.of_in hO d.w fun x hx b hb h1 h2 hF => by
    rcases hF with hk | ⟨o, -, hl, -, e⟩
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
  exact ⟨k, TabKeep.ofW hvr d.w fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd⟩

/-- **`PoolR` along a step keeping every `OS` word and the table.** -/
theorem PoolR.keepT {s0 s s' : S} (Q : PoolR st OS s0 s) (k : OSKeep st OS s s') (t : TabKeep st s s') :
    PoolR st OS s0 s' :=
  PoolR.keep Q k t.1 fun j => by have e := t.2 j; rwa [t.1] at e

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`, `ArmQIAt.ofStall`). -/
local macro "qleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))))

set_option hygiene false in
/-- An extra-slot read with its error leaf. -/
local macro "xslotQ" i:term "as" x:ident : tactic => `(tactic| (
  refine WP.spec_bind (tcb.extra_with_length.memi _ $i _ (by simp)) ?_
  rintro r hx
  rcases r with $x:ident | e
  swap
  · qleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]))

set_option hygiene false in
/-- An extra-slot read with its error leaf (its slot in `OS`). -/
local macro "xslotOQ" i:term "as" x:ident "," hO:ident : tactic => `(tactic| (
  refine WP.spec_bind (tcb.extra_with_length.memi _ $i _ (by simp)) ?_
  rintro r hx
  rcases r with $x:ident | e
  swap
  · qleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have $hO:ident : $x ∈ OS := P.ext $x (hx $x rfl).1 (hx $x rfl).2
  clear hx))

set_option hygiene false in
/-- `derive_for_buffer` with its error leaf. -/
local macro "dbufQ" s:term "," b:term "," x:term : tactic => `(tactic| (
  refine WP.spec_bind (tcb.derive_for_buffer.buf $s $b $x) fun r hr => ?_
  rcases r with ⟨bc, bs⟩ | e
  swap
  · qleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hba, hbs⟩ := hr bc bs rfl))

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

/-! ## SetSpace -/

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.decode_set_space.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved
here, `tcb.decode_set_space.armQI` its projection). -/
theorem tcb.decode_set_space.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_set_space
  xslotQ 0#usize as x0
  obtain ⟨hxm0, hx00⟩ := hx x0 rfl
  have hO0 : x0 ∈ OS := P.ext x0 hxm0 hx00
  clear hx
  xslotQ 1#usize as x1
  obtain ⟨hxm1, hx01⟩ := hx x1 rfl
  have hO1 : x1 ∈ OS := P.ext x1 hxm1 hx01
  clear hx
  xslotQ 2#usize as x2
  obtain ⟨hxm2, hx02⟩ := hx x2 rfl
  have hO2 : x2 ∈ OS := P.ext x2 hxm2 hx02
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun vdata _ => ?_
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata x1 x2) fun r hr => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · qleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hcc, hvc⟩ := hr cc vc rfl
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x0))) fun b hb => ?_
  split
  swap
  · qleaf
  rename_i hbt
  have hfh : capA st s1 x0 ≠ .Null → TcbK (capA st s1 x0) ∧ CapRt.EncWf (capA st s1 x0) := fun hn =>
    ⟨vfh_tk (hbt ▸ hb.1) hn, CapRt.decodeF_encWf _ _⟩
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun s2 ⟨⟨_, R2⟩, Q2, Z2⟩ => ?_
  refine WP.spec_mono (P₀ := fun r => DelR st H Cs OS Vc Ub Ac Ty ia ie s r.2.1 ∧ PoolR st OS s r.2.1 ∧
      ArmVsZ st H OS Vc s r.2.1 ∧ FrC st OS s r.2.1) ?_
    fun r hr => ArmQIAt.ofDelR hr.1 hr.2.1 hr.2.2.1.toVs
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R2 Q2 Z2 ht (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) P.src (fun _ => hO0) hfh (by simp [layout.tcb.SLOT_FAULT_HANDLER]))
    (fun s3 a3 R3 => ?_) fun _ h => h
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R3.1 R3.2.1 R3.2.2 ht (by simp [layout.tcb.SLOT_CTABLE])
    (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hO1) (fun _ => hcc) (by simp [layout.tcb.SLOT_CTABLE]))
    (fun s4 a4 R4 => ?_) fun _ h => h
  exact qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R4.1 R4.2.1 R4.2.2 ht (by simp [layout.tcb.SLOT_VTABLE])
    (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hO2) (fun _ => hvc) (by simp [layout.tcb.SLOT_VTABLE]))
    (fun s5 a5 R5 => (WP.spec_ok _).2 R5) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **SetSpace after the stall to `ArmQI ∧ TabKeepOrZero`** (MdbSetSpL's `tcb.decode_set_space.sysL` text). -/
theorem tcb.decode_set_space.armQI {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode_set_space.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.setSpaceQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.setSpaceQ` its projection). -/
theorem tcb.decode.setSpaceQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 13
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_space.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB SetSpace to `ArmQI ∧ TabKeepOrZero`** (MdbSetSpL's `tcb.decode.setSpaceL` text). -/
theorem tcb.decode.setSpaceQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.setSpaceQAt hA I hKZ hPI D P B Y hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.setSpace_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.setSpace_armQI` its projection). -/
theorem syscall.decode_invocation.setSpace_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.setSpaceQAt hA I hKZ hPI D P B Y (e.trans hl)

/-- **The Thread arm of `decode_invocation` at SetSpace to `ArmQI ∧ TabKeepOrZero`.** -/
theorem syscall.decode_invocation.setSpace_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.setSpace_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-! ## SetIPCBuffer / Configure -/

/-- **The `IPC_BUFFER` write keeps `PoolR`** (a TCB field: every `OS` word and every `VsR` word kept). -/
theorem obj.Tcb.set_ipc_buffer.poolR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {t v : U64} (ht : t ∈ H.tcbs)
    (hv : v.val % 1024 = 0) :
    obj.Tcb.set_ipc_buffer st t s v ⦃ s' => PoolR st OS s0 s' ∧ ArmVsZ st H OS Vc s0 s' ∧ FrC st OS s0 s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_ipc_buffer.delR I R ht hv) (obj.Tcb.set_ipc_buffer.wr s t v))
    fun s' ⟨⟨_, k⟩, e⟩ => ?_
  subst e
  obtain ⟨Ac1, hb1⟩ := R.jv.1.parts
  have q := hb1.1.choose_spec.choose_spec
  have hT1 := q.tcbs
  have ha : Aligned (wa t 3512#u64) := field_aligned (hT1 t ht) (by simp) (by simp)
  have w : WritesIn st s (L.wr s (wa t 3512#u64) v) (· = wa t 3512#u64) := writesIn_wr ha
  have vk : VsKeep st (L.ksb s0) Pt s (L.wr s (wa t 3512#u64) v) := VsKeep.of_w I.del.vr.al w fun b hb e =>
    out_ne_field (q.omega _ (I.del.vr.om b hb)) ht (hT1 t ht) (K := 3512#u64) (by simp) (by rw [e])
  have K : ArmVsK st H OS Vc s (L.wr s (wa t 3512#u64) v) := ArmVsK.ofW w fun _ _ hvr _ b hb hv =>
    out_ne_field (q.omega _ (hvr.om b hv)) ht (hT1 t ht) (K := 3512#u64) (by simp) (by rw [hb])
  exact ⟨PoolR.keep Q k (L.ksb_wr _ _ _) fun j => vk _ (Or.inr (by rw [← R.jv.ksb]; exact asW_at _ j)),
    ArmVsZ.thenK Z K k⟩

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.install_buffer.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved
here, `tcb.install_buffer.armQI` its projection). -/
theorem tcb.install_buffer.armQIAt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hba : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ ptr size rights x1 x2 x3 x4,
      buffer.1 = .Frame ptr size rights false x1 x2 x3 x4) ∧ CapRt.EncWf buffer.1) :
    tcb.install_buffer st ar s a target slot baddr buffer ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hx := R.slot I ht hi
  unfold tcb.install_buffer
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx)
    (cdt.delete.armVsZ I hKZ R Z.2 Z.1 hx)) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨R1, Q1⟩, Z1⟩, n1⟩
  try simp only [uncurry_apply_pair] at R1 Q1 Z1 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 (ArmQIAt.ofDelR R1 Q1 Z1.1.toVs)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target layout.tcb.SLOT_BUFFER) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_ipc_buffer.delR I R1 ht hba)
    (obj.Tcb.set_ipc_buffer.poolR I R1 Q1 Z1 ht hba)) ?_
  rintro s2 ⟨⟨R2, k2⟩, Q2, Z2⟩
  have hy2 : capA st s2 (slotIdx target layout.tcb.SLOT_BUFFER) = .Null := by rw [k2.capA hx.1]; exact hy0
  obtain ⟨c, src⟩ := buffer
  simp only at hbuf
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (tcb.still_valid.soa s2 target slot c src) fun b hb => ?_
  refine WP.spec_bind (Pₘ := fun s3 => (SysL st H Cs OS ia ie s3 ∧ SymL st H Cs s3) ∧
    (∃ Ac', BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3) ∧ VcCap st Vc OS s3 ∧
    PoolR st OS s0 s3 ∧ L.ksb s3 = L.ksb s0 ∧ ArmVsZ st H OS Vc s0 s3 ∧ FrC st OS s0 s3) ?_ fun s3 h3 => ?_
  · split
    swap
    · exact (WP.spec_ok _).2 ⟨⟨R2.sys, R2.sym⟩, R2.jv.1.parts, R2.vc, Q2, R2.jv.ksb, Z2⟩
    rename_i hbt
    obtain ⟨hs0, hso, hst⟩ := hb hbt
    obtain ⟨hsO, ⟨ptr, size, rights, x1, x2, x3, x4, rfl⟩, hw⟩ := hbuf hs0
    obtain ⟨r', m', e', a', v', hsc⟩ := soa_frame hso
    have C : InsC (.Frame ptr size rights false x1 x2 x3 x4) (capA st s2 src) := by rw [hsc]; exact InsC.frame
    have hxy : src ≠ slotIdx target layout.tcb.SLOT_BUFFER := fun e => C.nn (by rw [e]; exact hy2)
    obtain ⟨Ac2, hb2⟩ := R2.jv.1.parts
    have nn := (R2.sys.sys.stz.1.1.mdbS.lnk I.del.os hsO).2
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLVB I.del.heap I.del.os hb2
      R2.sys R2.sym
      R2.vc hsO hx.1 hxy (I.del.dcan _ hx) rfl hy2
      (Or.inr ⟨Or.inr ⟨ptr, size, rights, x1, x2, x3, x4, rfl⟩,
        ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩)
      ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw (fun h => by cases h) C
      (tcb_slot_notEptS I.del.heap ht hi (by simp [layout.tcb.SLOT_BUFFER])))
      (cdt.insert_with_cap.lrF I.del.os (LR.self s2) hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw nn))
      (cdt.insert_with_cap.poolR I.del.os I.del.vr R2.jv.ksb R2.sys.sys.stz.1.1.mdbS hsO hx.1 hxy
        (I.del.dcan _ hx) rfl C.nn hw (fun p b e => by rw [hsc] at e; cases e) (fun _ _ h => by cases h)
        (CapSrc.al (Or.inl C.al) C.fe (Q2.1 src hsO).2) hy2 Q2))
      (cdt.insert_with_cap.armVsZ I.del.os R2.sys.sys.stz.1.1.mdbS hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw (fun _ => FrUbP.fe C.fe)
        Z2))
      ?_
    rintro s3 ⟨⟨⟨⟨b3, y3, v3⟩, w3, -⟩, q3⟩, z3⟩
    exact ⟨⟨b3, y3⟩, (Cur0R.capw7 R2.jv.1.1 w3 fun _ h => h).bxi, v3, q3, w3.1.trans R2.jv.ksb, z3⟩
  obtain ⟨⟨B3, Y3⟩, ⟨Ac3, hb3⟩, V3, Q3, kb3, Z3⟩ := h3
  refine WP.spec_bind (sched.cur_thread.spec s3) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (sched.reschedule_required.dfK s3 hb3.blk) fun s4 ⟨bk4, f4, l4⟩ => ?_
    obtain ⟨Q4, Rq4, q4⟩ := hb3.blk.1
    have hSg := hb3.blk.2.2.2.2
    refine (WP.spec_ok _).2 ?_
    have hS4 := SysL.dfT (Ko := ∅) (Bw := fun _ => False) I.del.heap I.del.os hb3 (Or.inr l4)
      (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => h.elim) (fun _ _ _ _ _ h => h) B3 Y3
      (DFB.ofDF (DF.ofKL f4 l4 (LvF.none_le _)))
      (B3.ipc.keep (IbK.of_w q4.tcbs f4 fun y hy hk => ib_not_kw8 q4 (fun c hc => absurd hc (Set.notMem_empty c))
        hSg.sub (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)))
    have d4 := DF.ofKL (c := L.curW s3) (Ko := ∅) f4 l4 (LvF.none_le _)
    obtain ⟨k4, t4⟩ := DF.osTab I.del.heap I.del.os hb3 B3 (by rw [kb3]; exact I.del.vr) h0 d4
    exact ArmQIAt.ofPR hS4 ⟨Ac3, bk4⟩ (fun _ => V3.keepO k4) (Q3.keepT k4 t4)
      (ArmVsZ.thenK Z3 (DF.armVsK I.del.heap hb3 B3 (by rw [kb3]; exact I.del.vr) h0 d4) k4).1.toVs
  · exact (WP.spec_ok _).2 (ArmQIAt.ofPR ⟨B3, Y3⟩ ⟨Ac3, hb3.blk⟩ (fun _ => V3) Q3 Z3.1.toVs)

set_option maxHeartbeats 4000000 in
/-- **`install_buffer` from `DelR ∧ PoolR` to `ArmQI ∧ TabKeepOrZero`** (MdbIpcBuf's `tcb.install_buffer.sysL`
text). -/
theorem tcb.install_buffer.armQI {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hba : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ ptr size rights x1 x2 x3 x4,
      buffer.1 = .Frame ptr size rights false x1 x2 x3 x4) ∧ CapRt.EncWf buffer.1) :
    tcb.install_buffer st ar s a target slot baddr buffer ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.install_buffer.armQIAt I hKZ hPI h0 R Q Z ht hslot hba hbuf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.decode_set_ipc_buffer.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `tcb.decode_set_ipc_buffer.armQI` its projection). -/
theorem tcb.decode_set_ipc_buffer.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_set_ipc_buffer
  xslotOQ 0#usize as x0, hO0
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun baddr _ => ?_
  dbufQ s1, baddr, x0
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun s2 ⟨⟨_, R2⟩, Q2, Z2⟩ => ?_
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  exact qq_bind (Q1 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (Q2 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (tcb.install_buffer.armQIAt (buffer := (bc, bs)) I hKZ hPI P.core0 R2 Q2 Z2 ht P.src hba fun h => by
      obtain ⟨e, hf, hw⟩ := hbs h; exact ⟨e ▸ hO0, hf, hw⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **SetIPCBuffer after the stall to `ArmQI ∧ TabKeepOrZero`** (MdbIpcBuf's `tcb.decode_set_ipc_buffer.sysL`
text). -/
theorem tcb.decode_set_ipc_buffer.armQI {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode_set_ipc_buffer.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.decode_configure.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved
here, `tcb.decode_configure.armQI` its projection). -/
theorem tcb.decode_configure.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_configure
  xslotOQ 0#usize as x0, hO0
  xslotOQ 1#usize as x1, hO1
  xslotOQ 2#usize as x2, hO2
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun vdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun baddr _ => ?_
  dbufQ s1, baddr, x2
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata x0 x1) fun r hr => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · qleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hcc, hvc⟩ := hr cc vc rfl
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun s2 ⟨⟨_, R2⟩, Q2, Z2⟩ => ?_
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  have sl : ∀ s', DelR st H Cs OS Vc Ub Ac Ty ia ie s s' ∧ PoolR st OS s s' ∧ ArmVsZ st H OS Vc s s' ∧
      FrC st OS s s' → ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' :=
    fun _ R => ArmQIAt.ofDelR R.1 R.2.1 R.2.2.1.toVs
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R2 Q2 Z2 ht (by simp [layout.tcb.SLOT_CTABLE])
    (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hO0) (fun _ => hcc) (by simp [layout.tcb.SLOT_CTABLE]))
    (fun s3 a3 R3 => ?_) sl
  refine qq_bind (Q1 := fun x => DelR st H Cs OS Vc Ub Ac Ty ia ie s x ∧ PoolR st OS s x ∧ ArmVsZ st H OS Vc s x ∧ FrC st OS s x)
    (Q2 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (tcb.install_tcb_cap.delRP I hKZ hPI R3.1 R3.2.1 R3.2.2 ht (by simp [layout.tcb.SLOT_VTABLE])
    (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hO1) (fun _ => hvc) (by simp [layout.tcb.SLOT_VTABLE]))
    (fun s4 a4 R4 => ?_) sl
  exact qq_bind (Q1 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (Q2 := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (tcb.install_buffer.armQIAt (buffer := (bc, bs)) I hKZ hPI P.core0 R4.1 R4.2.1 R4.2.2 ht P.src hba fun h => by
      obtain ⟨e, hf, hw⟩ := hbs h; exact ⟨e ▸ hO2, hf, hw⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **Configure after the stall to `ArmQI ∧ TabKeepOrZero`** (MdbIpcBuf's `tcb.decode_configure.sysL` text). -/
theorem tcb.decode_configure.armQI {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode_configure.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.setIpcBufQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.setIpcBufQ` its projection). -/
theorem tcb.decode.setIpcBufQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 12
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_ipc_buffer.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB SetIPCBuffer to `ArmQI ∧ TabKeepOrZero`** (MdbIpcBuf's `tcb.decode.setIpcBufL` text). -/
theorem tcb.decode.setIpcBufQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.setIpcBufQAt hA I hKZ hPI D P B Y hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.configureQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.configureQ` its projection). -/
theorem tcb.decode.configureQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBConfigure) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 8
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_configure.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB Configure to `ArmQI ∧ TabKeepOrZero`** (MdbIpcBuf's `tcb.decode.configureL` text). -/
theorem tcb.decode.configureQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBConfigure) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.configureQAt hA I hKZ hPI D P B Y hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.setIpcBuf_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`;
the body moved here, `syscall.decode_invocation.setIpcBuf_armQI` its projection). -/
theorem syscall.decode_invocation.setIpcBuf_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.setIpcBufQAt hA I hKZ hPI D P B Y (e.trans hl)

/-- **The Thread arm of `decode_invocation` at SetIPCBuffer to `ArmQI ∧ TabKeepOrZero`.** -/
theorem syscall.decode_invocation.setIpcBuf_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.setIpcBuf_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.configure_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`;
the body moved here, `syscall.decode_invocation.configure_armQI` its projection). -/
theorem syscall.decode_invocation.configure_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.configureQAt hA I hKZ hPI D P B Y (e.trans hl)

/-- **The Thread arm of `decode_invocation` at Configure to `ArmQI ∧ TabKeepOrZero`.** -/
theorem syscall.decode_invocation.configure_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.configure_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-! ## SetEPTRoot -/

local macro "lbl_neE" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX,
    U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.setEptQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.setEptQ` its projection). -/
theorem tcb.decode.setEptQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (hl : lbl = fl4_abi.label.TCBSetEPTRoot) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hn1 : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetPACKeys := by lbl_neE
  have hn2 : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetHighVSpace := by lbl_neE
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hn1) fun _ => ?_
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hn2) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x hxs => ?_
  have hmem : x ∈ extra.val := hxs ▸ List.getElem_mem hl0
  simp only [obj.Slot.is_null, bind_ok]
  split
  · qleaf
  rename_i h0
  have hx0 : x ≠ 0#u64 := by simpa using h0
  have hxO : x ∈ OS := P.ext x hmem hx0
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s1 x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s1 x = cap at hwf
  cases cap <;> try qleaf
  rename_i p lv m asid va
  dsimp only
  split
  swap
  · qleaf
  split
  swap
  · qleaf
  rename_i hm
  subst hm
  have hd : ∀ l' : U64, objects.derive_cap st s1 x (.Ept p l' true asid va) = ok (.Ok (.Ept p l' true asid va)) :=
    fun _ => by simp [objects.derive_cap]
  rw [hd]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) fun s2 ⟨⟨⟨Rs, R2⟩, Q2, Z2⟩, w2⟩ => ?_
  have k2 : OSKeep st OS s1 s2 := stt_osk P.os q1 hct w2
  rw [tcb_slot_val, bind_ok]
  have hi : layout.tcb.SLOT_EPT.val < 7 := by simp [layout.tcb.SLOT_EPT]
  have hy := R2.slot I ht hi
  have hyE : slotIdx t layout.tcb.SLOT_EPT ∈ EptS H.tcbs := ⟨t, ht, by simp [layout.tcb.SLOT_EPT]⟩
  have hxy : x ≠ slotIdx t layout.tcb.SLOT_EPT := fun e => hXE x hmem hx0 (e ▸ hyE)
  have hsl : capA st s2 slot = .Thread t := okinj ((capA_eq s2 slot).symm.trans (Rs.cap.trans hcap))
  have hsy : slot ≠ slotIdx t layout.tcb.SLOT_EPT := fun e => by
    rcases R2.sys.ep _ hy.1 hyE with h | ⟨_, _, _, _, _, h⟩ <;> (rw [← e, hsl] at h; cases h)
  have hyc : capA st s2 (slotIdx t layout.tcb.SLOT_EPT) = .Null ∨ K (capA st s2 (slotIdx t layout.tcb.SLOT_EPT)) :=
    (R2.sys.ep _ hy.1 hyE).imp id fun ⟨p', l', m', a', v', e⟩ => e ▸ I.s2 _ (Or.inr (Or.inl ⟨p', l', m', a', v', rfl⟩))
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R2 Q2 hy)
    (cdt.delete.armVsZ I hKZ R2 Z2.2 Z2.1 hy)) (cdt.delete.nullR I R2 hy)) (cdt.delete.capK I R2 hy.1 hyc)) ?_
  rintro ⟨r, s5, a2⟩ ⟨⟨⟨⟨R5, Q5⟩, Z5⟩, n5⟩, k5⟩
  try simp only [uncurry_apply_pair] at R5 Q5 Z5 n5 k5 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 (ArmQIAt.ofDelR R5 Q5 Z5.1.toVs)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s5 (slotIdx t layout.tcb.SLOT_EPT) = .Null := okinj ((capA_eq s5 _).symm.trans (n5 v rfl))
  have hx5 : capA st s5 x = capA st s1 x := by rw [k5 x hxO hxy, k2.capA hxO]
  have hsl5 : capA st s5 slot = .Thread t := by rw [k5 slot P.src hsy, hsl]
  obtain ⟨Ac5, hb5⟩ := R5.jv.1.parts
  have C : InsC (capA st s1 x) (capA st s1 x) := by
    rw [hc]; exact insC_of rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ h => by cases h) (by simp [kindA])
  rw [hc] at C
  have nn := (R5.sys.sys.stz.1.1.mdbS.lnk I.del.os hxO).2
  unfold cdt.insert
  rw [capA_eq, bind_ok, hx5, hc]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLVE I.del.heap I.del.os hb5
    R5.sys R5.sym
    R5.vc hxO hy.1 hxy (I.del.dcan _ hy) (hx5.trans hc) hy0
    (Or.inl (tcb_slot_notBufS I.del.heap ht hi (by simp [layout.tcb.SLOT_EPT])))
    ⟨slot, P.src, by rw [hsl5]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hwf (fun h => by cases h) C
    (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩)))
    (cdt.insert_with_cap.lrF I.del.os (LR.self s5) hxO hy.1 hxy (I.del.dcan _ hy) (hx5.trans hc)
      (fun h => by cases h) hwf nn))
    (cdt.insert_with_cap.poolR I.del.os I.del.vr R5.jv.ksb R5.sys.sys.stz.1.1.mdbS hxO hy.1 hxy (I.del.dcan _ hy)
      (hx5.trans hc) (fun h => by cases h) hwf (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (by rw [← hx5.trans hc]; exact (Q5.1 x hxO).2) hy0 Q5))
    (cdt.insert_with_cap.armVsZ I.del.os R5.sys.sys.stz.1.1.mdbS hxO hy.1 hxy (I.del.dcan _ hy) (hx5.trans hc)
      (fun h => by cases h) hwf (fun _ => FrUbP.fe C.fe) Z5))
    fun s6 ⟨⟨⟨h6, w6, _⟩, q6⟩, z6⟩ => ?_
  exact (WP.spec_ok _).2 (ArmQIAt.ofPR ⟨h6.1, h6.2.1⟩
    ((Cur0R.capw7 R5.jv.1.1 w6 fun _ h => h).bxi.elim fun A' hb => ⟨A', hb.blk⟩)
    (fun _ => h6.2.2) q6 z6.1.toVs)

set_option maxHeartbeats 4000000 in
/-- **TCB SetEPTRoot to `ArmQI ∧ TabKeepOrZero`** (MdbEptRL's `tcb.decode.setEptL` text; the ruled `hXE`). -/
theorem tcb.decode.setEptQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (hl : lbl = fl4_abi.label.TCBSetEPTRoot) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.setEptQAt hA I hKZ hPI D P B Y hcap hXE hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.setEpt_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.setEpt_armQI` its projection). -/
theorem syscall.decode_invocation.setEpt_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetEPTRoot) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.setEptQAt hA I hKZ hPI D P B Y hcap hXE (e.trans hl)

/-- **The Thread arm of `decode_invocation` at SetEPTRoot to `ArmQI ∧ TabKeepOrZero`** (`hXE`). -/
theorem syscall.decode_invocation.setEpt_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetEPTRoot) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.setEpt_armQIAt hA I hKZ hPI D P B Y hcap hXE a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-! ## The IRQ-node slot's deletion with the pool carry -/

set_option maxHeartbeats 2000000 in
/-- (A64-S1A gen 31) **`delete_one` of an IRQ-node slot keeps any loop field** (the body of `irqP`, moved and
generalised over the field: `finXQG` / `finL` with the field's `fin` and `emp`). -/
theorem cdt.delete_one.irqM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A)
    {i : U64} (hi : i.val < 5376)
    (hM : LoopME st ar OS (OSN OS (L.ksb s0))
      (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc (OSN OS (L.ksb s0)) H.scs H.tcbs Ty (L.ksb s0)) Zr Em M) (m : M s) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => M r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E := I.del
  have h := R.jv
  have hx := E.irq.1 i hi
  unfold cdt.delete_one
  obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st (irqSlotA (L.ksb s0) i) s hS)
  rw [hc, bind_ok]
  have hnt : IrqNt c := R.irq i hi c hc
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 c)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 m
  have hnI : ∀ j, c ≠ .IrqHandler j := by
    rcases hnt with ⟨n, b0, b1, b2, rfl⟩ | rfl <;> intro j e <;> cases e
  refine WP.spec_bind (spec_eqv (P0.cdt.is_final_capability_with_cap.p0 st s _ c hS)) fun fin hfe => ?_
  rw [← fc_eq_fco ar s a fin hnI]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (finXQG E.arch E.os E.sca E.vc E.vr I.fin I.tyk h E.irq R.irq R.ty
    h.ksb hx hc (zq_irqNt hnt) a fin) (hM.fin s a _ c fin h m hx hc ⟨zq_irqNt hnt, R.ty, R.irq⟩ hfe.1))
    (finL E.arch E.os E.sca E.vc h hx hc (zl_irqNt hnt) a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨⟨-, h2, -⟩, m2, -, e2⟩, e0, -⟩
  simp only [Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  simp only at h2 m2 e2 ⊢
  exact hM.emp s2 a2 _ _ h2 m2 hx (Or.inl rfl) (e2 rfl)

set_option maxHeartbeats 2000000 in
/-- **`delete_one` of an IRQ-node slot keeps `PoolR`** (module docstring; MdbIrqC's `cdt.delete_one.irqLK`
traversal over the field `LoopME.poolM` ∘ `LoopME.ciM` ∘ `DelS.fieldI`; A64-S1A gen 31: by `irqM`). -/
theorem cdt.delete_one.irqP {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) (a : A) {i : U64} (hi : i.val < 5376) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => PoolR st OS s0 r.1 ⦄ := by
  have E := I.del
  have B := R.sys
  have h := R.jv
  have hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64 := by rw [← R.jv.ksb]; exact B.ly.ksw
  have hM := LoopME.poolM E I.fin I.tyk hKZ hkw hPI
    (LoopME.ciM (ApP.null s0) (ApP.zombie s0) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
      E.irqSt (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) I.fin I.tyk I.kl s
        (L.idleW s) (L.mem s (scA (L.idleW s)))) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS) fun _ m => m.2
  exact WP.spec_mono (cdt.delete_one.irqM I R a hi hM
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, Q.1⟩, Q.2⟩) fun _ m => ⟨m.1.2, m.2⟩

set_option maxHeartbeats 2000000 in
/-- (A64-S1A gen 31) **`delete_one` of an IRQ-node slot is a zero step at every placement, carrying `FrC`**
(`irqM` over MdbDelVsZ's field `LoopME.vzM` ∘ `LoopME.ciM` (`FrUbA`) ∘ `DelS.fieldI`, as `cdt.delete.armVsZG`). -/
theorem cdt.delete_one.irqZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64}
    (hi : i.val < 5376) (hF : FrC st OS s0 s) (hZ : ArmVsZ st H OS Vc s0 s) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => ArmVsZ st H OS Vc s0 r.1 ∧ FrC st OS s0 r.1 ⦄ := by
  have E := I.del
  have B := R.sys
  have h := R.jv
  have hM := LoopME.vzM E I.fin hKZ (fun _ h1 m1 => PlG.plW E h1 m1.1.1.1.1.1.1.1.1.1.1.1.1.2 m1.2)
    (LoopME.ciM (FrUbA.null _) (FrUbA.zombie _) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
      E.irqSt (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) I.fin I.tyk I.kl s
        (L.idleW s) (L.mem s (scA (L.idleW s)))) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS
  exact WP.spec_mono (WP.spec_and (cdt.delete_one.irqLK I R a hi) (cdt.delete_one.irqM I R a hi hM
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, hF.ci⟩, hZ.toG⟩))
    fun _ ⟨⟨_, j, _⟩, m⟩ => ⟨ArmVsZ.ofG j.ksb m.2, FrC.of_ci m.1.2⟩

/-! ## IRQ handler ClearIRQHandler / SetIRQHandler -/

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`interrupt.decode_irq_handler.clearQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `interrupt.decode_irq_handler.clearQ` its projection). -/
theorem interrupt.decode_irq_handler.clearQAt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler)
    (hi : irq.val < 5376) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok]
  subst hl
  rw [if_neg (by simp [fl4_abi.label.IRQAckIRQ, fl4_abi.label.IRQClearIRQHandler]),
    if_neg (by simp [fl4_abi.label.IRQSetIRQHandler, fl4_abi.label.IRQClearIRQHandler]), if_pos rfl, ← er]
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s))
    fun s1 ⟨⟨_, R1⟩, Q1, Z1⟩ => ?_
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun isl e => ?_
  rw [e, R1.jv.ksb]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete_one.irqLK I R1 a hi)
    (cdt.delete_one.irqP I hKZ hPI R1 Q1 a hi)) (cdt.delete_one.irqZ I hKZ R1 a hi Z1.2 Z1.1)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨B2, j2, v2, -⟩, Q2⟩, Z2⟩
  obtain ⟨Ac2, hb2⟩ := j2.1.parts
  exact (WP.spec_ok _).2 (ArmQIAt.ofPR B2 ⟨Ac2, hb2.blk⟩ (fun _ => v2) Q2 Z2.1.toVs)

set_option maxHeartbeats 2000000 in
/-- **IRQ handler `ClearIRQHandler` to `ArmQI ∧ TabKeepOrZero`** (MdbIrqC's `interrupt.decode_irq_handler.clearL`
text: the restart, `irqLK` ∧ `irqP`). -/
theorem interrupt.decode_irq_handler.clearQ {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler)
    (hi : irq.val < 5376) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (interrupt.decode_irq_handler.clearQAt I hKZ hPI D P B Y a hl hi) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.irqClear_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.irqClear_armQI` its projection). -/
theorem syscall.decode_invocation.irqClear_armQIAt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler) (hi : irq.val < 5376)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact WP.spec_mono (interrupt.decode_irq_handler.clearQAt I hKZ hPI D P B Y a hl hi) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-- **The IrqHandler arm of `decode_invocation` at ClearIRQHandler to `ArmQI ∧ TabKeepOrZero`** (`hi`). -/
theorem syscall.decode_invocation.irqClear_armQI {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler) (hi : irq.val < 5376)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.irqClear_armQIAt I hKZ hPI D P B Y a hl hi len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

set_option hygiene false in
/-- An error leaf at the decode's state. -/
local macro "sleafQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  | (simp only [error.invalid_cap, error.truncated, bind_ok]
     exact (WP.spec_ok _).2 (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))))

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`interrupt.decode_irq_handler.setQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `interrupt.decode_irq_handler.setQ` its projection). -/
theorem interrupt.decode_irq_handler.setQAt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok]
  subst hl
  rw [if_neg (by simp [fl4_abi.label.IRQAckIRQ, fl4_abi.label.IRQSetIRQHandler]), if_pos rfl]
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x hxs => ?_
  have hmem : x ∈ extra.val := hxs ▸ List.getElem_mem hl0
  simp only [obj.Slot.is_null, bind_ok]
  split
  · sleafQ
  rename_i h0
  have hx0 : x ≠ 0#u64 := by simpa using h0
  have hxO : x ∈ OS := P.ext x hmem hx0
  have hxI : ¬ IslN (L.ksb s) x := (SlotCov.offs P.heap B (hSC x hmem hx0)).1
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s x = cx at hwf
  cases cx <;> try sleafQ
  rename_i n b0 b1 b2
  dsimp only
  split
  swap
  · sleafQ
  rw [← er]
  have h1 := Stalled.refl0 D
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q1.curT
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) fun s1 ⟨⟨⟨_, R1⟩, Q1, Z1⟩, w1⟩ => ?_
  have k1 : OSKeep st OS s s1 := stt_osk P.os q1 hct w1
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun isl e => ?_
  rw [e, R1.jv.ksb]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete_one.irqLK I R1 a hi)
    (cdt.delete_one.irqP I hKZ hPI R1 Q1 a hi)) (cdt.delete_one.irqZ I hKZ R1 a hi Z1.2 Z1.1)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨⟨B2, Y2⟩, j2, v2, n2, k2⟩, Q2⟩, Z2⟩
  have hx2 : capA st s2 x = .Notification n b0 b1 b2 := by rw [k2 x hxO hxI, k1.capA hxO, hc]
  have hy : irqSlotA (L.ksb s) irq ∈ OS := I.del.irq.1 irq hi
  have hxy : x ≠ irqSlotA (L.ksb s) irq := fun e' => hxI ⟨irq, hi, e'⟩
  obtain ⟨Ac2, hb2⟩ := j2.1.parts
  have hBE := islN_offs P.heap D.bxi.blk.2.2.2.2 (by have := B.ly.ksw; omega) (y := irqSlotA (L.ksb s) irq)
    ⟨irq, hi, rfl⟩
  have C : InsC (.Notification n b0 b1 b2) (.Notification n b0 b1 b2) :=
    insC_of rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ h => by cases h) (by simp [kindA])
  have nn := (B2.sys.stz.1.1.mdbS.lnk I.del.os hxO).2
  unfold cdt.insert
  try dsimp only
  try simp only [uncurry_apply_pair]
  rw [capA_eq, bind_ok, hx2]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLVN I.del.heap I.del.os hb2 B2 Y2
    v2 hxO hy
    hxy (P.os.canon P.win hy) hx2 n2 (Or.inl hBE.1)
    (fun hI => by
      rw [j2.ksb] at hI
      exact absurd (show IslN (L.ksb s) (irqSlotA (L.ksb s) irq) from ⟨irq, hi, rfl⟩) hI) hwf
    (fun h => by cases h) C (Or.inl hBE.2))
    (cdt.insert_with_cap.lrF I.del.os (LR.self s2) hxO hy hxy (P.os.canon P.win hy) hx2 (fun h => by cases h) hwf nn))
    (cdt.insert_with_cap.poolR I.del.os I.del.vr j2.ksb B2.sys.stz.1.1.mdbS hxO hy hxy (P.os.canon P.win hy) hx2
      (fun h => by cases h) hwf (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (by rw [← hx2]; exact (Q2.1 x hxO).2) n2 Q2))
    (cdt.insert_with_cap.armVsZ I.del.os B2.sys.stz.1.1.mdbS hxO hy hxy (P.os.canon P.win hy) hx2
      (fun h => by cases h) hwf (fun _ => FrUbP.fe C.fe) Z2))
    fun s3 ⟨⟨⟨h3, w3, _⟩, q3⟩, z3⟩ => ?_
  exact (WP.spec_ok _).2 (ArmQIAt.ofPR ⟨h3.1, h3.2.1⟩
    ((Cur0R.capw7 j2.1.1 w3 fun _ h => h).bxi.elim fun A' hb => ⟨A', hb.blk⟩)
    (fun _ => h3.2.2) q3 z3.1.toVs)

set_option maxHeartbeats 4000000 in
/-- **IRQ handler `SetIRQHandler` to `ArmQI ∧ TabKeepOrZero`** (MdbIrqH's `interrupt.decode_irq_handler.setL` text;
`hi`, `hSC`). -/
theorem interrupt.decode_irq_handler.setQ {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (interrupt.decode_irq_handler.setQAt I hKZ hPI D P B Y a hl hi hSC) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.irqSet_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.irqSet_armQI` its projection). -/
theorem syscall.decode_invocation.irqSet_armQIAt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact WP.spec_mono (interrupt.decode_irq_handler.setQAt I hKZ hPI D P B Y a hl hi hSC) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-- **The IrqHandler arm of `decode_invocation` at SetIRQHandler to `ArmQI ∧ TabKeepOrZero`** (`hi`, `hSC`). -/
theorem syscall.decode_invocation.irqSet_armQI {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K)
    (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.irqSet_armQIAt I hKZ hPI D P B Y a hl hi hSC len blk call don fp buf) fun r h => by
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
