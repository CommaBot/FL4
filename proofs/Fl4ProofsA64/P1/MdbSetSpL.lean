/-
P1 (aarch64, gen 111): **TCB SetSpace on `SysL ∧ SymL`** (Architect ruling of 2026-11-29 09:26Z, item 1) and the
decode top `syscall.decode_invocation.armLD2` (`DecArmLD` ∨ SetSpace).

* **The new caps** (tcb.rs `decode_set_space`, `derive_roots`): the fault handler passes `valid_fault_handler`
  (`Null` or an `Endpoint`, **`vfh_tk`**); `derive_roots` returns a CNode (`is_cnode`, **`isCnode_tk`**) and a valid
  vtable root (`Pml4` / `Ept` level 0 mapped, **`vtroot_tk`**), both encodable (**`tcb.derive_with_data.wf`**: MdbCopy's
  `update_cap_data.wf` and `derive_cap.wf`); **`tcb.derive_roots.tk`**.
* **`tcb.decode_set_space.sysL`** (after the stall): the caller's restart (MdbDelIn's `tcb.restart_caller.delR`), then
  `thread_control_caps` with `UPDATE_FAULT ||| UPDATE_SPACE` — three chained installs into `SLOT_FAULT_HANDLER` (3),
  `SLOT_CTABLE` (0), `SLOT_VTABLE` (1), each by MdbInsJ's `tcb.install_tcb_cap.delR` (**`delR_bind`**); every other
  path an error at the stalled state (MdbLiveX's `SysL.df`). Tops **`tcb.decode.setSpaceL`**,
  **`syscall.decode_invocation.setSpace_sysL`**.
* **`DecArmLD2`** (`DecArmLD` ∨ SetSpace) and **`syscall.decode_invocation.armLD2`** (MdbTcbCapL's `armLD` on the
  `DecArmLD` arms). `DecArmLD` is not extended in place: its body is `rcases`-split by `armLD`'s proof, which a third
  disjunct breaks (ruling item 1).

Named premises: none. Case facts: MdbDelIn's `DelIn` (every field owed at the entry layer).
-/
import Fl4ProofsA64.P1.MdbInsJ
import Fl4ProofsA64.P1.MdbTcbCapL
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

/-! ## The new caps -/

theorem isCnode_tk {c : capability.Cap} (h : tcb.is_cnode c = ok true) : TcbK c := by
  cases c <;> simp [tcb.is_cnode, TcbK] at h ⊢

theorem vtroot_tk {c : capability.Cap} (h : vspace.is_valid_vtable_root c = ok true) : TcbK c := by
  cases c <;> simp only [vspace.is_valid_vtable_root] at h <;> (repeat' split at h) <;> simp_all [TcbK]

theorem vfh_tk {c : capability.Cap} (h : faults.valid_fault_handler c = ok true) : c ≠ .Null → TcbK c := by
  cases c <;> simp only [faults.valid_fault_handler] at h <;> (repeat' split at h) <;> simp_all [TcbK]

/-- **`derive_with_data` returns an encodable cap.** -/
theorem tcb.derive_with_data.wf (s : S) (slot data : U64) :
    tcb.derive_with_data st s slot data ⦃ r => ∀ c, r = .Ok c → CapRt.EncWf c ⦄ := by
  unfold tcb.derive_with_data
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (Pₘ := fun c1 => CapRt.EncWf c1) ?_ fun c1 h1 => objects.derive_cap.wf s slot c1 h1
  split
  · exact objects.update_cap_data.wf false data _ (CapRt.decodeF_encWf _ _)
  · exact (WP.spec_ok _).2 (CapRt.decodeF_encWf _ _)

set_option hygiene false in
/-- An error result of `derive_roots`. -/
local macro "rerr" : tactic => `(tactic| (
  simp only [error.illegal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
  exact (WP.spec_ok _).2 fun _ _ e => by cases e))

set_option maxHeartbeats 1000000 in
/-- **`derive_roots`' caps are `TcbK` and encodable** (module docstring). -/
theorem tcb.derive_roots.tk (s : S) (t cd vd cs vs : U64) :
    tcb.derive_roots st s t cd vd cs vs ⦃ r => ∀ cc vc, r = .Ok (cc, vc) →
      (TcbK cc ∧ CapRt.EncWf cc) ∧ (TcbK vc ∧ CapRt.EncWf vc) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.derive_roots
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (P0.cdt.slot_cap_long_running_delete.p0 st s _ hS) fun b _ => ?_
  split
  · rerr
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (P0.cdt.slot_cap_long_running_delete.p0 st s _ hS) fun b1 _ => ?_
  split
  · rerr
  refine WP.spec_bind (tcb.derive_with_data.wf s cs cd) fun r hr => ?_
  rcases r with val | e
  swap
  · rerr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.tcb.is_cnode.p0 val)) fun b2 hb2 => ?_
  split
  swap
  · rerr
  rename_i hb2t
  have k1 : TcbK val := isCnode_tk (hb2t ▸ hb2.1)
  refine WP.spec_bind (tcb.derive_with_data.wf s vs vd) fun r1 hr1 => ?_
  rcases r1 with val1 | e
  swap
  · rerr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.vspace.is_valid_vtable_root.p0 val1)) fun b3 hb3 => ?_
  split
  swap
  · rerr
  rename_i hb3t
  exact (WP.spec_ok _).2 fun cc vc e => by
    cases e
    exact ⟨⟨k1, hr val rfl⟩, vtroot_tk (hb3t ▸ hb3.1), hr1 val1 rfl⟩

/-! ## SetSpace -/

/-- The install step's continuation shape over `DelR`. -/
theorem delR_bind {s0 : S} {m : Result ((core.result.Result Unit error.Exc) × S × A)}
    {k : S → A → Result ((core.result.Result Unit error.Exc) × S × A)}
    (hm : m ⦃ r => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ⦄)
    (hk : ∀ s' a', DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s' → k s' a' ⦃ r => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ⦄) :
    (do
      let (r, s1, a1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => k s1 a1
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame error.Exc) residual
        ok (r1, s1, a1)) ⦃ r => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ⦄ := by
  refine WP.spec_bind hm ?_
  rintro ⟨r, s1, a1⟩ h1
  try simp only [uncurry_apply_pair]
  rcases r with _ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact hk s1 a1 h1
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 h1

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`). -/
local macro "eleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)))

set_option hygiene false in
/-- An extra-slot read with its error leaf. -/
local macro "xslotL" i:term "as" x:ident : tactic => `(tactic| (
  refine WP.spec_bind (tcb.extra_with_length.memi _ $i _ (by simp)) ?_
  rintro r hx
  rcases r with $x:ident | e
  swap
  · eleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]))

set_option maxHeartbeats 4000000 in
/-- **SetSpace after the stall keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.decode_set_space.sysL {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode_set_space
  xslotL 0#usize as x0
  obtain ⟨hxm0, hx00⟩ := hx x0 rfl
  have hO0 : x0 ∈ OS := P.ext x0 hxm0 hx00
  clear hx
  xslotL 1#usize as x1
  obtain ⟨hxm1, hx01⟩ := hx x1 rfl
  have hO1 : x1 ∈ OS := P.ext x1 hxm1 hx01
  clear hx
  xslotL 2#usize as x2
  obtain ⟨hxm2, hx02⟩ := hx x2 rfl
  have hO2 : x2 ∈ OS := P.ext x2 hxm2 hx02
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun vdata _ => ?_
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata x1 x2) fun r hr => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · eleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hcc, hvc⟩ := hr cc vc rfl
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x0))) fun b hb => ?_
  split
  swap
  · eleaf
  rename_i hbt
  have hfh : capA st s1 x0 ≠ .Null → TcbK (capA st s1 x0) ∧ CapRt.EncWf (capA st s1 x0) := fun hn =>
    ⟨vfh_tk (hbt ▸ hb.1) hn, CapRt.decodeF_encWf _ _⟩
  refine WP.spec_bind (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1) fun s2 ⟨_, R2⟩ => ?_
  refine WP.spec_mono (P₀ := fun r => DelR st H Cs OS Vc Ub Ac Ty ia ie s r.2.1) ?_ fun r hr => ⟨hr.sys, hr.sym⟩
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  refine delR_bind (tcb.install_tcb_cap.delR I R2 ht (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) P.src (fun _ => hO0) hfh (by simp [layout.tcb.SLOT_FAULT_HANDLER]))
    fun s3 a3 R3 => ?_
  refine delR_bind (tcb.install_tcb_cap.delR I R3 ht (by simp [layout.tcb.SLOT_CTABLE])
    (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hO1) (fun _ => hcc) (by simp [layout.tcb.SLOT_CTABLE]))
    fun s4 a4 R4 => ?_
  exact delR_bind (tcb.install_tcb_cap.delR I R4 ht (by simp [layout.tcb.SLOT_VTABLE])
    (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hO2) (fun _ => hvc) (by simp [layout.tcb.SLOT_VTABLE]))
    fun s5 a5 R5 => (WP.spec_ok _).2 R5

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB SetSpace keeps `SysL ∧ SymL`** (module docstring; `DelIn`). -/
theorem tcb.decode.setSpaceL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 13
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_space.sysL I D P B Y h1 d1 ds1 vk1

/-- **The Thread arm of `decode_invocation` at SetSpace keeps `SysL ∧ SymL`** (`DelIn`). -/
theorem syscall.decode_invocation.setSpace_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.setSpaceL hA I D P B Y hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD2`** (module docstring): `DecArmLD` and (gen 111) TCB SetSpace. -/
def DecArmLD2 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSpace

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD2` arm** (module docstring): MdbTcbCapL's `armLD` on
the `DecArmLD` arms, `setSpace_sysL` over the decode's deletion inputs `DelIn`. -/
theorem syscall.decode_invocation.armLD2 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD2 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armLD hA D P B Y hcap hfm hSA I a hc hrv hIB len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.setSpace_sysL hA I D P B Y a hl len blk call don fp buf)
      fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
