/-
P1 (aarch64, gen 149): **TCB SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (gen-149 ruling, item 1; the route of
handoff §152).

crates/fl4-core/src/tcb.rs `decode_set_sched_params`: extra slots 0 (the authority), 1 (the SC cap or `Null`), 2 (the
fault handler), `check_prio` for the MCP and the priority, `sched_params_sc`, the fault handler valid, the caller's
restart, then `thread_control_sched` with `SCHED_UPDATE_MCP | PRIO | FAULT` (and `SC` when the SC changes): the
fault-handler install into TCB slot 3 (a deletion of the old cap), `set_mcp`, `set_priority`, and `unbind_tcb` /
`bind_tcb`.

* **`tcb.sched_params_sc.capS`**: a nonzero result is the `SchedContext` cap of the SC slot.
* **`tcb.decode_set_sched_params.armQIAt`**: the stall's error leaves by MdbHiVsArm's `ArmQIAt.ofStall`; the restart by
  `tcb.restart_caller.delRP` (with QueueDecTcb's `Stalled.restart` and QueueInvoke's `restart_caller.blk` for the
  scheduling words); the install by MdbSspIns's `install_tcb_cap.delRC` (`hfh`: `ArmDecHyps.fh`), giving
  `ArmQIAt.ofDelR` at the post-install state; QueueCaiFr's `tcs_conds_of_caifr` carries the scheduler conditions
  across it; the tail by MdbSspTail's `tcs_tailQ` (`ArmQIAt.ofSspW`, `ArmQIAt.transZ`), its bind step by MdbSspBind's
  `bind_tcb.dmv` and `SysL.dfMDOV` (the target named by the invoked `Thread` slot, the SC by extra slot 1: both caps
  kept by the install, which changes only slot 3 and the source of the new cap).
* **`tcb.decode.sspQAt`** (label 12 of `tcb.decode`'s chain: `iterate 11`), **`syscall.decode_invocation.ssp_armQIAt`**.

Named premises: none. Case facts: MdbDelIn's `DelIn`, `FinKZ`, `PoolIdx` (as the deletion arms), `HeapKsOff`
(as the `DM` arms); MdbArmQH's **`ArmDecHyps`** (`mcp`, `cs`, `fh`: hypotheses discharged at the entry layer).
-/
import Fl4ProofsA64.P1.MdbSspBind
import Fl4ProofsA64.P1.S1aSeamDelEp
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {n : U64}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A nonzero `sched_params_sc` result is the SC slot's `SchedContext` cap** (module docstring). -/
theorem tcb.sched_params_sc.capS {s : S} (t sl : U64) :
    tcb.sched_params_sc st s t sl ⦃ r => ∀ v, r = .Ok v → v ≠ 0#u64 → ∃ b, capA st s sl = .SchedContext v b ⦄ := by
  unfold tcb.sched_params_sc
  rw [capA_eq, bind_ok]
  generalize capA st s sl = c
  cases c
  all_goals first | (simp [error.invalid_cap]; done) | skip
  · step with sched.cur_thread.spec as ⟨ct, ect⟩
    simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
    split
    · simp [error.illegal]
    · exact (WP.spec_ok _).2 fun v e h0 => by cases e; exact absurd rfl h0
  · rename_i ptr b
    dsimp only
    step with obj.Tcb.sc.spec as ⟨i, ei⟩
    split
    · split
      · simp [error.illegal]
      · step with obj.Sc.tcb.spec as ⟨j, ej⟩
        split
        · simp [error.illegal]
        · refine WP.spec_bind (sched.is_blocked.br s t) fun bb _ => ?_
          split
          · refine WP.spec_bind (sporadic.sc_released.act s ptr) fun b1 _ => ?_
            split
            · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
            · simp [error.illegal]
          · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
    · refine WP.spec_bind (sched.is_blocked.br s t) fun bb _ => ?_
      split
      · refine WP.spec_bind (sporadic.sc_released.act s ptr) fun b1 _ => ?_
        split
        · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩
        · simp [error.illegal]
      · exact (WP.spec_ok _).2 fun v e _ => by cases e; exact ⟨b, rfl⟩

theorem not_tk_thread {t : U64} : ¬ TcbK (.Thread t) := by
  rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem not_tk_sc {p b : U64} : ¬ TcbK (.SchedContext p b) := by
  rintro (⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h

theorem not_noe_thread {t : U64} : ¬ NullOrEp H (.Thread t) := by
  rintro (h | ⟨_, _, _, _, _, _, h, -⟩) <;> cases h

theorem not_noe_sc {p b : U64} : ¬ NullOrEp H (.SchedContext p b) := by
  rintro (h | ⟨_, _, _, _, _, _, h, -⟩) <;> cases h

local macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option hygiene false in
/-- An error leaf at the stalled state, with the predicate (MdbTmoArmQ's `qleafT`). -/
local macro "qleafP" : tactic => `(tactic| (
  have unchanged := ArmQIAt.ofStall I h1 d1 ds1 vk1
    (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
    (ArmVsK.ofDFI I D P B d1)
  have typing := I.tyk s s1 I.ty vk1
  have irq1 : IrqN st (L.ksb s1) s1 := by
    rw [d1.w.1]; exact IrqN.oka I.del.irq I.irq (OKA.of_osk ds1.1)
  first
  | exact (WP.spec_ok _).2 ⟨unchanged.1, unchanged.2, typing, p1, h1.bxi.blk, I.fu.keepO ds1.1, irq1, I.vty.keepZ ds1.2⟩
  | (simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 ⟨unchanged.1, unchanged.2, typing, p1, h1.bxi.blk, I.fu.keepO ds1.1, irq1, I.vty.keepZ ds1.2⟩)))

/-- A spec with a fact about every successful run of the program. -/
theorem spec_np {α : Type _} {m : Result α} {P Q : α → Prop} (h : m ⦃ r => P r ⦄) (q : ∀ r, m = ok r → Q r) :
    m ⦃ r => P r ∧ Q r ⦄ :=
  WP.spec_mono (spec_eqv h) fun r hr => ⟨hr.2, q r hr.1⟩

/-- A successful bind ran its first program successfully. -/
theorem ok_of_bind {α β : Type _} {m : Result α} {f : α → Result β} {r : β} (h : Std.bind m f = ok r) :
    ∃ v, m = ok v ∧ f v = ok r := by
  cases m <;> simp_all

/-- Close a leaf `ok x = ok r` of a program whose errors are never `Preempted`. -/
local macro "npLeaf" h:ident he:ident : tactic =>
  `(tactic| (have e1 := okinj $h:ident; subst e1; cases $he:ident <;> exact fun hp => by cases hp))

theorem tcb.extra_with_length.np (c : tcb.Ctx) (i : Std.Usize) (m : U64) (r : core.result.Result obj.Slot error.Exc)
    (h : tcb.extra_with_length c i m = ok r) : ∀ e, r = core.result.Result.Err e → e ≠ error.Exc.Preempted := by
  intro e he
  unfold tcb.extra_with_length at h
  obtain ⟨o, -, h⟩ := ok_of_bind h
  cases o <;> (try simp only [error.truncated] at h) <;> (repeat' split at h) <;> npLeaf h he

theorem tcb.thread_arg.np {S : Type _} {st : machine.Store S} (s : S) (slot pos : U64)
    (r : core.result.Result obj.Tcb error.Exc) (h : tcb.thread_arg st s slot pos = ok r) :
    ∀ e, r = core.result.Result.Err e → e ≠ error.Exc.Preempted := by
  intro e he
  unfold tcb.thread_arg at h
  obtain ⟨c, -, h⟩ := ok_of_bind h
  cases c <;> (try simp only [error.invalid_cap] at h) <;> npLeaf h he

theorem tcb.check_prio.np {S : Type _} {st : machine.Store S} (s : S) (prio auth : U64)
    (r : core.result.Result Unit error.Exc) (h : tcb.check_prio st s prio auth = ok r) :
    ∀ e, r = core.result.Result.Err e → e ≠ error.Exc.Preempted := by
  intro e he
  unfold tcb.check_prio at h
  obtain ⟨v, -, h⟩ := ok_of_bind h
  split at h <;> (try simp only [error.range] at h) <;> npLeaf h he

theorem tcb.sched_params_sc.np {S : Type _} {st : machine.Store S} (s : S) (t slot : U64)
    (r : core.result.Result obj.Sc error.Exc) (h : tcb.sched_params_sc st s t slot = ok r) :
    ∀ e, r = core.result.Result.Err e → e ≠ error.Exc.Preempted := by
  intro e he
  unfold tcb.sched_params_sc at h
  obtain ⟨c, -, h⟩ := ok_of_bind h
  cases c <;> (try (simp only [error.invalid_cap] at h; npLeaf h he))
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    obtain ⟨_, -, h⟩ := ok_of_bind h
    split at h
    · simp only [error.illegal] at h; npLeaf h he
    · npLeaf h he
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    split at h
    · split at h
      · simp only [error.illegal] at h; npLeaf h he
      · obtain ⟨_, -, h⟩ := ok_of_bind h
        split at h
        · simp only [error.illegal] at h; npLeaf h he
        · obtain ⟨_, -, h⟩ := ok_of_bind h
          split at h
          · obtain ⟨_, -, h⟩ := ok_of_bind h
            split at h
            · npLeaf h he
            · simp only [error.illegal] at h; npLeaf h he
          · npLeaf h he
    · obtain ⟨_, -, h⟩ := ok_of_bind h
      split at h
      · obtain ⟨_, -, h⟩ := ok_of_bind h
        split at h
        · npLeaf h he
        · simp only [error.illegal] at h; npLeaf h he
      · npLeaf h he

/-- **A TCB slot install over a `Null` / endpoint slot returns `Ok`**: its only error is the deletion's preemption. -/
theorem tcb.install_tcb_cap.okNullOrEp {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _}
    {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A) (target slot index : U64) (nc : capability.Cap)
    (src : U64) (H : Heap) (hold : NullOrEp H (capA st s (slotIdx target index)))
    (r : core.result.Result Unit error.Exc × S × A)
    (h : tcb.install_tcb_cap st ar s a target slot index nc src = ok r) : r.1 = core.result.Result.Ok () := by
  unfold tcb.install_tcb_cap at h
  rw [tcb_slot_val] at h
  simp only [bind_ok] at h
  obtain ⟨d, hd, h⟩ := ok_of_bind h
  have np := cdt.delete.noPreempt_nullOrEp (st := st) hA s a (slotIdx target index) H
    (by rw [capA_eq]; exact (WP.spec_ok _).2 hold)
  rw [hd, WP.spec_ok] at np
  obtain ⟨rd, s1, a1⟩ := d
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at np h
  subst np
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  split at h
  · have e1 := okinj h; subst e1; rfl
  obtain ⟨_, -, h⟩ := ok_of_bind h
  split at h
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    have e1 := okinj h; subst e1; rfl
  · have e1 := okinj h; subst e1; rfl

set_option hygiene false in
/-- `qleafP` with `RunVcpuInv` at the stalled state and the leaf's error not `Preempted`. -/
local macro "qleafG" : tactic => `(tactic| (
  have unchanged := ArmQIAt.ofStall I h1 d1 ds1 vk1
    (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
    (ArmVsK.ofDFI I D P B d1)
  have typing := I.tyk s s1 I.ty vk1
  have irq1 : IrqN st (L.ksb s1) s1 := by
    rw [d1.w.1]; exact IrqN.oka I.del.irq I.irq (OKA.of_osk ds1.1)
  (try simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok])
  refine (WP.spec_ok _).2 ⟨unchanged.1, unchanged.2, typing, p1, h1.bxi.blk, I.fu.keepO ds1.1, irq1, I.vty.keepZ ds1.2,
    rv1, fun e' h' => ?_, e1⟩
  cases h'
  first
  | exact hnp _ rfl
  | exact fun hp => by cases hp))

set_option maxHeartbeats 4000000 in
/-- (W23) The SetSchedParams walk of `armQIPAtX` with the end state's `VcTy` (the tail's `SspWO` footprint keeps the VCPU typing:
`VKeepO.ofSspWO`), [J] `RunVcpuInv` and the result never `Err Preempted` appended: the errors before the restart are the argument
checks', and the install over a `Null` / endpoint slot returns `Ok`. Also any state predicate `E` that holds at the stalled
state and is kept by each step after it: each hook (`erestart`, `einstall`, `emcp`, `eprio`, `eunb`, `ebind`) gets that step's
own run and what the walk knows there. (`armQIPAtV` is the projection without the last three.) -/
theorem tcb.decode_set_sched_params.armQIPAtG {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {K0 : capability.Cap → Prop} {Ty0 : S → Prop}
    (I0 : DelIn st ar H Cs OS Vc Ub Pt K0 Ty0 s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (core.num.U64.wrapping_add y 3440#u64)).val < 256)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q → DelR st H Cs OS Vc Ub Ac Ty0 ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄)
    {E : S → Prop} (e1 : E s1)
    (erestart : ∀ s2 : S, tcb.restart_caller st s1 = ok s2 → (∀ z ∈ H.tcbs, L.mem s2 (runVcpuA z) = L.mem s1 (runVcpuA z)) →
      E s1 → E s2)
    (einstall : ∀ (s2 s3 : S) (a a3 : A) (nc : capability.Cap) (src : U64) (r : core.result.Result Unit error.Exc), E s2 →
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s2 → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
      NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      tcb.install_tcb_cap st ar s2 a t slot layout.tcb.SLOT_FAULT_HANDLER nc src = ok (r, s3, a3) →
      DelR st H Cs OS Vc Ub Ac Ty ia ie s s3 → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 → CaiFr st H.tcbs H.scs 0#u64 s2 s3 →
      (L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64) → PoolR st OS s s2 →
      (ArmVsZ st H OS Vc s s2 ∧ FrC st OS s s2) → src ∈ OS → (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → E s3)
    (emcp : ∀ (x y : S) (m : U64), E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → obj.Tcb.set_mcp st t x m = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (eprio : ∀ (x y : S) (p : U64), E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → p.val < 256 →
      (t = L.curW x → (L.mem x (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA t) ≠ 0#u64 ∧ L.mem x (scA t) ∈ Ac) →
      (∀ z ∈ H.tcbs, L.actionW x ≠ z) → sched.set_priority st x t p = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (eunb : ∀ (x y : S) (c : U64), E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → c ∈ H.scs → c ≠ 0#u64 → L.mem x (scTcbA c) = t →
      (∀ z ∈ H.tcbs, L.actionW x ≠ z) → L.idleW x ≠ t → schedcontext.unbind_tcb st x c = ok y →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y)
    (ebind : ∀ (x y : S) (a a' : A) (c : U64), E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x →
      SymL st H Cs x → ValidReplies st H x → (L.mem x (runVcpuA t) ≠ 0#u64 → L.mem x (runVcpuA t) ∈ Vc) → c ∈ H.scs → c ≠ 0#u64 → L.mem x (scA t) = 0#u64 →
      L.mem x (scTcbA c) = 0#u64 → (BlockedR (L.mem x (stA t)) → c ∈ Ac) → (∀ z ∈ H.tcbs, L.actionW x ≠ z) →
      L.idleW x ≠ t → schedcontext.bind_tcb st ar x a c t = ok (y, a') →
      (∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) → E y) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.2.1 ∧ RunVcpuInv st H.tcbs r.2.1 ∧
      (∀ e, r.1 = core.result.Result.Err e → e ≠ error.Exc.Preempted) ∧ E r.2.1 ⦄ := by
  have rv1 : RunVcpuInv st H.tcbs s1 := D.rv.keep (fun y hy => by rw [stA_eq]; exact h1.fld y hy _ (by simp) (by simp))
    (fun y hy => h1.fld y hy 3672#u64 (by simp) (by simp))
  have p1 : Φ s1 := keepΦ s s1 hΦ rfl d1.w.1 vk1 ds1.1
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hb1 := h1.bxi.blk
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct1 : L.curW s1 ∈ H.tcbs := q1.curT
  have k1 : OSKeep st OS s s1 := ds1.1
  have hcs : capA st s slot = .Thread t := okinj ((capA_eq s slot).symm.trans hcap)
  have h0 : H 0#u64 = none := B.ly.h0
  have hi : layout.tcb.SLOT_FAULT_HANDLER.val < 7 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  unfold tcb.decode_set_sched_params
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 0#usize _ (by simp)) (tcb.extra_with_length.np _ _ _)) ?_
  rintro r ⟨hx, hnp⟩
  rcases r with x0 | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm0, hx00⟩ := hx x0 rfl
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 1#usize _ (by simp)) (tcb.extra_with_length.np _ _ _)) ?_
  rintro r ⟨hx, hnp⟩
  rcases r with x1 | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm1, hx01⟩ := hx x1 rfl
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 2#usize _ (by simp)) (tcb.extra_with_length.np _ _ _)) ?_
  rintro r ⟨hx, hnp⟩
  rcases r with x2 | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm2, hx02⟩ := hx x2 rfl
  have hO1 : x1 ∈ OS := P.ext x1 hxm1 hx01
  have hO2 : x2 ∈ OS := P.ext x2 hxm2 hx02
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun mcp _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun prio _ => ?_
  refine WP.spec_bind (spec_np (tcb.thread_arg.tcb (pos := 1#u64) D h1.node hxm0 hx00) (tcb.thread_arg.np _ _ _)) ?_
  rintro r ⟨⟨-, hT2⟩, hnp⟩
  rcases r with auth | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hauth := hT2 auth rfl
  refine WP.spec_bind (spec_np (tcb.check_prio.le s1 mcp auth) (tcb.check_prio.np _ _ _)) ?_
  rintro r ⟨⟨-, -⟩, hnp⟩
  rcases r with u | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_np (tcb.check_prio.le s1 prio auth) (tcb.check_prio.np _ _ _)) ?_
  rintro r ⟨⟨-, hle⟩, hnp⟩
  rcases r with u | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hv : prio.val < 256 := lt_of_le_of_lt (hle rfl)
    (by rw [h1.fld auth hauth 3440#u64 (by simp) (by simp)]; exact hmcp auth hauth)
  refine WP.spec_bind (spec_np (WP.spec_and (tcb.sched_params_sc.ok t x1 (D.extra s1 h1.node x1 hxm1 hx01) hb1.2.2.2.1)
    (tcb.sched_params_sc.capS t x1)) (tcb.sched_params_sc.np _ _ _)) ?_
  rintro r ⟨⟨hsp, hspc⟩, hnp⟩
  rcases r with v | e
  swap
  · qleafG
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hsp := hsp v rfl
  have hspc := hspc v rfl
  simp only [lift, bind_ok]
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) fun i1 ei1 => ?_
  have est : L.mem s1 (stA (L.curW s1)) = L.mem s (stA (L.curW s)) := by
    rw [h1.cur, stA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have hr := runnable_ok D.run
  -- the restart, the install and the tail, for the fault handler of slot `x2`
  have run : ∀ (flags : U64), (flags &&& tcb.SCHED_UPDATE_FAULT) ≠ 0#u64 →
      ((flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → L.mem s1 (scA t) ≠ v) →
      faults.valid_fault_handler (capA st s1 x2) = ok true →
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.thread_control_sched st ar s2 a1 t slot (capA st s1 x2, x2) mcp prio v flags) ⦃ r =>
          ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.2.1 ∧ RunVcpuInv st H.tcbs r.2.1 ∧
      (∀ e, r.1 = core.result.Result.Err e → e ≠ error.Exc.Preempted) ∧ E r.2.1 ⦄ := by
    intro flags hfl hfs hvf
    have hnc : capA st s1 x2 ≠ .Null → TcbK (capA st s1 x2) ∧ CapRt.EncWf (capA st s1 x2) := fun hn =>
      ⟨vfh_tk hvf hn, CapRt.decodeF_encWf _ _⟩
    refine WP.spec_bind (spec_eqv (WP.spec_and (WP.spec_and (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
      (h1.restart D)) (WP.spec_and (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct1))
        (tcb.restart_caller.blk (Es := EH H) s1 hb1 (est ▸ hr.1) (est ▸ hr.2))))
      (tcb.restart_caller.delRP I0 D P B Y h1 d1 ds1 vk1))) ?_
    rintro s2 ⟨hrun, ⟨⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, -, hna2, ec2, k⟩, w2, -, -, est2, -⟩, ⟨⟨-, R2I⟩, -, -, -⟩⟩
    have e2 : E s2 := erestart s2 hrun (fun z hz => w2.mem_eq (field_aligned (q1.tcbs z hz) (by simp) (by simp))
      fun h => h.elim
        (fun e => field_ne (K1 := 3672#u64) (K2 := 3328#u64) (q1.tcbs z hz) (q1.tcbs _ hct1) (by simp) (by simp)
          (fun _ => by simp) (e.trans (stA_eq _)))
        (fun e => node_ne_field (K := 3672#u64) (q1.nodes _ q1.cur) (by rw [act_val]; omega) hz (q1.tcbs z hz) (by simp)
          e.symm)) e1
    have k2 : OSKeep st OS s s2 := (ds1.trans (DS.sts I.del.os I.del.vc q1 hW hct1 w2)).1
    have hx3 := R2.slot I ht hi
    have hfh2 : NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
      rw [k2.capA hx3.1]; exact hfh
    have cs2 : capA st s2 slot = .Thread t := by rw [k2.capA P.src]; exact hcs
    have einq : L.mem s2 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
      rw [k.inqf hct, inqA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
    have esc : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
      rw [k.scf hct, scA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
    have hti2 : t ≠ L.idleW s2 := fun e => (R2.sys.ci slot P.src).1 (by rw [cs2, e])
    have hprio2 : (flags &&& tcb.SCHED_UPDATE_PRIO) ≠ 0#u64 → prio.val < 256 ∧ (t = L.curW s2 →
        (L.mem s2 (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s2 (scA t) ≠ 0#u64 ∧ L.mem s2 (scA t) ∈ Ac) :=
      fun _ => ⟨hv, fun e => by rw [e, ec2, einq, esc]; exact ⟨D.cb.nr, hcsc, D.cb.ac hcsc⟩⟩
    have hbind2 : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v ≠ 0#u64 → v ∈ H.scs ∧ L.mem s2 (scA t) = 0#u64 ∧
        L.mem s2 (scTcbA v) = 0#u64 ∧ (BlockedR (L.mem s2 (stA t)) → v ∈ Ac) := by
      intro hf hv0
      have hne := hfs hf
      rcases hsp with ⟨e0, -⟩ | ⟨hvS, -, hc⟩
      · exact absurd e0 hv0
      obtain ⟨z1, z2, z3⟩ := hc hne
      refine ⟨hvS, by rw [k.scf ht]; exact z1, by rw [(k.fix v hvS).1]; exact z2, fun hb => z3 ?_⟩
      by_cases e : t = L.curW s
      · rw [e, ← h1.cur, est2] at hb
        exact absurd hb nbr_restart
      · rwa [stA_eq, k.fld t ht _ (by simp) (by simp) (by simp) (by simp) (fun e' => absurd e' e), ← stA_eq] at hb
    have hunb2 : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v = 0#u64 → L.actionW s2 ≠ t ∧ L.idleW s2 ≠ t :=
      fun _ _ => ⟨hna2 t ht, fun e => hti2 e.symm⟩
    have p2 : Φ s2 := keepΦ s s2 hΦ rfl R2.jv.ksb (vk1.trans (vsk_sts I.del.vr q1 hct1 w2)) k2
    have hx2 : capA st s2 x2 = capA st s1 x2 := (k2.capA hO2).trans (k1.capA hO2).symm
    unfold tcb.thread_control_sched
    simp only [lift, Aeneas.Std.bind_ok]
    split
    · refine WP.spec_bind (spec_eqv (spec_np (WP.spec_and
        (tcb.install_tcb_cap.delRC I hKZ hPI R2 Q2 Z2 RS2.blk ht P.src (fun _ => hO2) hnc hfh2)
        (install s2 a1 _ x2 p2 R2 R2I Q2 Z2 RS2.blk hfh2 hnc hvf hO2 hx2))
        (tcb.install_tcb_cap.okNullOrEp I.del.arch s2 a1 t slot _ _ _ H hfh2))) ?_
      rintro ⟨r, s3, a3⟩ ⟨irun, ⟨⟨⟨R3, Q3, V3⟩, h3, F3, ha3, c3⟩, p3⟩, nok⟩
      try simp only [uncurry_apply_pair] at p3
      try simp only [uncurry_apply_pair] at R3 Q3 V3 h3 F3 ha3 c3 ⊢
      have Z3 := ArmQIAt.ofDelR R3 Q3 V3.1.toVs
      have e3 : E s3 := einstall s2 s3 a1 a3 _ _ r e2 R2 RS2.blk hfh2 irun R3 h3 F3 ha3 Q2 Z2 hO2 hnc
      cases r with
      | Err e => cases nok
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
        have hT3 := h3.1.choose_spec.choose_spec.tcbs
        obtain ⟨hp3, hb3, -⟩ := tcs_conds_of_caifr hT3 ht F3 ha3 hprio2 hbind2 hunb2
        -- the invoked slot keeps its `Thread t` cap
        have hsl3 : slot ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER := fun e => by
          have := hfh2; rw [← e, cs2] at this; exact not_noe_thread this
        have hsl2 : slot ≠ x2 := fun e => by
          have hcx : capA st s1 x2 = .Thread t := by rw [← e, k1.capA P.src]; exact hcs
          rw [hcx] at hvf
          exact not_tk_thread (vfh_tk hvf fun h => by cases h)
        have cs3 : capA st s3 slot = .Thread t := by rw [c3 slot P.src hsl3 hsl2]; exact cs2
        have hnt3 : ∀ k', H t = some k' → ∃ x ∈ OS, NamesA (capA st s3 x) t k' := fun k' hk => by
          have e : k' = .tcb := by rw [show H t = some .tcb from ht] at hk; exact (Option.some.inj hk).symm
          subst e
          exact ⟨slot, P.src, by rw [cs3]; exact names_thread⟩
        have hna3 : ∀ y ∈ H.tcbs, L.actionW s3 ≠ y := fun y hy => by
          rcases ha3 with e | e
          · rw [e]; exact hna2 y hy
          · rw [e]; exact fun e' => notT_small hT3 (by simp) (e' ▸ hy)
        have hti3 : t ≠ L.idleW s3 := fun e => (R3.sys.ci slot P.src).1 (by rw [cs3, e])
        have hq3 := h3.1.choose_spec.choose_spec
        have hbnd : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → v ≠ 0#u64 → ∀ s4 : S,
            BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s4 →
            DMD st H Cs t s3 s4 → PFr st H.tcbs H.frame s3 s4 → (∀ y ∈ H.tcbs, L.actionW s4 ≠ y) →
            schedcontext.bind_tcb st ar s4 a3 v t ⦃ r => SspTO st H Cs OS Vc ia ie Ac s3 r.1 ∧
              (RunVcpuInv st H.tcbs s4 ∧ E s4 → RunVcpuInv st H.tcbs r.1 ∧ E r.1) ⦄ := by
          -- the bind step
          intro hf hv0 s4 h4 d4 pf4 na4
          obtain ⟨hvS, ht0, hc0, hbA⟩ := hb3 hf hv0
          obtain ⟨b0, hcv⟩ := hspc hv0
          have hsc1 : x1 ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER := fun e => by
            have := hfh2; rw [← e, k2.capA hO1, ← k1.capA hO1, hcv] at this; exact not_noe_sc this
          have hsc2 : x1 ≠ x2 := fun e => by
            rw [← e, hcv] at hvf
            exact not_tk_sc (vfh_tk hvf fun h => by cases h)
          have cv3 : capA st s3 x1 = .SchedContext v b0 := by
            rw [c3 x1 hO1 hsc1 hsc2, k2.capA hO1, ← k1.capA hO1]; exact hcv
          have hnv3 : ∀ k', H v = some k' → ∃ x ∈ OS, NamesA (capA st s3 x) v k' := fun k' hk => by
            obtain ⟨z, hz⟩ := hvS
            rw [hz] at hk
            cases hk
            exact ⟨x1, hO1, by rw [cv3]; exact names_sc⟩
          have hrv4 : L.mem s4 (runVcpuA t) = L.mem s3 (runVcpuA t) :=
            d4.w.mem_eq (field_aligned (K := 3672#u64) (hT3 t ht) (by simp) (by simp)) fun hb =>
              hb.elim (lnk_not_kw8 hq3 h3.2.2.1.1 h3.2.2.2.2.sub (fun _ he => he) ht (Or.inr (by simp))).1
                (lnk_not_kw8 (Es := EH H) hq3 h3.2.2.1.1 h3.2.2.2.2.sub (fun _ he => he) ht (Or.inr (by simp))).2
          refine WP.spec_mono (spec_eqv (schedcontext.bind_tcb.dmvG (Vc := Vc) I.del.arch a3 v t h4 h0 d4.sym d4.vr ht hvS hv0
            (by rw [pf4.sc t ht]; exact ht0) (by rw [pf4.sig _ (h3.2.2.1.1.fixW v hvS).1]; exact hc0)
            (fun hb => hbA (by rw [← pf4.st t ht]; exact hb)) (by rw [d4.idle]; exact fun e => hti3 e.symm)
            (fun hnz => by
              rw [hrv4] at hnz ⊢
              exact (R3.jv.2.run t ht).resolve_left hnz) (fun w hw => (R3.jv.2.obj w hw).1))) fun r ⟨brun, hr⟩ => ?_
          have dd : DMV st H Cs Vc t v s3 r.1 := (DMD.toV (q := v) d4).trans hr.2.1
          exact ⟨⟨hr.1, SysL.dfMDOV I.del.heap I.del.os I.del.vc (fun b hb => (R3.jv.2.w hb).2.1) h3 I.del.sca hnt3 hnv3
            R3.sys dd, dd.wo⟩, fun e => ⟨e.1.rvSt hr.2.2, ebind s4 r.1 a3 r.2 v e.2 h4 d4.sym d4.vr
              (fun hnz => by rw [hrv4] at hnz ⊢; exact (R3.jv.2.run t ht).resolve_left hnz) hvS hv0
              (by rw [pf4.sc t ht]; exact ht0) (by rw [pf4.sig _ (h3.2.2.1.1.fixW v hvS).1]; exact hc0)
              (fun hb => hbA (by rw [← pf4.st t ht]; exact hb)) na4 (by rw [d4.idle]; exact fun e => hti3 e.symm) brun
              (fun z hz => (hr.2.2 z hz).2)⟩⟩
        have emcp' : ∀ x y : S, RunVcpuInv st H.tcbs x ∧ E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → obj.Tcb.set_mcp st t x mcp = ok y →
            RunVcpuInv st H.tcbs y ∧ E y := fun x y h bk run => by
          have w := obj.Tcb.set_mcp.wr (st := st) x t mcp
          rw [run, WP.spec_ok] at w
          have f : RvSt st H.tcbs x y := by
            rw [w]
            exact RvSt.wr_field bk.1.choose_spec.choose_spec.tcbs ht (by simp) (by simp) (by simp) (by simp)
          exact ⟨h.1.rvSt f, emcp x y mcp h.2 bk run fun z hz => (f z hz).2⟩
        have eprio' : ∀ x y : S, RunVcpuInv st H.tcbs x ∧ E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → prio.val < 256 →
            (t = L.curW x → (L.mem x (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA t) ≠ 0#u64 ∧
              L.mem x (scA t) ∈ Ac) → (∀ z ∈ H.tcbs, L.actionW x ≠ z) → sched.set_priority st x t prio = ok y →
            RunVcpuInv st H.tcbs y ∧ E y := fun x y h bk hv' hc' na run => by
          have f1 := sched.set_priority.blk x t prio bk ht hv' (fun e => (hc' e).1) (fun e => (hc' e).2.1)
            (fun e => (hc' e).2.2)
          rw [run, WP.spec_ok] at f1
          obtain ⟨Qx, Rx, qx⟩ := bk.1
          have f2 := sched.set_priority.rv x t prio Qx Rx qx ht hv' (fun e => (hc' e).1)
          rw [run, WP.spec_ok] at f2
          exact ⟨h.1.rvSt fun z hz => ⟨f1.2.2.st z hz, f2 z hz⟩, eprio x y prio h.2 bk hv' hc' na run f2⟩
        have eunb' : ∀ (x y : S) (c : U64), RunVcpuInv st H.tcbs x ∧ E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → c ∈ H.scs → c ≠ 0#u64 →
            L.mem x (scTcbA c) = t → (∀ z ∈ H.tcbs, L.actionW x ≠ z) → L.idleW x ≠ t →
            schedcontext.unbind_tcb st x c = ok y → RunVcpuInv st H.tcbs y ∧ E y := fun x y c h bk hc hc0' hit na hid run => by
          have f := schedcontext.unbind_tcb.rvst x c bk hc
          rw [run, WP.spec_ok] at f
          exact ⟨h.1.rvSt f, eunb x y c h.2 bk hc hc0' hit na hid run fun z hz => (f z hz).2⟩
        have TQ := tcs_tailQGR (fun x => RunVcpuInv st H.tcbs x ∧ E x) (SspWO st H Cs Vc)
          (fun _ _ f => SspWO.ofD f) a3 t mcp prio v flags I.del.heap I.del.os I.del.sca h3 R3.sys R3.sym ht
          hnt3 hna3 hti3 hp3 hbnd emcp' eprio' eunb'
        unfold tcsTailProg at TQ
        simp only [lift, Aeneas.Std.bind_ok] at TQ
        refine WP.spec_mono TQ fun r hT' => ?_
        have hr := hT'.1
        have end' := hT'.2.2 ⟨R3.jv.1.1.2, e3⟩
        have hw := hr.2.2.mono fun _ h => SspWO.toW h
        have keep := ArmVsK.ofSspW I R3 hks P.core0 h3 hw
        have out := ArmQIAt.transZ Z3 V3 (ArmQIAt.ofSspW I R3 hks P.core0 h3 hw hr.2.1 hr.1) keep
        have vk := keep.1.vsKeep (R3.jv.ksb.symm ▸ I.del.vr) R3.fu
        exact ⟨out.1, out.2, I.tyk s3 r.2.1 R3.ty (R3.jv.ksb ▸ vk),
          keepΦ s3 r.2.1 p3 R3.jv.ksb (hr.2.2.1.trans R3.jv.ksb) (R3.jv.ksb ▸ vk) keep.2, hr.1, R3.fu.keepO keep.2,
          by rw [hr.2.2.1.trans R3.jv.ksb]; exact IrqN.oka I.del.irq R3.irq (OKA.of_osk keep.2),
          R3.jv.2.keepO (VKeepO.ofSspWO h3 I.del.os I.del.vc I.del.sca R3.jv.2 hr.2.2), end'.1,
          fun _ h => absurd (hT'.2.1.symm.trans h) (fun h' => by cases h'), end'.2⟩
    · rename_i hn
      exfalso; simp at hn hfl; exact hfl hn
  split
  · rename_i hne
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x2))) fun b hb => ?_
    split
    swap
    · qleafG
    rename_i hbt
    exact WP.spec_mono (run _ ssp_flags.2.1 (fun _ e => by rw [ei1, e] at hne; simp at hne) (hbt ▸ hb.1))
      fun r hr => by obtain ⟨r1, r2, r3⟩ := r; exact hr
  · rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x2))) fun b hb => ?_
    split
    swap
    · qleafG
    rename_i hbt
    exact WP.spec_mono (run _ ssp_flags.1 (fun hf => absurd ssp_flags.2.2.1 hf) (hbt ▸ hb.1))
      fun r hr => by obtain ⟨r1, r2, r3⟩ := r; exact hr

set_option maxHeartbeats 4000000 in
/-- (W23) The SetSchedParams walk of `armQIPAtX` with the end state's `VcTy` appended (the tail's `SspWO` footprint keeps the VCPU typing:
`VKeepO.ofSspWO`; `armQIPAtX` is the projection without it). -/
theorem tcb.decode_set_sched_params.armQIPAtV {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {K0 : capability.Cap → Prop} {Ty0 : S → Prop}
    (I0 : DelIn st ar H Cs OS Vc Ub Pt K0 Ty0 s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (core.num.U64.wrapping_add y 3440#u64)).val < 256)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hfh : NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q → DelR st H Cs OS Vc Ub Ac Ty0 ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAtG I0 I hKZ hPI D P B Y hks hcap hmcp hcsc hfh h1 d1 ds1 vk1 hΦ keepΦ
    install (E := fun _ => True) True.intro (fun _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)) fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1, d.2.2.2.2.2.2.2.1⟩

/-- The SetSchedParams walk with any state predicate `Φ` kept by the slot-and-table-keeping steps (`keep`) and by
the fault-handler install (`install`), with the end state's `BlkOK Ac`, `FrUb` and `IrqN` appended (`armQIPAt` is the
projection without them). -/
theorem tcb.decode_set_sched_params.armQIPAtX {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧ FrUb st Ub OS r.2.1 ∧ IrqN st (L.ksb r.2.1) r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAtV I I hKZ hPI D P B Y hks hcap Hy.mcp Hy.cs (Hy.fh t rfl) h1 d1 ds1 vk1 hΦ keepΦ
    (fun q a nc src hq R _ => install q a nc src hq R))
    fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1⟩

/-- **The SetSchedParams walk with any state predicate `Φ`** (`armQIPAtX` without the end state's `BlkOK`, `FrUb`, `IrqN`). -/
theorem tcb.decode_set_sched_params.armQIPAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (install : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
      NullOrEp H (capA st q (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → faults.valid_fault_handler nc = ok true → src ∈ OS →
      capA st q src = nc →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r => Φ r.2.1 ⦄) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ∧ Φ r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAtX I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1 hΦ keepΦ install)
    fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- Shared SetSchedParams walk with its deletion typing retained for the S1A sibling post. -/
theorem tcb.decode_set_sched_params.armQITyAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQIPAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1 (Φ := fun _ => True)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    (fun q a nc src _ R Q Z blk hfh hnc _ hsrc _ => WP.spec_mono
      (tcb.install_tcb_cap.delRC I hKZ hPI R Q Z blk (D.cap.2.1 t rfl) P.src (fun _ => hsrc) hnc hfh)
      fun _ _ => trivial)) fun _ d => ⟨d.1, d.2.1, d.2.2.1⟩

/-- **SetSchedParams after the stall to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode_set_sched_params.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_sched_params st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_sched_params.armQITyAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1)
    fun _ d => ⟨d.1, d.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **TCB SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode.sspQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t)) (hl : lbl = fl4_abi.label.TCBSetSchedParams) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neS
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_sched_params.armQIAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1

/-- **The Thread arm of `decode_invocation` at SetSchedParams to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ssp_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (Hy : ArmDecHyps st H Pt n s (.Thread t)) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSchedParams)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.tcbG (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len blk call don fp buf
    fun _ _ e => tcb.decode.sspQAt hA I hKZ hPI D P B Y hks hcap Hy (e.trans hl)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
