/-
P1 (aarch64, A64-P1 Wave-21 slot 3, part 4): **the `TCBSetTLSBase` witness for `SysSend` and `SysCall`** (prefix `tlsw_`).

`S1aEntryW21S3Top` instantiated `sendG2.entK` at `S2t = witSc WitMsg.tls …` for `NBSend`. This file adds the other two entries over the same arm:
* **`tcb.decode_set_tls_base.ok`**, **`tcb.decode.tlsOk`**, **`syscall.decode_invocation.tlsOk`**: with `length ≥ 1` the decode returns `Ok ()` (the strengthening of `tlsNP`; `SysCall` replies on `Err (Sys _)`);
* **`tls_snFlt`**: `SnFlt` at `S2t` (the `witS` lemmas `s2_rt_running` / `s2_canBlock` / `s2_snFlt` restated at `S2t`);
* **`tls_hIg`**: `handle_invocation` at `S2t` for any `call blk don` returns `Ok ()` with `SysPlace` and the `RUN_VCPU` words kept (`tls_hI`'s run, with the `reply_success_empty` of a `call` as in `s2_hPg`);
* **`tls_snRunB`** (`SnRun`, any `blk`), **`tls_caRun`** (`CaRun`);
* **`tls_send_entK_closed`** (`sendG2.entK`, `SysSend`, `blk = true`) and **`tls_call_entK_closed`** (`callG2.entK`, `SysCall`): premise `[P] Wit2.OpaqueWA` only.
No [J]/[S]/[W]; no `WitUw`. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S3Top
import Fl4ProofsA64.P1.S1aEntryW21S2Flt
import Fl4ProofsA64.P1.S1aReplyEmptyKeep
import Fl4ProofsA64.P1.S1aEntrySysCallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, core.num.U64.MAX, U64.rMax]))

/-- **`decode_set_tls_base` returns `Ok ()` when `length ≥ 1`.** -/
theorem tcb.decode_set_tls_base.ok (s : S) (t : obj.Tcb) (c : tcb.Ctx) (h : ¬ c.length < 1#u64) :
    tcb.decode_set_tls_base st s t c ⦃ r => r.1 = core.result.Result.Ok () ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_set_tls_base
  split
  · rename_i hc
    exact absurd hc h
  refine WP.spec_bind (P0.tcb.arg.p0 st s _ _ hS) fun base _ => ?_
  refine WP.spec_bind (P0.tcb.restart_caller.p0 st s hS) fun s1 _ => ?_
  refine WP.spec_bind (P0.regs.sanitise.p0 _ _) fun i _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.set_reg.p0 st _ _ _ _ hS) fun s2 _ => ?_
  refine WP.spec_bind (P0.sched.cur_thread.p0 st s2 hS) fun ct _ => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · refine WP.spec_bind (P0.sched.reschedule_required.p0 st s2 hS) fun s3 _ => ?_
    exact (WP.spec_ok _).2 rfl
  · exact (WP.spec_ok _).2 rfl

/-- **`tcb.decode` at `SetTLSBase` returns `Ok ()` when `length ≥ 1`.** -/
theorem tcb.decode.tlsOk (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl : U64} (t : obj.Tcb) (c : tcb.Ctx)
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) (h : ¬ c.length < 1#u64) :
    tcb.decode st ar s a lbl t c ⦃ r => r.1 = core.result.Result.Ok () ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode
  refine WP.spec_bind (P0.smp.remote_tcb_stall.p0 st ar s a t hS hA) ?_
  rintro ⟨s1, a1⟩ -
  try simp only [uncurry_apply_pair]
  iterate 21
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (tcb.decode_set_tls_base.ok (st := st) s1 t c h) fun r hr => ?_
  exact (WP.spec_ok _).2 hr

/-- **The `Thread` arm of `decode_invocation` at `SetTLSBase` returns `Ok ()` when `len ≥ 1`.** -/
theorem syscall.decode_invocation.tlsOk (hA : P0.ArchTotal ar) (s : S) (a : A) {lbl t len slot : U64}
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra ⦃ r _ _ =>
      r = core.result.Result.Ok () ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact WP.spec_mono (tcb.decode.tlsOk hA s a t _ hl hlen) fun r h => h

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2t" => witSc WitMsg.tls r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

/-- The root TCB's `STATE` word is `TS_RUNNING` at `S2t`. -/
theorem tls_rt_running : bL.mem S2t (stA (bwv RTb)) = sched.TS_RUNNING := by
  rw [stA2 w1_rtT, rt_stA1]
  unfold sched.TS_RUNNING
  rfl

/-- **`CanBlock` of the root TCB at `S2t`.** -/
theorem tls_canBlock : CanBlock bst (H1).tcbs (H1).scs S2t (bwv RTb) := by
  have hq : bL.mem S2t (inqA (bwv RTb)) = 0#u64 := by
    rw [inqA2 w1_rtT]
    exact m1_inq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 w1_rtT
  have hrt : (bwv RTb).val = RTb := bwv_val (by norm_num)
  refine
    { mem := w1_rtT
      nb := by rw [tls_rt_running]; exact not_blocked_running
      nrp := by rw [tls_rt_running]; exact running_ne.1
      nq := by rw [hq]; simp
      nr := by rw [hq]; simp
      na := fun e => by
        rw [actW2] at e
        have := congrArg UScalar.val e
        rw [hrt] at this
        simp at this
      ni := fun e => by
        rw [idleW2] at e
        have h := w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1
        have := congrArg UScalar.val e
        rw [h, hrt, ibv] at this
        omega
      ac := fun _ => by
        rw [scA2 w1_rtT, rt_scA1]
        exact w1_rsc }

/-- **`SnFlt` at `S2t`.** -/
theorem tls_snFlt : SnFlt bst (H1) (bootCs 1) (w1OS KB IB 1) (H1).scs S2t := by
  refine ⟨ipc.NO_EXTRA_CAPS, SL1, tls_sysPlace, ?_, ?_, ?_⟩
  · rw [curW2]; exact tls_canBlock
  · rw [curW2, tls_rt_running]
    unfold sched.TS_RUNNING sched.TS_INACTIVE
    decide
  · intro t ht h
    exact absurd (s2c_runVcpu_zero (c0 := WitMsg.tls) ht) h

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` at `S2t`, for any `call blk don`, returns `Ok ()`, posts `SysPlace` and keeps the `RUN_VCPU` words.** -/
theorem tls_hIg (a : WA) (call blk don : Bool) :
    syscall.handle_invocation bst AR1 S2t a call blk don false 1#u64 ⦃ r' s1 _ =>
      r' = core.result.Result.Ok () ∧
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 ipc.NO_EXTRA_CAPS SL1 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2t (runVcpuA t) ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.tls) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hl : (16#u64 : U64) = fl4_abi.label.TCBSetTLSBase := by simp [fl4_abi.label.TCBSetTLSBase]
  have dec := WP.spec_and
    (syscall.decode_invocation.tls_armN (ar := AR1) Wit2.ar1_total D.I tls_decPre tls_sysPlace s2_sys.1 s2_sys.2 a hl
      1#u64 blk call don false (bwv IPb))
    (syscall.decode_invocation.tlsOk (st := bst) (ar := AR1) Wit2.ar1_total S2t a (t := bwv RTb) (len := 1#u64)
      (slot := SL1) hl (by decide) (extra := ipc.NO_EXTRA_CAPS) blk call don (bwv IPb))
  have ct : sched.cur_thread bst S2t = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have c : obj.Slot.cap bst SL1 S2t = ok (.Thread (bwv RTb)) := by rw [capA_eq, tls_cap1]
  unfold syscall.handle_invocation
  rw [ct, bind_ok, tls_msgInfo, bind_ok, tls_slot1, bind_ok]
  try simp only
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, tls_extra, bind_ok]
  try simp only
  rw [n, if_neg (by first | decide | simp | scalar_tac), bind_ok]
  try simp only
  refine WP.spec_bind dec ?_
  rintro ⟨r3, s1, a1⟩ ⟨hAP, hok⟩
  subst hok
  have hsp : SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 ipc.NO_EXTRA_CAPS SL1 :=
    tls_sysPlace.keepO hAP.1.2.2.2 hAP.2.2.2.2.1.ksb
  have hrv := hAP.2.2.2.2.1.run
  have hbk := hAP.2.1
  try simp only
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hr : i = sched.TS_RESTART
  · rw [if_pos hr]
    have hsr : bL.mem s1 (stA RT) = sched.TS_RESTART := by rw [← ei]; exact hr
    have hmid : (if call = true then msg.reply_success_empty bst s1 RT else ok s1) ⦃ s2 =>
        BlkOK bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs s2 ∧
          SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s2 ipc.NO_EXTRA_CAPS SL1 ∧
          (∀ y ∈ (H1).tcbs, bL.mem s2 (runVcpuA y) = bL.mem s1 (runVcpuA y)) ∧ bL.mem s2 (stA RT) = bL.mem s1 (stA RT) ⦄ := by
      split
      · exact msg.reply_success_empty.sysPlace hbk hsp w1_rtT
      · exact (WP.spec_ok _).2 ⟨hbk, hsp, fun _ _ => rfl, rfl⟩
    refine WP.spec_bind hmid fun s2 ⟨hb2, hp2, hv2, he2⟩ => ?_
    refine WP.spec_bind (WP.spec_and
      (sched.set_thread_state.sysPlace hb2.1.choose_spec.choose_spec hp2 w1_rtT _)
      (sched.set_thread_state.running.rvKeep (Ac := (H1).scs) hb2 w1_rtT (he2.trans hsr))) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 ⟨rfl, h3.1, fun t ht => by rw [h3.2 t ht, hv2 t ht, hrv t ht]⟩
  · rw [if_neg hr]
    exact (WP.spec_ok _).2 ⟨rfl, hsp, hrv⟩

/-- **`SnRun` at `(S2t, a)` for any `blk`**, `cptr = 1`. -/
theorem tls_snRunB (a : WA) (blk : Bool) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 blk S2t a 1#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hok, hSP, hRv⟩ := spec_existsA (tls_hIg (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) a false blk false)
  subst hok
  unfold SnRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (by simp), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2c_runVcpu_zero (c0 := WitMsg.tls) ht]) hne

/-- **`CaRun` at `(S2t, a)`**, `cptr = 1`. -/
theorem tls_caRun (a : WA) :
    CaRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 S2t a 1#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hok, hSP, hRv⟩ := spec_existsA (tls_hIg (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) a true true true)
  subst hok
  unfold CaRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (by simp), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2c_runVcpu_zero (c0 := WitMsg.tls) ht]) hne

set_option maxHeartbeats 4000000 in
/-- **`sendG2.entK` at the `TCBSetTLSBase` state for `SysSend`** (`blk = true`). -/
theorem tls_send_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.tls wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.tls) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.tls) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine syscall.syscall.sendG2.entK Wit2.ar1_total a (Or.inl ⟨rfl, rfl⟩) D tls_sysPlace
    (hp (fun s a2 => SnQG bst AR1 (fun s c => SnDecG2 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1)
      (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 true s a2) ?_) tls_decPre.user
  intro cptr hc
  have h1 : cptr = 1#u64 := by
    rw [tcb_reg_eqA, curW2, tls_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h1
  exact ⟨tls_snDecG2, fun _ => tls_snFlt, tls_snRunB a1 true⟩

/-- **The closed `SysSend` witness**: only `[P] OpaqueWA`. -/
theorem tls_send_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysSend false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.tls wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, tls_send_entK O hsl hr a ha⟩

set_option maxHeartbeats 4000000 in
/-- **`callG2.entK` at the `TCBSetTLSBase` state for `SysCall`.** -/
theorem tls_call_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.tls wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.tls) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.tls) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine syscall.syscall.callG2.entK Wit2.ar1_total a D tls_sysPlace
    (hp (fun s a2 => CaQG bst AR1 (fun s c => SnDecG2 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1)
      (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 s a2) ?_) tls_decPre.user
  intro cptr hc
  have h1 : cptr = 1#u64 := by
    rw [tcb_reg_eqA, curW2, tls_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h1
  exact ⟨tls_snDecG2, tls_snFlt, tls_caRun a1⟩

/-- **The closed `SysCall` witness**: only `[P] OpaqueWA`. -/
theorem tls_call_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.tls wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, tls_call_entK O hsl hr a ha⟩

end

end Fl4ProofsA64.P3.Wit
