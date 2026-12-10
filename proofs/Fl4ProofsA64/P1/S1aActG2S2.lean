import Fl4ProofsA64.P1.S1aActClose
import Fl4ProofsA64.P1.S1aActRecvS2W31
import Fl4ProofsA64.P1.S1aEntryW21S3Dec
import Fl4ProofsA64.P1.S1aEntryW21S3Top
import Fl4ProofsA64.P1.S1aActEntDFam

/-!
P1 (aarch64, Wave 32 slot 4): **the `TlsArm` and `FlagsArm` send / call entries are instantiated at the root-current states** (clears `[V?]` for `TlsArm`, `FlagsArm`).

* **`s2c_entryState`**: `S1aEntryState` at `witSc c0 …` for any message `c0` whose invoked cap and extra caps give `DecPre` and `SysPlace` (the body of `s2_entryState`, generic in `c0`).
* **`s2c_g2_closed`**: for such a `c0` whose invocation is a `G2Arm` at `cptr = c0.x0`, the `NBSend`, `Send` and `Call` syscalls from `witSc c0 …` end in `S1aExitState`
  (`S1aEntryOK.sendG2` / `callG2` with `S1aEntryState.entry`; the per-run premise is `s2_prefix` and the `CAP` register).
* **`tls_closed`**: `c0 = WitMsg.tls` (W21's `TCBSetTLSBase` message, `TlsArm`).
* **`WitMsg.flags`**: the `TCBSetFlags` message (`x0 = 1`, label 17, no extra cap, length 1) on root slot 1, the root TCB's own `Thread` cap; **`flags_closed`**: the same for `FlagsArm`.
  Its length-1 message is too short for `TCBSetFlags`: this is the **`TruncatedMessage` error return** (`flags_trunc_closed`, `S1aActErrS2`).

Premises: [P] `Wit2.OpaqueWA`. **`WitMsg.domain`**, **`domain_closed`**: `DomainArm` (root slot 11 holds the `Domain` cap, `BootW1.fixC 11`);
without a thread extra cap this is the **`TruncatedMessage` error return** (`domain_trunc_closed`, `S1aActErrS2`). Not witnessed: the `NtfnArm` disjunct. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

/-- **`S1aEntryState` at `witSc c0 …`** (module docstring). -/
theorem s2c_entryState {c0 : WitMsg} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (dp : DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
      (H1).scBits w1U (H1).scs (witSc c0 r wNow mt sl uw) cap extra)
    (Pz : SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) (witSc c0 r wNow mt sl uw) extra slot)
    (Re bits KLv : U64 → Nat) (n : U64) :
    S1aEntryState bst AR1 (H1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt sl uw Re bits) extra slot (witSc c0 r wNow mt sl uw) := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) Re bits KLv n
  refine ⟨⟨(H1).scs, Ub', D⟩, Pz, dp.user, ?_, dp.cb.ni, ?_⟩
  · exact fun _ => ⟨dp.act, dp.run, dp.cb.nb, dp.cb.nrp, dp.cb.nq, dp.cb.nr, dp.hcsc⟩
  · exact fun t ht h => absurd (s2c_runVcpu_zero (c0 := c0) ht) h

set_option maxHeartbeats 16000000 in
/-- **A `G2Arm` invocation from `witSc c0 …` ends in an exit state under `NBSend`, `Send` and `Call`** (module docstring). -/
theorem s2c_g2_closed (O : Wit2.OpaqueWA) (c0 : WitMsg) {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (dp : ∀ (r mt sl : U64) (uw : U64 → U64), DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies
      (H1).scs (H1).ntfns (H1).scBits w1U (H1).scs (witSc c0 r wNow mt sl uw) cap extra)
    (Pz : ∀ (r mt sl : U64) (uw : U64 → U64),
      SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) (witSc c0 r wNow mt sl uw) extra slot)
    (hArm : ∀ (r mt sl : U64) (uw : U64 → U64), G2Arm bst (witSc c0 r wNow mt sl uw) c0.x0) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) extra slot (witSc c0 r wNow mt sl uw) ∧
      (∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨
          number = fl4_abi.syscall.SysCall) →
        syscall.syscall bst AR1 (witSc c0 r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc c0 wNow 0#u64 sl uw).machineState
  have E := s2c_entryState (c0 := c0) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (dp r 0#u64 sl uw) (Pz r 0#u64 sl uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, ?_⟩
  have nvm : bL.mem (witSc c0 r wNow 0#u64 sl uw) (stA (bL.curW (witSc c0 r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [(s2_root_current (c0 := c0) (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw)).1, s2c_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 (witSc c0 r wNow 0#u64 sl uw) a
      (S1aCapArm bst fun s c => NtfnArm bst s c ∨ G2Arm bst s c) := by
    obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := c0) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
    refine hp (fun s2 a2 => S1aCapArm bst (fun s c => NtfnArm bst s c ∨ G2Arm bst s c) s2 a2) ?_
    intro cptr h
    rw [s2_cap_reg (c0 := c0) (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw)] at h
    have e := ok_inj_ff h
    subst e
    exact Or.inr (hArm r 0#u64 sl uw)
  intro number hn
  rcases hn with rfl | rfl | rfl
  · exact S1aEntryState.entry Wit2.ar1_total E
      (S1aEntryOK.sendG2 (blk := false) (Or.inr ⟨rfl, rfl⟩) nvm hpre)
  · exact S1aEntryState.entry Wit2.ar1_total E
      (S1aEntryOK.sendG2 (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre)
  · exact S1aEntryState.entry Wit2.ar1_total E (S1aEntryOK.callG2 nvm hpre)

/-! ## `TlsArm` -/

/-- **`TlsArm` at the `TCBSetTLSBase` state** (cptr 1, W21's lookups). -/
theorem tls_tlsArm : TlsArm bst (witSc WitMsg.tls r wNow mt sl uw) 1#u64 := by
  refine ⟨{ slot := SL1, bits_left := 0#u64 }, bwv RTb, bwv IPb,
    { label := 16#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 }, ipc.NO_EXTRA_CAPS,
    ?_, ?_, ?_, ?_, ?_, by simp [fl4_abi.label.TCBSetTLSBase]⟩
  · rw [curW2]; exact tls_slot1
  · change obj.Slot.cap bst SL1 _ = _
    rw [capA_eq, tls_cap1]
  · rw [curW2]; exact tls_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact tls_extra

/-- **`NBSend`, `Send` and `Call` of `TCBSetTLSBase` end in an exit state** (module docstring). -/
theorem tls_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL1 (witSc WitMsg.tls r wNow mt sl uw) ∧
      (∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨
          number = fl4_abi.syscall.SysCall) →
        syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) :=
  s2c_g2_closed O WitMsg.tls (fun _ _ _ _ => tls_decPre) (fun _ _ _ _ => tls_sysPlace)
    (fun _ _ _ _ => Or.inl tls_tlsArm)

/-! ## `FlagsArm` -/

/-- **The `TCBSetFlags` message**: `NBSend` on root slot 1 (the root TCB's `Thread` cap), label 17, no extra cap, length 1
(too short: the invocation returns `TruncatedMessage`). -/
abbrev WitMsg.flags : WitMsg :=
  { x0 := 1#u64, x1 := 69633#u64, x2 := 0#u64, x3 := 0#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

local notation "S2f" => witSc WitMsg.flags r wNow mt sl uw

/-- **`msg_info` at the `TCBSetFlags` state**: label 17, no extra cap, length 1. -/
theorem flags_msgInfo : msg.msg_info bst S2f RT =
    ok { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.flags (256 + 8 * (1#u64 : U64).val) = 69633#u64 := by simp [witRtW, WitMsg.flags]
  have s12 : (69633#u64 : U64) >>> 12#i32 = ok 17#u64 := by rfl
  have s9 : (69633#u64 : U64) >>> 9#i32 = ok 136#u64 := by rfl
  have s7 : (69633#u64 : U64) >>> 7#i32 = ok 544#u64 := by rfl
  have m1 : (136#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (544#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m3 : (69633#u64 : U64) &&& 127#u64 = 1#u64 := by rfl
  have le : ¬ (1#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

theorem flags_slot1 : cspace.lookup_slot bst S2f RT 1#u64 = ok (.Ok { slot := SL1, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1#u64) (by simp) (slot := SL1) (by rw [sl1v]; simp)

theorem flags_cap1 : capA bst S2f SL1 = .Thread (bwv RTb) := by
  rw [capS2_rs (i := 1) (by omega) sl1v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem flags_extra : ipc.lookup_extra_caps bst S2f RT (bwv IPb)
    { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have b0 : ipc.lookup_extra_caps_loop.body bst S2f RT (bwv IPb) 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]

/-- **`FlagsArm` at the `TCBSetFlags` state** (cptr 1). -/
theorem flags_flagsArm : FlagsArm bst (witSc WitMsg.flags r wNow mt sl uw) 1#u64 := by
  refine ⟨{ slot := SL1, bits_left := 0#u64 }, bwv RTb, bwv IPb,
    { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 }, ipc.NO_EXTRA_CAPS,
    ?_, ?_, ?_, ?_, ?_, by simp [fl4_abi.label.TCBSetFlags]⟩
  · rw [curW2]; exact flags_slot1
  · change obj.Slot.cap bst SL1 _ = _
    rw [capA_eq, flags_cap1]
  · rw [curW2]; exact flags_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact flags_extra

/-- **`NBSend`, `Send` and `Call` of `TCBSetFlags` end in an exit state** (module docstring):
the `TruncatedMessage` **error return** (stated for `NBSend` / `Send`, with the flags word, by `flags_trunc_closed`). -/
theorem flags_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL1 (witSc WitMsg.flags r wNow mt sl uw) ∧
      (∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨
          number = fl4_abi.syscall.SysCall) →
        syscall.syscall bst AR1 (witSc WitMsg.flags r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) :=
  s2c_g2_closed O WitMsg.flags
    (fun _ _ _ _ => s2c_decPre (c0 := WitMsg.flags) capOK_th (fun _ _ x hx hne => absurd (noExtra_zero hx) hne))
    (fun _ _ _ _ => s2c_sysPlace (c0 := WitMsg.flags) (fun x hx hne => absurd (noExtra_zero hx) hne) sl1_mem
      (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v))
    (fun _ _ _ _ => Or.inr (Or.inl flags_flagsArm))

/-! ## `DomainArm` -/

/-- **The `DomainSetSet` message**: `NBSend` on root slot 11 (the `Domain` cap, `fixC 11`), label 33, no extra cap, length 1
(no thread extra cap: the invocation returns `TruncatedMessage`). -/
abbrev WitMsg.domain : WitMsg :=
  { x0 := 11#u64, x1 := 135169#u64, x2 := 0#u64, x3 := 0#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

local notation "S2d" => witSc WitMsg.domain r wNow mt sl uw
local notation "SL11" => (bwv (RRb + 352))

theorem sl11v : (SL11).val = RRb + 352 := bwv_val (by omega)

theorem sl11_mem : SL11 ∈ w1OS KB IB 1 := Or.inr ⟨11, by norm_num, sl11v⟩

/-- **`msg_info` at the `DomainSetSet` state**: label 33, no extra cap, length 1. -/
theorem domain_msgInfo : msg.msg_info bst S2d RT =
    ok { label := 33#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.domain (256 + 8 * (1#u64 : U64).val) = 135169#u64 := by simp [witRtW, WitMsg.domain]
  have s12 : (135169#u64 : U64) >>> 12#i32 = ok 33#u64 := by rfl
  have s9 : (135169#u64 : U64) >>> 9#i32 = ok 264#u64 := by rfl
  have s7 : (135169#u64 : U64) >>> 7#i32 = ok 1056#u64 := by rfl
  have m1 : (264#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (1056#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m3 : (135169#u64 : U64) &&& 127#u64 = 1#u64 := by rfl
  have le : ¬ (1#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

theorem domain_slot11 : cspace.lookup_slot bst S2d RT 11#u64 = ok (.Ok { slot := SL11, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 11#u64) (by simp) (slot := SL11) (by rw [sl11v]; simp)

/-- **Root slot 11 holds the `Domain` cap.** -/
theorem domain_cap11 : capA bst S2d SL11 = .Domain := by
  rw [capS2_rs (i := 11) (by omega) sl11v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem domain_extra : ipc.lookup_extra_caps bst S2d RT (bwv IPb)
    { label := 33#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have b0 : ipc.lookup_extra_caps_loop.body bst S2d RT (bwv IPb) 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]

/-- **The `Domain` cap is typed.** -/
theorem capOK_dom {s : BS} : CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s .Domain := by
  unfold CapOK CapTyped
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> first | contradiction | (rename_i h; cases h)

/-- **`DomainArm` at the `DomainSetSet` state** (cptr 11). -/
theorem domain_domainArm : DomainArm bst (witSc WitMsg.domain r wNow mt sl uw) 11#u64 := by
  refine ⟨{ slot := SL11, bits_left := 0#u64 }, bwv IPb,
    { label := 33#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 }, ipc.NO_EXTRA_CAPS,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [curW2]; exact domain_slot11
  · change obj.Slot.cap bst SL11 _ = _
    rw [capA_eq, domain_cap11]
  · rw [curW2]; exact domain_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact domain_extra

/-- **`NBSend`, `Send` and `Call` of `DomainSetSet` end in an exit state** (module docstring):
the `TruncatedMessage` **error return** (stated for `NBSend` / `Send` by `domain_trunc_closed`). -/
theorem domain_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL11 (witSc WitMsg.domain r wNow mt sl uw) ∧
      (∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend ∨
          number = fl4_abi.syscall.SysCall) →
        syscall.syscall bst AR1 (witSc WitMsg.domain r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ⦄) :=
  s2c_g2_closed O WitMsg.domain
    (fun _ _ _ _ => s2c_decPre (c0 := WitMsg.domain) capOK_dom (fun _ _ x hx hne => absurd (noExtra_zero hx) hne))
    (fun _ _ _ _ => s2c_sysPlace (c0 := WitMsg.domain) (fun x hx hne => absurd (noExtra_zero hx) hne) sl11_mem
      (rr_capSlotW lay1 (i := 11) (by norm_num) sl11v))
    (fun _ _ _ _ => Or.inr (Or.inr domain_domainArm))

end

end Fl4ProofsA64.P3.Wit
