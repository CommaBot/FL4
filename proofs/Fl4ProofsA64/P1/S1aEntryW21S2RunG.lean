/-
P1 (aarch64, A64-P1 Wave-21 slot 2, part 2): **`SnRun` at the root-current state `S2`, for any `blk`** (prefix `s2rung_`).

W20-S4's `s2_hP` / `s2_snRun_final` are for `handle_invocation … false false false false` (`NBSend`). The run of `handle_invocation` at `S2` for the CNode Copy message does not depend
on `blk` or `don` (the lookups and the decode take them as plain arguments; `wit_decodeOk` and `wit_notPreempted` are generic in `blk call don`), so this file restates the run with `blk don`
as parameters (and `is_call = false`), with both placement interfaces discharged as in `S1aEntryW20S2RunQ`:
* **`s2_hPg`**: `handle_invocation bst AR1 S2 a false blk don false 2#u64` posts `SysPlace` and keeps the `RUN_VCPU` words (the `TS_RESTART` caller is set running);
* **`s2_snRunB`**: `SnRun … blk S2 a 2#u64` for every `blk` (the `Err` arm is vacuous, `after_invocation` is the identity). `s2_snRun_final` is `s2_snRunB … false`
  (left for the unfreeze merge: `s2_hP` is `s2_hPg` at `blk = don = false`).

Named premises: [W] `WitUw uw` (the two IPC-buffer words). No `[J]`, no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2RunQ
import Fl4ProofsA64.P1.S1aReplyEmptyKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "SL2" => (bwv (RRb + 64))

/-- **`handle_invocation` at `S2` posts `SysPlace` and keeps the `RUN_VCPU` words, for any `blk`, `don`** (module docstring). -/
theorem s2_hPg (U : WitUw uw) (a : WA) (call blk don : Bool) :
    syscall.handle_invocation bst AR1 S2 a call blk don false 2#u64 ⦃ _ s1 _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 witExtra SL2 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2 (runVcpuA t) ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have ct : sched.cur_thread bst S2 = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have c : obj.Slot.cap bst SL2 S2 = ok RC := by rw [capA_eq, wit_cap2]
  obtain ⟨s', d⟩ := wit_decodeOk (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) U AR1 a blk call don
  have hSPd := syscall.decode_invocation.cnode_cpPlace (ar := AR1) s2_decPre s2_sysPlace s2_sys.1 s2_sys.2 D.I.del.vr c a
    (lbl := 24#u64) (Or.inl (by simp [fl4_abi.label.CNodeCopy])) rfl 5#u64 blk call don false (bwv IPb)
  have hrv := syscall.decode_invocation.cnode_rvKeep (ar := AR1) (Ac := (H1).scs) s2_decPre s2_sysPlace s2_sys.1 c a
    (lbl := 24#u64) (Or.inl (by simp [fl4_abi.label.CNodeCopy])) rfl 5#u64 blk call don false (bwv IPb)
  have post := WP.spec_and hSPd hrv
  rw [d] at post
  obtain ⟨hsp, hrvk, hbk⟩ := (WP.spec_ok _).1 post
  unfold syscall.handle_invocation
  rw [ct, bind_ok, wit_msgInfo, bind_ok, wit_slot2, bind_ok]
  try simp only
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, wit_extraCaps U, bind_ok]
  try simp only
  rw [n, if_pos (by scalar_tac), if_neg ne, bind_ok, d, bind_ok]
  try simp only
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hr : i = sched.TS_RESTART
  · rw [if_pos hr]
    have hsr : bL.mem s' (stA RT) = sched.TS_RESTART := by rw [← ei]; exact hr
    have hmid : (if call = true then msg.reply_success_empty bst s' RT else ok s') ⦃ s2 =>
        BlkOK bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs s2 ∧
          SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s2 witExtra SL2 ∧
          (∀ y ∈ (H1).tcbs, bL.mem s2 (runVcpuA y) = bL.mem s' (runVcpuA y)) ∧ bL.mem s2 (stA RT) = bL.mem s' (stA RT) ⦄ := by
      split
      · exact msg.reply_success_empty.sysPlace hbk hsp w1_rtT
      · exact (WP.spec_ok _).2 ⟨hbk, hsp, fun _ _ => rfl, rfl⟩
    refine WP.spec_bind hmid fun s2 ⟨hb2, hp2, hv2, he2⟩ => ?_
    refine WP.spec_bind (WP.spec_and
      (sched.set_thread_state.sysPlace hb2.1.choose_spec.choose_spec hp2 w1_rtT _)
      (sched.set_thread_state.running.rvKeep (Ac := (H1).scs) hb2 w1_rtT (he2.trans hsr))) fun s3 h3 => ?_
    refine (WP.spec_ok _).2 ⟨h3.1, fun t ht => ?_⟩
    rw [h3.2 t ht, hv2 t ht, hrvk t ht]
  · rw [if_neg hr]
    exact (WP.spec_ok _).2 ⟨hsp, hrvk⟩

/-- **`SnRun` at `(S2, a)` for the CNode Copy message, for any `blk`** (module docstring). -/
theorem s2_snRunB (U : WitUw uw) (a : WA) (blk : Bool) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs witExtra SL2 blk S2 a 2#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hSP, hRv⟩ := spec_existsA (s2_hPg U a false blk false)
  have hc : bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP) = 2#u64 := by
    rw [curW2]; exact wit_capWord
  have hnerr : ∀ x, r1 ≠ core.result.Result.Err x := fun x hx => by
    subst hx
    refine wit_notPreempted (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (a := a) U (call := false) (blk := blk)
      (don := false) (x := x) (s' := s1) (a' := a1) ?_
    rw [hc]; exact he
  have hok : r1 = core.result.Result.Ok () := by
    rcases r1 with u | x
    · cases u; rfl
    · exact absurd rfl (hnerr x)
  subst hok
  unfold SnRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (hnerr x), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2_runVcpu_zero ht]) hne

end

end Fl4ProofsA64.P3.Wit
