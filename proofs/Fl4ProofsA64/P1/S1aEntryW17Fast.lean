/-
P1 (aarch64, A64-P1 entry witnesses, Wave 17 slot 1): **`fast = true` at the boot witness `w1`** for the out-of-range `SysDebugSnapshot` call.

`syscall.syscall … true` differs from `… false` only on `SysReplyRecv` (`fastpath.reply_recv`) and in `unknown_syscall_fault` (reached by a trapped `SVC`, or by a
declined debug number). `SysDebugSnapshot` is answered by `debug_syscall` (`handle_unknown_snap`), which never reads `fast`, and `w1`'s current thread (core 0's
idle TCB) has `TRAP_SYSCALLS` clear (`w1_curFlags`), so no fast path is ever entered: the `true` run **equals** the `false` run (`w1_snap_fast_eq`).
Hence no `FastPre` (`RRPreAt`, `UsfPre`, `HusPre`) fact is needed at `w1` for this number, and `S1aEntryUnkWitA.w1_unkTotal_ent` carries over:
* `handle_unknown_snap_fast`: `handle_unknown_syscall … SysDebugSnapshot fast = ok (false, s, a)` for either `fast`.
* `w1_snap_fast_eq`: the two runs are equal.
* `w1_unkTotal_fast_chain` / `w1_unkTotal_fast_ent`: the Wave 16 theorems for `fast = true`.
Named premises: as `S1aEntryUnkWitA`: [P] `P0.ArchTotal`, `ArchPlat`, `BootLay1`, `BootCanon`. No [J]/[W]/[S]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryUnkWitA
import Fl4ProofsA64.P1.FastDecline

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

section generic
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- **`handle_unknown_syscall` on `SysDebugSnapshot` keeps the state, whatever `fast` is.** -/
theorem handle_unknown_snap_fast (s : S) (a : A) (fast : Bool) :
    syscall.handle_unknown_syscall st ar s a fl4_abi.syscall.SysDebugSnapshot fast = ok (false, s, a) := by
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  unfold syscall.handle_unknown_syscall
  rw [cur_thread_ok]
  simp only [bind_ok, eP, eD, ↓reduceIte, snap_ne_putc, snap_ne_dump, debug_syscall_snap]
  first | rfl | simp

end generic

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **The `fast = true` run of `SysDebugSnapshot` at `w1` is the `fast = false` run.** -/
theorem w1_snap_fast_eq {A : Type _} {ar : machine.Arch A} (a : A) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot true =
      syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot false := by
  have htT : bL.curW (w1S kb ib nc r now mt sl uw) ∈ (w1H kb ib nc).tcbs :=
    cur1_mem P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have ht' := w1_tcbPlaced P _ htT
  obtain ⟨s1, es, K, hK, e1⟩ := spec_ex_fd (obj.Tcb.set_reg.wrK (L := bL) (w1S kb ib nc r now mt sl uw)
    (bL.curW (w1S kb ib nc r now mt sl uw)) layout.reg.FAULT_IP
    (core.num.U64.wrapping_sub (bL.mem (w1S kb ib nc r now mt sl uw)
      (regA (bL.curW (w1S kb ib nc r now mt sl uw)) layout.reg.NEXT_IP)) 4#u64) ht' (by simp [layout.reg.FAULT_IP]))
  have hK' : K.val = 528 := by rw [hK]; simp [layout.reg.FAULT_IP]
  have e2 : bL.mem s1 (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) =
      bL.mem (w1S kb ib nc r now mt sl uw) (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) := by
    rw [e1]
    exact mem_wr_ne' (field_aligned ht' (by omega) (by omega)) (field_aligned ht' (by simp) (by simp))
      (tcb_word_ne ht' ht' (by omega) (by simp) (fun _ => by simp; omega))
  have h0 := flag1_clear
  unfold syscall.syscall
  rw [cur_thread_ok]
  simp only [bind_ok]
  rw [reg_ok]
  simp only [lift, bind_ok]
  rw [es]
  simp only [bind_ok]
  rw [flags_ok]
  simp only [lift, bind_ok]
  rw [e2, w1_curFlags P]
  simp only [h0, bne_self_eq_false, snap_lt_min, ite_true, handle_unknown_snap_fast, Bool.false_eq_true, ↓reduceIte]

/-- **`w1_unkTotal_chain` for `fast = true`.** -/
theorem w1_unkTotal_fast_chain {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat) (n : U64) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS kb ib nc) (hs : slot ∈ w1OS kb ib nc)
    (hsw : CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame slot) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot true ⦃ _ s' _ =>
      ∃ Ac', ∃ Ub', Ub' ⊆ w1Ub ∧
        S1aChain bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
          ib.val (ib.val + nc * 8192) Ac' s' ⦄ := by
  rw [w1_snap_fast_eq P a]
  exact w1_unkTotal_chain P hA hPl Q Re bits KLv n a hk hi hext hs hsw

set_option maxHeartbeats 8000000 in
/-- **`w1_unkTotal_ent` for `fast = true`**: `S1aStepEnt` at `w1` (`U = ∅`) of the fast entry on `SysDebugSnapshot`. -/
theorem w1_unkTotal_fast_ent {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat) (n : U64) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS kb ib nc) (hs : slot ∈ w1OS kb ib nc)
    (hsw : CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame slot) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot true ⦃ _ s' _ =>
      S1aStepEnt bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ ib.val (ib.val + nc * 8192) s' ⦄ := by
  rw [w1_snap_fast_eq P a]
  exact w1_unkTotal_ent P hA hPl Q Re bits KLv n a hk hi hext hs hsw

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
