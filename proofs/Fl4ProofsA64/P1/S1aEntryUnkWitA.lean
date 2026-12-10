/-
P1 (aarch64, A64-P1 entry witnesses, Wave 16 slot 1): **`w1_unkTotal_chain` / `w1_unkTotal_ent`**, the out-of-range `syscall` of `S1aEntrySysUnkTA` instantiated at the boot witness `w1` on `SysDebugSnapshot`,
closing Fable W14 P1 and W15 P2-1.

`SysDebugSnapshot` (-16) is below `SYSCALL_MIN` and is a debug number: `debug_syscall` answers `(true, s, a)` for it, so `UnkPre2` holds at every state (`unkPre2_snap`), whatever `UnkPre`'s
nested facts say about the declined-debug arms. At `w1` the current thread is core 0's idle TCB (`FLAGS` = `FPU_DISABLED` = 1: `TRAP_SYSCALLS` = 2 is clear), so the `FAULT_IP` write, `reg`, `flags` prefix
(`w1_unkHpre`) is discharged by the word facts of `w1`. `syscall.syscall` then runs to `(false, s1, a)` with `s1` the written state (`w1_snap_ksb`), so the `.ent`'s `[S]` premise `hksb` holds
(`ksb` is kept by every write) and `SysPlace` is `w1_sysPlace` (S1aEntryWitSlotTyA), `UserOK` at `U = ∅` is empty.
Named premises: [P] `P0.ArchTotal`, `ArchPlat`, `BootLay1`, `BootCanon`. No [J]/[W]; no `UnkPre2` / `hksb` hypothesis left. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryWitSlotTyA
import Fl4ProofsA64.P1.S1aEntrySysUnkTA
import Fl4ProofsA64.P1.LocalNbwRun
import Fl4ProofsA64.P1.LocalSys

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

section generic
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

theorem snap_ne_putc : fl4_abi.syscall.SysDebugSnapshot ≠ fl4_abi.syscall.SysDebugPutChar := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugPutChar]

theorem snap_ne_dump : fl4_abi.syscall.SysDebugSnapshot ≠ fl4_abi.syscall.SysDebugDumpScheduler := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugDumpScheduler]

theorem snap_ne_halt : fl4_abi.syscall.SysDebugSnapshot ≠ fl4_abi.syscall.SysDebugHalt := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugHalt]

theorem snap_ne_name : fl4_abi.syscall.SysDebugSnapshot ≠ fl4_abi.syscall.SysDebugNameThread := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysDebugNameThread]

theorem snap_ne_vm : fl4_abi.syscall.SysDebugSnapshot ≠ fl4_abi.syscall.SysVMEnter := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SysVMEnter]

theorem flag1_clear : ((1#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 := by
  first
  | (unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS; decide)
  | (apply UScalar.eq_of_val_eq; simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS.val_eq])

theorem snap_lt_min : fl4_abi.syscall.SysDebugSnapshot < fl4_abi.syscall.SYSCALL_MIN := by
  simp [fl4_abi.syscall.SysDebugSnapshot, fl4_abi.syscall.SYSCALL_MIN]

/-- **`debug_syscall` on `SysDebugSnapshot` answers `(true, s, a)`.** -/
theorem debug_syscall_snap (s : S) (a : A) (t : U64) :
    syscall.debug_syscall st ar s a t fl4_abi.syscall.SysDebugSnapshot = ok (true, s, a) := by
  have e : fl4_abi.config.ENABLE_SMP_SUPPORT = true := by simp [fl4_abi.config.ENABLE_SMP_SUPPORT]
  unfold syscall.debug_syscall
  simp only [e, ↓reduceIte]
  rw [if_neg snap_ne_halt]

/-- **`handle_unknown_syscall` on `SysDebugSnapshot` keeps the state and the arch state.** -/
theorem handle_unknown_snap (s : S) (a : A) :
    syscall.handle_unknown_syscall st ar s a fl4_abi.syscall.SysDebugSnapshot false = ok (false, s, a) := by
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  unfold syscall.handle_unknown_syscall
  rw [cur_thread_ok]
  simp only [bind_ok, eP, eD, ↓reduceIte, snap_ne_putc, snap_ne_dump, debug_syscall_snap]
  first | rfl | simp

/-- **`UnkPre2` on `SysDebugSnapshot` holds at every state.** -/
theorem unkPre2_snap (H : Heap) (Ac Cs OS : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (s : S) (a : A) : UnkPre2 st ar H Ac Cs OS extra slot fl4_abi.syscall.SysDebugSnapshot s a := by
  refine ⟨fun _ _ hp hd => ?_, fun h => absurd h snap_ne_name, fun h => absurd h snap_ne_vm⟩
  rw [debug_syscall_snap]
  exact (WP.spec_ok _).2 fun e => by cases e

end generic

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **The `FLAGS` word of `w1`'s current thread** (core 0's idle TCB) is `FPU_DISABLED`. -/
theorem w1_curFlags :
    bL.mem (w1S kb ib nc r now mt sl uw) (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) = 1#u64 := by
  have h0 := cur_mem P.w0 (r := r) (now := now) (mt := mt)
  rw [cur1 P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw),
    w1_tI P h0 (K := 3456#u64) (by simp) (fun _ => by simp)]
  obtain ⟨c, hc, e⟩ := bootH_tcbs h0
  exact ((bootS_mem P.w0 _).trans (tcbM P.w0 hc e (K := 3456#u64) (by simp))).trans (by simp [tcbW])

/-- **The prefix of `syscall.syscall` at `w1`**: `reg NEXT_IP`, the `FAULT_IP` write, `flags` (`TRAP_SYSCALLS` clear), then `UnkPre2` on `SysDebugSnapshot`. -/
theorem w1_unkHpre {A : Type _} {ar : machine.Arch A} (a : A) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} :
    obj.Tcb.reg bst (bL.curW (w1S kb ib nc r now mt sl uw)) (w1S kb ib nc r now mt sl uw) layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg bst (bL.curW (w1S kb ib nc r now mt sl uw)) (w1S kb ib nc r now mt sl uw) layout.reg.FAULT_IP
        (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags bst (bL.curW (w1S kb ib nc r now mt sl uw)) s1 ⦃ f =>
          (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
            UnkPre2 bst ar (w1H kb ib nc) (w1H kb ib nc).scs (bootCs nc) (w1OS kb ib nc) extra slot
              fl4_abi.syscall.SysDebugSnapshot s1 a ⦄ ⦄ ⦄ := by
  have htT : bL.curW (w1S kb ib nc r now mt sl uw) ∈ (w1H kb ib nc).tcbs :=
    cur1_mem P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have ht' := w1_tcbPlaced P _ htT
  rw [reg_ok]
  refine (WP.spec_ok _).2 ?_
  refine WP.spec_mono (obj.Tcb.set_reg.wrK (L := bL) (w1S kb ib nc r now mt sl uw)
    (bL.curW (w1S kb ib nc r now mt sl uw)) layout.reg.FAULT_IP _ ht' (by simp [layout.reg.FAULT_IP])) ?_
  rintro s1 ⟨K, hK, e1⟩
  rw [flags_ok]
  refine (WP.spec_ok _).2 ⟨?_, unkPre2_snap _ _ _ _ _ _ _ _⟩
  have hK' : K.val = 528 := by rw [hK]; simp [layout.reg.FAULT_IP]
  have e2 : bL.mem s1 (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) =
      bL.mem (w1S kb ib nc r now mt sl uw) (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) := by
    rw [e1]
    exact mem_wr_ne' (field_aligned ht' (by omega) (by omega)) (field_aligned ht' (by simp) (by simp))
      (tcb_word_ne ht' ht' (by omega) (by simp) (fun _ => by simp; omega))
  rw [e2, w1_curFlags P]
  exact flag1_clear

/-- **`syscall.syscall` on `SysDebugSnapshot` at `w1` keeps `ksb`** (every write keeps it; the run ends at `FAULT_IP`-written `w1`). -/
theorem w1_snap_ksb {A : Type _} {ar : machine.Arch A} (a : A) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot false ⦃ _ s' _ =>
      bL.ksb s' = bL.ksb (w1S kb ib nc r now mt sl uw) ⦄ := by
  have htT : bL.curW (w1S kb ib nc r now mt sl uw) ∈ (w1H kb ib nc).tcbs :=
    cur1_mem P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have ht' := w1_tcbPlaced P _ htT
  unfold syscall.syscall
  rw [cur_thread_ok]
  simp only [bind_ok]
  rw [reg_ok]
  simp only [lift, bind_ok]
  refine WP.spec_bind (obj.Tcb.set_reg.wrK (L := bL) (w1S kb ib nc r now mt sl uw)
    (bL.curW (w1S kb ib nc r now mt sl uw)) layout.reg.FAULT_IP _ ht' (by simp [layout.reg.FAULT_IP])) ?_
  rintro s1 ⟨K, hK, e1⟩
  have hK' : K.val = 528 := by rw [hK]; simp [layout.reg.FAULT_IP]
  have e2 : bL.mem s1 (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) =
      bL.mem (w1S kb ib nc r now mt sl uw) (wa (bL.curW (w1S kb ib nc r now mt sl uw)) 3456#u64) := by
    rw [e1]
    exact mem_wr_ne' (field_aligned ht' (by omega) (by omega)) (field_aligned ht' (by simp) (by simp))
      (tcb_word_ne ht' ht' (by omega) (by simp) (fun _ => by simp; omega))
  rw [flags_ok]
  simp only [lift, bind_ok]
  rw [e2, w1_curFlags P]
  have h0 := flag1_clear
  simp only [lift, bind_ok, h0, bne_self_eq_false, ite_false, snap_lt_min, ite_true, handle_unknown_snap]
  exact (WP.spec_ok _).2 (by rw [e1]; exact bL.ksb_wr _ _ _)

/-- **`w1_unkTotal_chain`**: `syscall.syscall` on `SysDebugSnapshot` at `w1` (any extra-cap array / invoked slot of `OS`) maps the chain state with `DelIn` to a chain state;
`UnkPre2`, `SysPlace` and the prefix are discharged. -/
theorem w1_unkTotal_chain {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat) (n : U64) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS kb ib nc) (hs : slot ∈ w1OS kb ib nc)
    (hsw : CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame slot) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot false ⦃ _ s' _ =>
      ∃ Ac', ∃ Ub', Ub' ⊆ w1Ub ∧
        S1aChain bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub Ub' w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits KLv n
          ib.val (ib.val + nc * 8192) Ac' s' ⦄ :=
  syscall.syscall.unkTotal.chain hA a (Or.inl snap_lt_min) (w1_s1aChainD P hA hPl Q Re bits KLv n)
    (w1_sysPlace P Q hk hi hext hs hsw) (w1_unkHpre P a)

set_option maxHeartbeats 8000000 in
/-- **`w1_unkTotal_ent`**: the same run's `S1aStepEnt` at `w1` (`U = ∅`), the `[S]` premise `hksb` discharged by `w1_snap_ksb`. -/
theorem w1_unkTotal_ent {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits KLv : U64 → Nat) (n : U64) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hk : kb.val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44) (hi : ib.val + nc * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS kb ib nc) (hs : slot ∈ w1OS kb ib nc)
    (hsw : CapSlotW (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame slot) :
    syscall.syscall bst ar (w1S kb ib nc r now mt sl uw) a fl4_abi.syscall.SysDebugSnapshot false ⦃ _ s' _ =>
      S1aStepEnt bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ ib.val (ib.val + nc * 8192) s' ⦄ :=
  syscall.syscall.unkTotal.ent hA a (Or.inl snap_lt_min) (w1_s1aChainD P hA hPl Q Re bits KLv n)
    (w1_sysPlace P Q hk hi hext hs hsw) (w1_unkHpre P a) (fun b hb => absurd hb (Set.notMem_empty b)) (w1_snap_ksb P a)

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
