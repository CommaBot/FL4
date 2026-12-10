import Fl4ProofsA64.P1.S1aActRun2S2

/-!
P1 (aarch64, Wave 33 slot 5): **one `TRAP_SYSCALLS` syscall from an entry state whose current thread has the flag set**, either budget.

* **`syscall.syscall.trap.step`**: from `S1aEntryState`, `nvm` and the flags word of the current thread (TCB offset 3456) having
  `TRAP_SYSCALLS`, every syscall number takes one `S1aStepAny` step (`sysTrap` or `sysTrapExh`) to an `S1aExitState`. The per-run facts of
  the two constructors are derived: the prefix reads are total, the flags word survives the `FAULT_IP` write, and the branch on `BudgetSuff`
  after `update_timestamp` is a case split, not a premise.

* **`syscall.syscall.trap.arm`**: in the same states `syscall` equals `unknown_syscall_fault` from the state `s0` left by the
  `FAULT_IP := NEXT_IP - 4` write, with fault number `x8`, the current thread's `X8` register in `s0` (not the syscall `number`).

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside the entry state). No `[S]`/`[W]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

set_option maxHeartbeats 16000000 in
/-- **A syscall by a thread with `TRAP_SYSCALLS` set is one step of the run relation, to an exit state** (module docstring). -/
theorem syscall.syscall.trap.step (hA : P0.ArchTotal ar) {s : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hf : L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64)
    (a : A) (number : Std.I64) :
    ∃ r s' a', syscall.syscall st ar s a number false = ok (r, s', a') ∧
      S1aStepAny st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s s' ∧
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' := by
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E'
  have q := D.ch.blk.1.choose_spec.choose_spec
  have ht : TcbAddr (L.curW s) := q.tcbs _ q.curT
  -- the prefix reads
  obtain ⟨next, enext, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NEXT_IP L.total) fun _ _ => trivial)
  have hfip : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
  obtain ⟨s1, e1, ⟨K1, hK1, es1⟩, hrest⟩ := spec_exists_u (WP.spec_and
    (obj.Tcb.set_reg.wrK (st := st) s (L.curW s) layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ht hfip)
    (syscall.fault_ip_set.chainDK (core.num.U64.wrapping_sub next 4#u64) (P := fun _ => True) D Pz
      (WP.spec_mono (obj.Tcb.set_reg.wrK (st := st) s (L.curW s) layout.reg.FAULT_IP
        (core.num.U64.wrapping_sub next 4#u64) ht hfip) fun _ _ => trivial)))
  obtain ⟨⟨Ub1, -, D1, -⟩, Pz1, -⟩ := hrest
  have f1 : RvSt st H.tcbs s s1 := by
    rw [es1]
    exact RvSt.wr_field q.tcbs q.curT (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
      (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
  have hflag : L.mem s1 (core.num.U64.wrapping_add (L.curW s) 3456#u64) =
      L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) := by
    have hK1v : K1.val < 4096 := by rw [hK1]; simp [layout.reg.FAULT_IP]
    rw [es1]
    exact L.mem_wr_ne (field_aligned ht hK1v (by rw [hK1]; simp [layout.reg.FAULT_IP]))
      (field_aligned (K := 3456#u64) ht (by simp) (by simp))
      (fun e => field_ne (K2 := 3456#u64) ht ht hK1v (by simp) (fun _ => by rw [hK1]; simp [layout.reg.FAULT_IP])
        (UScalar.eq_of_val_eq e))
  obtain ⟨x8, ex8, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (P0.obj.Tcb.reg.p0 st (L.curW s) s1 layout.reg.X8 L.total) fun _ _ => trivial)
  -- `update_timestamp` runs to some state; the budget branch is a case split
  obtain ⟨⟨s2, a2⟩, e2, h2⟩ := spec_exists_u (sched.update_timestamp.place hA a D1 Pz1 (hRV.rvSt f1))
  simp only [WP.uncurry'_pair] at h2
  have wrap : ∀ P : S → A → Prop, P s2 a2 →
      obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
          obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ∧
            obj.Tcb.reg st (L.curW s) s1 layout.reg.X8 ⦃ _x8 =>
              sched.update_timestamp st ar s1 a ⦃ s2 a2 => P s2 a2 ⦄ ⦄ ⦄ ⦄ ⦄ := by
    intro P hP
    rw [enext, WP.spec_ok, e1, WP.spec_ok, flags_ok, WP.spec_ok]
    refine ⟨by rw [hflag]; exact hf, ?_⟩
    rw [ex8, WP.spec_ok, e2, WP.spec_ok]
    simpa only [WP.uncurry'_pair] using hP
  by_cases hb : BudgetSuff st ar s2 a2
  · have hpre := wrap (fun s2 a2 => BudgetSuff st ar s2 a2 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ RunVcpuInv st H.tcbs s2) ⟨hb, h2.1, h2.2⟩
    obtain ⟨⟨r, s', a'⟩, e, hx⟩ := spec_exists_u (syscall.syscall.trap.exit hA a (number := number) E nvm hpre)
    exact ⟨r, s', a', e, S1aStepAny.sysTrap nvm hpre e, by simpa only [WP.uncurry'_pair] using hx⟩
  · have hpre := wrap (fun s2 a2 => ¬ BudgetSuff st ar s2 a2) hb
    obtain ⟨⟨r, s', a'⟩, e, hx⟩ := spec_exists_u (syscall.syscall.trap.exh.exit hA a (number := number) E nvm hpre)
    exact ⟨r, s', a', e, S1aStepAny.sysTrapExh nvm hpre e, by simpa only [WP.uncurry'_pair] using hx⟩

/-- **With the flag set, `syscall` is `unknown_syscall_fault`**, whatever `number`: from `s0`, the state after the
`FAULT_IP := NEXT_IP - 4` write, with fault number `x8` = the current thread's `X8` register read in `s0`. -/
theorem syscall.syscall.trap.arm {s : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hf : L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64)
    (a : A) (number : Std.I64) :
    ∃ next s0 x8, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok next ∧
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) = ok s0 ∧
      obj.Tcb.reg st (L.curW s) s0 layout.reg.X8 = ok x8 ∧
      syscall.syscall st ar s a number false = syscall.unknown_syscall_fault st ar s0 a x8 false := by
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := E
  have q := D.ch.blk.1.choose_spec.choose_spec
  have ht : TcbAddr (L.curW s) := q.tcbs _ q.curT
  obtain ⟨next, enext, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.NEXT_IP L.total) fun _ _ => trivial)
  have hfip : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
  obtain ⟨s1, e1, K1, hK1, es1⟩ := spec_exists_u
    (obj.Tcb.set_reg.wrK (st := st) s (L.curW s) layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ht hfip)
  have hK1v : K1.val < 4096 := by rw [hK1]; simp [layout.reg.FAULT_IP]
  have hflag : L.mem s1 (core.num.U64.wrapping_add (L.curW s) 3456#u64) =
      L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) := by
    rw [es1]
    exact L.mem_wr_ne (field_aligned ht hK1v (by rw [hK1]; simp [layout.reg.FAULT_IP]))
      (field_aligned (K := 3456#u64) ht (by simp) (by simp))
      (fun e => field_ne (K2 := 3456#u64) ht ht hK1v (by simp) (fun _ => by rw [hK1]; simp [layout.reg.FAULT_IP])
        (UScalar.eq_of_val_eq e))
  obtain ⟨x8, ex8, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (P0.obj.Tcb.reg.p0 st (L.curW s) s1 layout.reg.X8 L.total) fun _ _ => trivial)
  have hc : ((L.mem s (core.num.U64.wrapping_add (L.curW s) 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) !=
      0#u64) = true := by simpa using hf
  refine ⟨next, s1, x8, enext, e1, ex8, ?_⟩
  unfold syscall.syscall
  rw [cur_thread_ok, bind_ok, enext, bind_ok]
  simp only [lift, bind_ok]
  rw [e1, bind_ok, flags_ok, bind_ok, hflag]
  simp only [lift, bind_ok, hc, if_true]
  rw [ex8, bind_ok]

end Fl4ProofsA64.P1.W7.R.ST
