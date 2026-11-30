/-
# P2 (AArch64 local timer): the x86_64 helpers the `TCB_SetTimer` footprint modules use

The generated AArch64 copies of `P2/FootTimerSet*.lean` (`port_p2_a64.py`) name a few x86_64 P1 / P2
helpers no AArch64 module has. This module gives them over AArch64, with x86_64's statements but for
AArch64's numbers:

* `inv_prefix` (x86_64 `P1/LocalInv.lean`): the local entry's prefix (`FAULT_IP` write,
  `update_timestamp`) keeps the rest, from line p2a64's `lvr_prefix` / `lvr_tK` / `lvr_oK`
  (`P1/LocalVcpuKeep.lean`); AArch64's `FAULT_IP` is TCB offset 528 (x86_64 392). x86_64's `lt_prefix` is
  replaced in the generated text by `lvr_prefix` itself (a `-- a64:` rule);
* `schedule_tcb_sch` (x86_64 `P1/FastRR.lean`; `schedule_tcb`'s body is the same);
* `PathObl.set_state_ok'` (x86_64 `P2/AccessIo.lean`), `PathObl.msg.msg_info.guard`, `msg_register_ok`, `msg.syscall_arg.guard_lt`, `n_msg_regs`,
  `msg_register_zero` / `msg_register_one` (AArch64: `X2` / `X3`; x86_64 `R10` / `R8`),
  `msg.reply_success_empty.guard` (x86_64 `P2/AccessCSpace.lean`, `P2/AccessIo.lean`).

No named premises.
-/
import Fl4ProofsA64.P2.FootTimerIns
import Fl4ProofsA64.P2.AccessFault
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

theorem set_state_ok' (s : S) (t v : U64) : obj.Tcb.set_state st t s v = ok (L.wr s (stA t) v) := by
  unfold obj.Tcb.set_state stA; simp only [lift, bind_ok, L.write_eq]

theorem msg.msg_info.guard (s : S) (t : obj.Tcb) (h : R (regA t layout.reg.MSG_INFO)) :
    msg.msg_info gS s t = msg.msg_info st s t := by
  unfold msg.msg_info
  rw [obj.Tcb.reg.guard t s _ h]

/-- The register a message register lives in. -/
theorem msg_register_ok (i : U64) : ∃ r, msg.msg_register i = ok r := by
  unfold msg.msg_register
  split_ifs <;> exact ⟨_, rfl⟩

/-- `syscall_arg` of a message register (`i < 4`) reads that register only. -/
theorem msg.syscall_arg.guard_lt (s : S) (t : obj.Tcb) (buf i : U64) (hi : i < msg.N_MSG_REGISTERS)
    (hreg : ∀ r, msg.msg_register i = ok r → R (regA t r)) :
    msg.syscall_arg gS s t buf i = msg.syscall_arg st s t buf i := by
  unfold msg.syscall_arg
  simp only [if_pos hi]
  obtain ⟨r, hr⟩ := msg_register_ok i
  rw [hr]; simp only [bind_ok]
  exact obj.Tcb.reg.guard t s r (hreg r hr)

theorem n_msg_regs : msg.N_MSG_REGISTERS = 4#u64 := by unfold msg.N_MSG_REGISTERS; rfl

theorem msg_register_zero : msg.msg_register 0#u64 = ok layout.reg.X2 := by
  unfold msg.msg_register; simp

theorem msg_register_one : msg.msg_register 1#u64 = ok layout.reg.X3 := by
  unfold msg.msg_register; simp

/-- `reply_success_empty t` writes `t`'s `BADGE` and `MSG_INFO` registers. -/
theorem msg.reply_success_empty.guard (s : S) (t : obj.Tcb) (h1 : W (regA t layout.reg.BADGE))
    (h2 : W (regA t layout.reg.MSG_INFO)) :
    msg.reply_success_empty gS s t = msg.reply_success_empty st s t := by
  unfold msg.reply_success_empty
  rw [obj.Tcb.set_reg.guard t s _ _ h1, set_reg_ok' s t]
  simp only [bind_ok]
  have e : ∀ m, msg.set_msg_info gS (L.wr s (regA t layout.reg.BADGE) 0#u64) t m =
      msg.set_msg_info st (L.wr s (regA t layout.reg.BADGE) 0#u64) t m :=
    fun m => msg.set_msg_info.guard _ t m h2
  simp only [e]

end

end Fl4ProofsA64.P2.PathObl

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- `schedule_tcb` of a schedulable thread is no write (x86_64 `P1/FastRR.lean`). -/
theorem schedule_tcb_sch (s : S) (x : obj.Tcb) (hs : sched.is_schedulable st s x = ok true) :
    sched.schedule_tcb st s x = ok s := by
  unfold sched.schedule_tcb
  rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s)]; simp only [bind_ok]
  rw [eq_of_spec_fd (obj.Tcb.eq.spec _ _)]; simp only [bind_ok]
  split
  · rw [eq_of_spec_fd (sched.action.spec (L := L) s)]; simp only [bind_ok]
    split
    · rw [hs]; simp only [bind_ok, ↓reduceIte]
    · rfl
  · rfl

/-- **The prefix keeps the current thread, `t`'s words but `FAULT_IP` and every word outside the TCBs and
nodes** (x86_64 `inv_prefix`, offset 528). -/
theorem inv_prefix {T Cs : Set U64} {s s1 s2 : S} {a a2 : A} {t v : U64}
    (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs)
    (et : sched.cur_thread st s = ok t) (htT : t ∈ T)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s1)
    (hu : sched.update_timestamp st ar s1 a = ok (s2, a2)) (hA : P0.ArchTotal ar) :
    sched.cur_thread st s2 = ok t ∧
      (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
        L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K)) ∧
      (∀ b, OutsideObjs st T Cs s b → L.mem s2 b = L.mem s b) := by
  obtain ⟨-, hW, et2⟩ := lvr_prefix ar hT hN et htT es1 hu hA
  exact ⟨et2, lvr_tK hN htT (hT t htT) hW, lvr_oK hN hcC htT (hT t htT) hW⟩

end

end Fl4ProofsA64.P2
