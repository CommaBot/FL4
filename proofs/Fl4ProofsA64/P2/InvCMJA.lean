/-
# P2 (line P2-A64I, generation 4): the small P3 facts of the Copy / Mint arm, AArch64

AArch64 only (hand-written). x86_64's Copy / Mint dischargers (`P2/InvCMEnt.lean`, `P2/InvCMAcc8.lean`) use three facts
from x86_64 P3 files that are not ported (`P3/CapRel.lean`, `P3/StPostInvAcc.lean`); here they are stated over the
AArch64 extraction, with x86_64's statements:

* `decode_encode_nullA` (x86_64 `P3.decode_encode_null`): `Cap::encode` of the null cap is `(0, 0)` and
  `Cap::decode 0 0` is the null cap (by A64 P1 `CapRt.decode_eq`);
* `lbl_mint_ne_copy` (x86_64 `P3/StPostInvAcc.lean`, beside gen 3's `lbl_del_ne_copy` in `P2/InvJA.lean`).

And x86_64's IPC-buffer lookup guard in x86_64's argument shape, for the generated copies (AArch64's
`msg.lookup_ipc_buffer.guard`, `P2/AccessFault.lean`, takes the buffer slot's words as one premise over every slot):

* `buffer_slot_okA` (x86_64 `P2/AccessCSpace.lean`'s `buffer_slot_ok`, same statement and proof);
* `msg.lookup_ipc_buffer.guardX` (x86_64 `P2/AccessCSpace.lean`'s `msg.lookup_ipc_buffer.guard` statement), from
  AArch64's `msg.lookup_ipc_buffer.guard`;
* `msg.syscall_arg.guard` (x86_64 `P2/AccessCSpace.lean`, same statement and proof: AArch64's `syscall_arg` body is
  x86_64's; `msg_register_ok` is A64 `P2/FootTimerPre.lean`'s).

(x86_64's third, `P3.set_next_flags_eq`, is replaced by a direct unfolding in the generated `set_next_flags_keep8`,
`xtask/scripts/port_p2_a64.py`.)

No premises. No existing statement changes.
-/
import Fl4ProofsA64.P2.InvJA
import Fl4ProofsA64.P1.QueueCapRt
import Fl4ProofsA64.P2.AccessFault
import Fl4ProofsA64.P2.AccessFaultU
import Fl4ProofsA64.P2.FootTimerPre
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

theorem lbl_mint_ne_copy : fl4_abi.label.CNodeMint ≠ fl4_abi.label.CNodeCopy := by
  unfold fl4_abi.label.CNodeMint fl4_abi.label.CNodeCopy; decide

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

/-- (a64; x86_64 `P3.decode_encode_null`) `Cap::encode` then `Cap::decode` on the null cap. -/
theorem decode_encode_nullA : capability.Cap.encode .Null = ok (0#u64, 0#u64) ∧
    capability.Cap.decode 0#u64 0#u64 = ok .Null := by
  refine ⟨rfl, ?_⟩
  rw [Fl4ProofsA64.P1.CapRt.decode_eq]
  rfl

/-- (a64; x86_64 `buffer_slot_ok`) The buffer slot of `t`. -/
theorem buffer_slot_okA (t : U64) : ∃ sl, obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl := by
  unfold obj.Tcb.slot; simp only [lift, bind_ok]; exact ⟨_, rfl⟩

section
variable {S : Type} {st : machine.Store S} {R : U64 → Prop} {gS : machine.Store S} [GRd gS st R]
  [L : LawfulStore st]

/-- (a64; x86_64 `msg.lookup_ipc_buffer.guard`'s statement) **`lookup_ipc_buffer`**: the `IPC_BUFFER` word and
both words of the buffer slot. -/
theorem msg.lookup_ipc_buffer.guardX (s : S) (rcv : Bool) (t : obj.Tcb) {sl : U64}
    (hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok sl)
    (hI : R (core.num.U64.wrapping_add t 3512#u64)) (hR0 : R sl) (hR8 : R (core.num.U64.wrapping_add sl 8#u64)) :
    msg.lookup_ipc_buffer gS s rcv t = msg.lookup_ipc_buffer st s rcv t :=
  msg.lookup_ipc_buffer.guard s rcv t hI fun sl' e => by
    obtain rfl := ok_inj_ff (hsl.symm.trans e)
    exact ⟨hR0, hR8⟩

/-- (a64; x86_64 `P2/AccessCSpace.lean`) `syscall_arg i`: the message register for `i < 4`, else the buffer word
`buf + 8 (i + 1)`. -/
theorem msg.syscall_arg.guard (s : S) (t : obj.Tcb) (buf i : U64)
    (hreg : ∀ r, msg.msg_register i = ok r → R (regA t r))
    (hbuf : R (core.num.U64.wrapping_add buf
      (core.num.U64.wrapping_mul (core.num.U64.wrapping_add i 1#u64) 8#u64))) :
    msg.syscall_arg gS s t buf i = msg.syscall_arg st s t buf i := by
  unfold msg.syscall_arg
  split_ifs with h1 h2
  · obtain ⟨r, hr⟩ := msg_register_ok i
    rw [hr]; simp only [bind_ok]
    exact obj.Tcb.reg.guard t s r (hreg r hr)
  · simp only [lift, bind_ok]
    exact msg.buf_get.guard s buf _ hbuf
  · rfl

end

end Fl4ProofsA64.P2.PathObl
