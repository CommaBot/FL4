import Fl4ProofsA64.P3.S1aMainExtra
import Fl4ProofsA64.P3.S1aCfgTDisj

/-!
P3 (aarch64, W36 slot 2): **the lookup, message-word and alignment premises of `syscall.syscall.configureT.entryV`** (mainline step 5) from words of the entry state.

**`cfg_lookups`**: `hcap`, `hlk`, `hex`, `hexv`, `h0`–`h2`. **`msg_info_cfg`**: `hmi` from the `X1` word `20867` (label 5, three extra caps, length 3).
**`syscall_arg_zero`**: `ha0`–`ha2` from zero `X2`–`X4`. **`cfg_align`**: `aD1`–`aD3`, `aT`, `aX0`, `aX1`. **`al_slot`**: `aS0`, `aS1`, `aSl`.
Not covered: `hbuf` (the root thread's IPC buffer, a persistent fact), the budget / clock premises and the kept-word premises (`MainInv`).

Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

local notation "wa" => core.num.U64.wrapping_add

theorem al_slot {cn sa i : U64} (h8 : cn.val % 8 = 0) (h : sa.val = cn.val + 32 * i.val) : Aligned sa := by
  show _ % 8 = 0; omega

theorem cfg_lookups {x : BS} {r cn buf bc cptr slot cp0 cp1 cp2 sa0 sa1 sa2 : U64} {info : msginfo.MessageInfo}
    (hr : capA bst x (slotIdx r 0#u64) = .CNode cn 13#u64 51#u64 0#u64) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) (hcn0 : 0 < cn.val)
    (hX0 : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr) (hc : cptr.val < 8192) (hs : slot.val = cn.val + 32 * cptr.val)
    (h3 : info.extra_caps = 3#u64) (hbuf : buf ≠ 0#u64) (hbc : msg.BUF_CAPS = ok bc)
    (g0 : msg.buf_get bst x buf (wa bc 0#u64) = ok cp0) (g1 : msg.buf_get bst x buf (wa bc 1#u64) = ok cp1)
    (g2 : msg.buf_get bst x buf (wa bc 2#u64) = ok cp2)
    (c0 : cp0.val < 8192) (c1 : cp1.val < 8192) (c2 : cp2.val < 8192)
    (s0 : sa0.val = cn.val + 32 * cp0.val) (s1 : sa1.val = cn.val + 32 * cp1.val) (s2 : sa2.val = cn.val + 32 * cp2.val) :
    cspace.lookup_slot bst x r cptr = ok (.Ok { slot := slot, bits_left := 0#u64 }) ∧
    (∃ ex : Aeneas.Std.Array obj.Slot 3#usize,
      ipc.lookup_extra_caps bst x r buf info = ok (.Ok ex) ∧ ex.val = [sa0, sa1, sa2]) ∧
    sa0 ≠ 0#u64 ∧ sa1 ≠ 0#u64 ∧ sa2 ≠ 0#u64 := by
  have ne : ∀ a : U64, ∀ k : Nat, a.val = cn.val + 32 * k → a ≠ 0#u64 := fun a k h e => by
    have := congrArg UScalar.val e; simp at this; omega
  exact ⟨rc_lookupSlot hr hcn hc hs,
    rc_extra3 bst x h3 hbuf hbc g0 g1 g2 (rc_lookupSlot hr hcn c0 s0) (rc_lookupSlot hr hcn c1 s1) (rc_lookupSlot hr hcn c2 s2),
    ne _ _ s0, ne _ _ s1, ne _ _ s2⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem msg_info_cfg (s : S) (r : U64) (h : L.mem s (regWA r layout.reg.X1) = 20867#u64) :
    msg.msg_info st s r = ok { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 } := by
  have e : obj.Tcb.reg st r s layout.reg.MSG_INFO = ok 20867#u64 := by
    rw [← h]; unfold obj.Tcb.reg regWA layout.reg.MSG_INFO
    simp only [lift, bind_ok, L.read_eq]
  unfold msg.msg_info
  rw [e, bind_ok]
  have h1 : (20867#u64 >>> 12#i32 : Result U64) = ok 5#u64 := rfl
  have h2 : (20867#u64 >>> 9#i32 : Result U64) = ok 40#u64 := rfl
  have h3 : lift (40#u64 &&& 7#u64) = ok 0#u64 := rfl
  have h4 : (20867#u64 >>> 7#i32 : Result U64) = ok 163#u64 := rfl
  have h5 : lift (163#u64 &&& 3#u64) = ok 3#u64 := rfl
  have h6 : lift (20867#u64 &&& 127#u64) = ok 3#u64 := rfl
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  simp only [h1, h2, h3, h4, h5, h6, bind_ok]
  rw [if_neg (by simp)]

theorem syscall_arg_zero (s : S) (r buf : U64) (h2 : L.mem s (regWA r layout.reg.X2) = 0#u64)
    (h3 : L.mem s (regWA r layout.reg.X3) = 0#u64) (h4 : L.mem s (regWA r layout.reg.X4) = 0#u64) :
    msg.syscall_arg st s r buf 0#u64 = ok 0#u64 ∧ msg.syscall_arg st s r buf 1#u64 = ok 0#u64 ∧
      msg.syscall_arg st s r buf 2#u64 = ok 0#u64 := by
  have g : ∀ i k : U64, i < msg.N_MSG_REGISTERS → msg.msg_register i = ok k → L.mem s (regWA r k) = 0#u64 →
      msg.syscall_arg st s r buf i = ok 0#u64 := fun i k hi hk h => by
    unfold msg.syscall_arg
    rw [if_pos hi, hk, bind_ok, ← h]
    unfold obj.Tcb.reg regWA
    simp only [lift, bind_ok, L.read_eq]
  exact ⟨g 0#u64 layout.reg.X2 (by simp [msg.N_MSG_REGISTERS]) (by simp [msg.msg_register]) h2,
    g 1#u64 layout.reg.X3 (by simp [msg.N_MSG_REGISTERS]) (by simp [msg.msg_register]) h3,
    by rw [msg.syscall_arg.two, h4]⟩

theorem cfg_align {s x : S} {r t rsc cn sa0 sa1 w0 w1 : U64} (M : MainDisj st x r t rsc cn)
    (hn0 : (nxA st s sa0).val = r.val)
    (hn1 : (nxA st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    Aligned (slotIdx t layout.tcb.SLOT_CTABLE) ∧ Aligned (slotIdx t layout.tcb.SLOT_VTABLE) ∧
      Aligned (slotIdx t layout.tcb.SLOT_BUFFER) ∧ Aligned (wa t 3512#u64) ∧ Aligned (nxA st s sa0) ∧
      Aligned (nxA st (insSl st s (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1) := by
  have a := M.tt.align
  have b := M.tr.align
  have d1 := vD1 M
  have d2 := vD2 M
  have d3 := vD3 M
  have v := vT3512 M.tt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (show _ % 8 = 0; omega)

end

end Fl4ProofsA64.P3
