/-
P3 (aarch64, A64-P5 line wit, S2a): **the UntypedRetype message at the witness, and FL4's prefix lookups of it.**

The root thread invokes its RAM Untyped (root CNode slot `53`, `Untyped UTb 20 0 false`) with `UntypedRetype`: an Endpoint
(`new_type = 2`, `size_bits = 0`), the destination being the root CNode itself (`node_depth = 0`, so the extra cap's own
CNode), `node_offset = 1000` (an empty slot), `node_window = 1`.

* `WitMsg.retype`: `x0 = 53` (the CAP cptr), `x1 = 4230` (label `1` = `UntypedRetype`, no unwrapped caps, one extra cap,
  length 6), `x2`-`x5` = `MR0`-`MR3` = `2, 0, 0, 0` (type, size, node index, node depth).
* `UtUw`: the IPC-buffer words: word 122 (the extra cap's cptr) is `2` (root CNode slot 2, the root CNode cap), word 5
  (`MR4`, the node offset) is `1000`, word 6 (`MR5`, the node window) is `1`.
* `wit_msgInfoU`, `wit_extraCapsU`, `wit_slotU`, `wit_capU`: `msg_info`, `lookup_extra_caps` and the CSpace walk of cptr `53`.
* `wit_prefixU`: any successful prefix lookups are these.

Named premise: the three IPC-buffer words (`UtUw`). New module.
-/
import Fl4ProofsA64.P3.A64WitReadA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-- **The Retype message of the Untyped witness for the object type `nt` and size `us`** (Wave 36: parameterised; module docstring). -/
abbrev WitMsg.retypeN (nt us : U64) : WitMsg := ⟨53#u64, 4230#u64, nt, us, 0#u64, 0#u64, 0#u64⟩

/-- **The Retype message of the Untyped witness** (an Endpoint of size `0`; module docstring). -/
abbrev WitMsg.retype : WitMsg := WitMsg.retypeN 2#u64 0#u64

/-- The Untyped witness's store, for the object type `nt` and size `us`. -/
abbrev witSuN (nt us r now mt sl : U64) (uw : U64 → U64) : BS := witSc (WitMsg.retypeN nt us) r now mt sl uw

/-- The Untyped witness's store. -/
abbrev witSu (r now mt sl : U64) (uw : U64 → U64) : BS := witSuN 2#u64 0#u64 r now mt sl uw

/-- The Untyped witness's spec state, for the object type `nt` and size `us`. -/
abbrev witSAuN (nt us now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  witSAc (WitMsg.retypeN nt us) now mt sl uw

/-- The Untyped witness's spec state. -/
abbrev witSAu (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit := witSAuN 2#u64 0#u64 now mt sl uw

/-- The three IPC-buffer words of the Retype message. -/
structure UtUw (uw : U64 → U64) : Prop where
  cap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64
  off : ∀ b : U64, b.val = IPb + 40 → uw b = 1000#u64
  win : ∀ b : U64, b.val = IPb + 48 → uw b = 1#u64

/-- Such user words exist. -/
theorem utUw_ex : ∃ uw, UtUw uw :=
  ⟨fun b => if b.val = IPb + 976 then 2#u64 else if b.val = IPb + 40 then 1000#u64 else 1#u64,
    ⟨fun _ h => if_pos h, fun _ h => by rw [if_neg (by omega), if_pos h],
      fun _ h => by rw [if_neg (by omega), if_neg (by omega)]⟩⟩

variable {mn mu r now mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN mn mu r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- **`msg_info`**: label `UntypedRetype`, one extra cap, length 6. -/
theorem wit_msgInfoU : msg.msg_info bst SU RT =
    ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW (WitMsg.retypeN mn mu) (256 + 8 * (1#u64 : U64).val) = 4230#u64 := by simp [witRtW, WitMsg.retypeN]
  have s12 : (4230#u64 : U64) >>> 12#i32 = ok 1#u64 := by rfl
  have s9 : (4230#u64 : U64) >>> 9#i32 = ok 8#u64 := by rfl
  have s7 : (4230#u64 : U64) >>> 7#i32 = ok 33#u64 := by rfl
  have m1 : (8#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (33#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (4230#u64 : U64) &&& 127#u64 = 6#u64 := by rfl
  have le : ¬ (6#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 (c0 := WitMsg.retypeN mn mu) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 1#u64 (by simp),
    bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- The extra cap: root CNode slot 2. -/
theorem wit_extraCapsU (U : UtUw uw) : ipc.lookup_extra_caps bst SU RT (bwv IPb)
    { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } = ok (.Ok witExtra) :=
  wit_extraCapsG (c0 := WitMsg.retypeN mn mu) U.cap0

/-- **The CSpace walk of cptr `53`** is root CNode slot 53. -/
theorem wit_slotU : cspace.lookup_slot bst SU RT 53#u64 = ok (.Ok { slot := SLU, bits_left := 0#u64 }) :=
  wit_lookupSlot (c0 := WitMsg.retypeN mn mu) (cptr := 53#u64) (by simp) (slot := SLU)
    (by rw [bwv_val (by omega)]; simp)

/-- **The invoked cap**: the RAM Untyped, free index `0`. -/
theorem wit_capU : capA bst SU SLU = .Untyped (bwv UTb) 20#u64 0#u64 false := by
  rw [capS2_rs (c0 := WitMsg.retypeN mn mu) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (i := 53) (by norm_num)
    (by rw [bwv_val (by omega)])]
  rfl

theorem wit_capWordU : bL.mem SU (regWA RT layout.reg.CAP) = 53#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := regW2 (c0 := WitMsg.retypeN mn mu) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW, WitMsg.retypeN])

/-- The message info the Untyped witness reads. -/
def witInfoU : msginfo.MessageInfo :=
  { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 }

/-- The run's prefix, from any successful lookups: they are the Untyped witness's. -/
theorem wit_prefixU (U : UtUw uw) {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (h1 : msg.msg_info bst SU (bL.curW SU) = ok info)
    (h2 : msg.lookup_ipc_buffer bst SU false (bL.curW SU) = ok buf)
    (h3 : cspace.lookup_slot bst SU (bL.curW SU) (bL.mem SU (regWA (bL.curW SU) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst SU (bL.curW SU) buf info = ok (.Ok e)) :
    info = witInfoU ∧ buf = bwv IPb ∧ r1 = { slot := SLU, bits_left := 0#u64 } ∧ e = witExtra := by
  rw [curW2] at h1 h2 h3 h4
  rw [wit_msgInfoU] at h1
  rw [wit_ipcBuffer (c0 := WitMsg.retypeN mn mu)] at h2
  rw [wit_capWordU, wit_slotU] at h3
  have e1 := ok_inj_ff h1
  have e2 := ok_inj_ff h2
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e2
  rw [wit_extraCapsU U] at h4
  have e4 := ok_inj_ff h4
  injection e4 with e4
  exact ⟨rfl, rfl, e3.symm, e4.symm⟩

end

end Fl4ProofsA64.P3.Wit
