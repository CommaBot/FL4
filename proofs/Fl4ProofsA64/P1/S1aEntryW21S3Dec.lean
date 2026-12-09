/-
P1 (aarch64, A64-P1 Wave-21 slot 3, part 2): **the `TCBSetTLSBase` message of the root thread and `SnDecG2` at its state** (prefix `w21d_`).

`WitMsg.tls` is the message of a `NBSend` on the root CSpace's slot 1 (the root TCB's own `Thread` cap, `BootW1.fixC 1`): `x0 = 1` (the CPtr), `x1 = 65537`
(label `TCBSetTLSBase` = 16, no unwrapped caps, **no extra cap**, length 1), `x2 = 0` (the new TLS base). At `S2t = witSc WitMsg.tls r now mt sl uw`:
* the read chain: **`tls_msgInfo`**, **`tls_capWord`** (the `CAP` register reads 1), **`tls_slot1`** (`lookup_slot` is root slot 1), **`tls_cap1`** (it holds `Thread RT`),
  **`tls_extra`** (`lookup_extra_caps` is `NO_EXTRA_CAPS`; the loop is empty). `wit_ipcBuffer` / `wit_lookupSlot` (P3, generic in `c0`) are reused.
* **`tls_decPre`**, **`tls_sysPlace`**: the Rule-R generic `s2c_decPre` / `s2c_sysPlace` (`S1aEntryW20S2Dec`) at `Thread RT`, `NO_EXTRA_CAPS`, slot 1.
* **`tls_snDecG2`**: `SnDecG2` at `S2t`, `cptr = 1`.
No [W] hypothesis on the IPC-buffer words (no extra cap, no rights word). No premise. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aEntryW20S2Pre
import Fl4ProofsA64.P1.S1aCGEV2
import Fl4ProofsA64.P3.A64WitTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

/-- **The `TCBSetTLSBase` message** (module docstring). -/
abbrev WitMsg.tls : WitMsg :=
  { x0 := 1#u64, x1 := 65537#u64, x2 := 0#u64, x3 := 0#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2t" => witSc WitMsg.tls r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

theorem sl1v : (SL1).val = RRb + 32 := bwv_val (by omega)

theorem sl1_mem : SL1 ∈ w1OS KB IB 1 := Or.inr ⟨1, by norm_num, sl1v⟩

/-- **`msg_info`**: label `TCBSetTLSBase`, no extra cap, length 1. -/
theorem tls_msgInfo : msg.msg_info bst S2t RT =
    ok { label := 16#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.tls (256 + 8 * (1#u64 : U64).val) = 65537#u64 := by simp [witRtW, WitMsg.tls]
  have s12 : (65537#u64 : U64) >>> 12#i32 = ok 16#u64 := by rfl
  have s9 : (65537#u64 : U64) >>> 9#i32 = ok 128#u64 := by rfl
  have s7 : (65537#u64 : U64) >>> 7#i32 = ok 512#u64 := by rfl
  have m1 : (128#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (512#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m3 : (65537#u64 : U64) &&& 127#u64 = 1#u64 := by rfl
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

/-- **The `CAP` register reads 1.** -/
theorem tls_capWord : bL.mem S2t (regWA RT layout.reg.CAP) = 1#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := regW2 (c0 := WitMsg.tls) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW, WitMsg.tls])

theorem tls_slot1 : cspace.lookup_slot bst S2t RT 1#u64 = ok (.Ok { slot := SL1, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1#u64) (by simp) (slot := SL1) (by rw [sl1v]; simp)

/-- **Root slot 1 holds the root TCB's `Thread` cap.** -/
theorem tls_cap1 : capA bst S2t SL1 = .Thread (bwv RTb) := by
  rw [capS2_rs (i := 1) (by omega) sl1v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

/-- **`lookup_extra_caps` is `NO_EXTRA_CAPS`** (no extra cap: the loop is empty). -/
theorem tls_extra : ipc.lookup_extra_caps bst S2t RT (bwv IPb)
    { label := 16#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have b0 : ipc.lookup_extra_caps_loop.body bst S2t RT (bwv IPb) 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]

theorem noExtra_zero {x : U64} (hx : x ∈ ipc.NO_EXTRA_CAPS.val) : x = 0#u64 := by
  have e : ipc.NO_EXTRA_CAPS.val = [0#u64, 0#u64, 0#u64] := by
    first
    | rfl
    | (unfold ipc.NO_EXTRA_CAPS Aeneas.Std.Array.make; rfl)
    | simp [ipc.NO_EXTRA_CAPS, Aeneas.Std.Array.make]
  rw [e] at hx
  simpa using hx

/-- **The `Thread RT` cap is typed.** -/
theorem capOK_th {s : BS} : CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s (.Thread (bwv RTb)) := by
  unfold CapOK CapTyped
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> first | contradiction | (rename_i h; cases h; exact rtMem1)

/-- **`DecPre` at `S2t`** for the `Thread RT` cap and no extra caps. -/
theorem tls_decPre : DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits w1U (H1).scs S2t (.Thread (bwv RTb)) ipc.NO_EXTRA_CAPS :=
  s2c_decPre (c0 := WitMsg.tls) capOK_th (fun _ _ x hx hne => absurd (noExtra_zero hx) hne)

/-- **`SysPlace` at `S2t`** for no extra caps and root slot 1. -/
theorem tls_sysPlace :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) S2t ipc.NO_EXTRA_CAPS SL1 :=
  s2c_sysPlace (c0 := WitMsg.tls) (fun x hx hne => absurd (noExtra_zero hx) hne) sl1_mem
    (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v)

/-- **`SnDecG2` at the `TCBSetTLSBase` state** (module docstring). -/
theorem tls_snDecG2 : SnDecG2 bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (H1).scs S2t 1#u64 := by
  intro r1 cap buf info e hl hc hm hb he
  rw [curW2] at hl hm hb he
  rw [tls_slot1] at hl
  have e1 := ok_inj_ff hl
  injection e1 with e1
  subst e1
  change obj.Slot.cap bst SL1 S2t = ok cap at hc
  rw [capA_eq, tls_cap1] at hc
  have e2 := ok_inj_ff hc
  subst e2
  have eI := ok_inj_ff (hm.symm.trans tls_msgInfo)
  have eB := ok_inj_ff (hb.symm.trans wit_ipcBuffer)
  subst eI eB
  have eE := ok_inj_ff (he.symm.trans tls_extra)
  injection eE with eE
  subst eE
  exact ⟨Or.inl (Or.inr (Or.inr (Or.inr ⟨_, rfl, Or.inl (by simp [fl4_abi.label.TCBSetTLSBase])⟩))), tls_decPre, tls_sysPlace⟩

end

end Fl4ProofsA64.P3.Wit
