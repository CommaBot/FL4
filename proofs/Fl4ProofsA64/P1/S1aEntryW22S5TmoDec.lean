/-
P1 (aarch64, A64-P1 Wave-22 slot 5, part 1): **the `TCBSetTimeoutEndpoint` message of the root thread and `SnDecI` at its state** (prefix `tmw_`).

This is the **Null-handler path** of `decode_set_timeout_endpoint`: the one extra cap is an **empty** root CNode slot (slot 1000, cap `Null`), which
`valid_fault_handler` accepts; it is not the endpoint path (the root CNode holds no endpoint cap).

`WitMsg.tmo` is the message of a `NBSend` on the root CSpace's slot 1 (the root TCB's own `Thread` cap): `x0 = 1` (the CPtr), `x1 = 36992`
(label `TCBSetTimeoutEndpoint` = 9, no unwrapped caps, one extra cap, length 0). The extra cap's CPtr is IPC-buffer word 122, which the user words
`uw` give as 1000 (`WitUwT`, inhabited by `witUwT_ex`). At `S2t = witSc WitMsg.tmo r now mt sl uw`:
* the read chain: **`tmw_msgInfo`**, **`tmw_capWord`** (the `CAP` register reads 1), **`tmw_slot1`**, **`tmw_cap1`** (`Thread RT`), **`tmw_slotN`** /
  **`tmw_capN`** (root slot 1000 is `Null`), **`tmw_extra`** (`lookup_extra_caps` is `tmwExtra = [slot 1000, 0, 0]`);
* **`tmw_hth`**: the root TCB's timeout-handler slot is `Null` (`cap_rt`), so S1aCArmIW's `NullOrEp` gate is **proved**, not assumed;
* **`tmw_decPre`**, **`tmw_sysPlace`**: the Rule-R generic `s2c_decPre` / `s2c_sysPlace` (`S1aEntryW20S2Dec`) at `Thread RT`, `tmwExtra`, slot 1;
* **`tmw_snDecI`**: S1aCArmIW's `SnDecI` at `S2t`, `cptr = 1`.

Witness-parameter condition (not a premise of a closed theorem): `WitUwT uw` (IPC-buffer word 122 is 1000), as W20's `WitUw`; `witUwT_ex`
inhabits it. No [J]/[S]/[P]/[W] premise. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S3Dec
import Fl4ProofsA64.P1.S1aCArmIW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The `TCBSetTimeoutEndpoint` message** (module docstring). -/
abbrev WitMsg.tmo : WitMsg :=
  { x0 := 1#u64, x1 := 36992#u64, x2 := 0#u64, x3 := 0#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

/-- The IPC-buffer word of the message: word 122 (the extra cap's CPtr) is 1000, an empty root CNode slot. -/
structure WitUwT (uw : U64 → U64) : Prop where
  cap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 1000#u64

/-- Such user words exist. -/
theorem witUwT_ex : ∃ uw, WitUwT uw := ⟨fun _ => 1000#u64, ⟨fun _ _ => rfl⟩⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2t" => witSc WitMsg.tmo r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))
local notation "SLN" => (bwv (RRb + 32000))

/-- The message info of `WitMsg.tmo`. -/
abbrev tmwInfo : msginfo.MessageInfo := { label := 9#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 0#u64 }

/-- **`msg_info`**: label `TCBSetTimeoutEndpoint`, one extra cap, length 0. -/
theorem tmw_msgInfo : msg.msg_info bst S2t RT = ok tmwInfo := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.tmo (256 + 8 * (1#u64 : U64).val) = 36992#u64 := by simp [witRtW, WitMsg.tmo]
  have s12 : (36992#u64 : U64) >>> 12#i32 = ok 9#u64 := by rfl
  have s9 : (36992#u64 : U64) >>> 9#i32 = ok 72#u64 := by rfl
  have s7 : (36992#u64 : U64) >>> 7#i32 = ok 289#u64 := by rfl
  have m1 : (72#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (289#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (36992#u64 : U64) &&& 127#u64 = 0#u64 := by rfl
  have le : ¬ (0#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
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
theorem tmw_capWord : bL.mem S2t (regWA RT layout.reg.CAP) = 1#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := regW2 (c0 := WitMsg.tmo) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW, WitMsg.tmo])

theorem tmw_slot1 : cspace.lookup_slot bst S2t RT 1#u64 = ok (.Ok { slot := SL1, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1#u64) (by simp) (slot := SL1) (by rw [sl1v]; simp)

/-- **Root slot 1 holds the root TCB's `Thread` cap.** -/
theorem tmw_cap1 : capA bst S2t SL1 = .Thread (bwv RTb) := by
  rw [capS2_rs (i := 1) (by omega) sl1v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem slNv : (SLN).val = RRb + 32 * 1000 := bwv_val (by omega)

theorem slN_mem : SLN ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, slNv⟩

theorem tmw_slotN : cspace.lookup_slot bst S2t RT 1000#u64 = ok (.Ok { slot := SLN, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1000#u64) (by simp) (slot := SLN) (by rw [slNv]; simp)

/-- **Root slot 1000 is empty.** -/
theorem tmw_capN : capA bst S2t SLN = .Null := by
  rw [capS2_rs (i := 1000) (by omega) slNv]
  unfold capOf
  rw [slotC_hi (by omega), tailC_big (by omega)]

/-- **The root TCB's timeout-handler slot is `Null`** at `S2t` (`cap_rt`). -/
theorem tmw_thNull : capA bst S2t (slotIdx RT layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null := by
  have e : layout.tcb.SLOT_TIMEOUT_HANDLER = 4#u64 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  rw [e, capS2_ts (by simp), cap_rt lay1 (by simp)]
  simp

/-- **S1aCArmIW's `NullOrEp` gate, proved at `S2t`.** -/
theorem tmw_hth : NullOrEp (H1) (capA bst S2t (slotIdx RT layout.tcb.SLOT_TIMEOUT_HANDLER)) := Or.inl tmw_thNull

/-- The extra caps: root CNode slot 1000 (empty). -/
def tmwExtra : Aeneas.Std.Array obj.Slot 3#usize := Array.make 3#usize [bwv (RRb + 32000), 0#u64, 0#u64]

/-- **`lookup_extra_caps` is `tmwExtra`** (the CPtr 1000 from IPC-buffer word 122). -/
theorem tmw_extra (U : WitUwT uw) : ipc.lookup_extra_caps bst S2t RT (bwv IPb) tmwInfo = ok (.Ok tmwExtra) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have bc : msg.BUF_CAPS = ok 122#u64 := by
    have a : (1#u64 : U64) + 120#u64 = ok 121#u64 := by rfl
    have b : (121#u64 : U64) + 1#u64 = ok 122#u64 := by rfl
    have m : msg.MSG_MAX_LENGTH = 120#u64 := by simp [msg.MSG_MAX_LENGTH]
    unfold msg.BUF_CAPS msg.BUF_USER_DATA
    rw [m, a, bind_ok, b]
  have g : msg.buf_get bst S2t (bwv IPb) 122#u64 = ok 1000#u64 := by
    have v : (bwv (IPb + 976)).val = IPb + 976 := bwv_val (by omega)
    rw [bufGet (k := 122#u64) (b := bwv (IPb + 976)) (by simp) (by rw [v]; simp), U.cap0 _ v]
  have b0 : ipc.lookup_extra_caps_loop.body bst S2t RT (bwv IPb) 1#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.cont (tmwExtra, 1#u64)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by simp), if_pos (by simp), bc, bind_ok]
    simp only [lift, bind_ok]
    have u : ipc.NO_EXTRA_CAPS.update (UScalar.cast .Usize 0#u64) SLN = ok tmwExtra := by
      have c : UScalar.cast .Usize 0#u64 = 0#usize := by
        apply UScalar.eq_of_val_eq; simp
      rw [c]
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec ipc.NO_EXTRA_CAPS 0#usize SLN (by simp))
      rw [hz, hv]
      refine congrArg ok ?_
      first
        | (apply Subtype.eq; rfl)
        | (unfold ipc.NO_EXTRA_CAPS tmwExtra Aeneas.Std.Array.make Aeneas.Std.Array.set; rfl)
        | (simp [ipc.NO_EXTRA_CAPS, tmwExtra, Aeneas.Std.Array.make, Aeneas.Std.Array.set]; done)
    have q : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
    rw [show core.num.U64.wrapping_add 122#u64 0#u64 = 122#u64 from rfl, g, bind_ok, tmw_slotN, bind_ok]
    simp only []
    rw [u, bind_ok, q, bind_ok]
  have b1 : ipc.lookup_extra_caps_loop.body bst S2t RT (bwv IPb) 1#u64 tmwExtra 1#u64 =
      ok (ControlFlow.done (.Ok tmwExtra)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]
  rw [loop.eq_def]
  simp only [b1, bind_ok]

theorem tmwExtra_mem {x : U64} (hx : x ∈ tmwExtra.val) : x = SLN ∨ x = 0#u64 := by
  change x ∈ ([SLN, 0#u64, 0#u64] : List U64) at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h

/-- **The `Null` cap is typed.** -/
theorem capOK_null {s : BS} : CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s .Null := by
  unfold CapOK CapTyped
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction

/-- A root CNode slot word is not a current-core node word (at `S2t`). -/
theorem tmw_notNode {x : U64} (hx : RRb ≤ x.val ∧ x.val < RRb + 688256) : ¬ NodeW bst S2t x := by
  rintro ⟨o, ho, -, -, e⟩
  rw [cpu2, nodeAt21] at e
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := o) (by simp) ho
  rw [← e] at v
  simp at v
  omega

/-- **The extra cap's `CapOK`, also after writes of the current core's node words** (slot 1000 stays `Null`). -/
theorem tmw_extraOK : ∀ s', WritesIn bst S2t s' (NodeW bst S2t) → ∀ x ∈ tmwExtra.val, x ≠ 0#u64 →
    obj.Slot.cap bst x s' ⦃ c => CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s' c ⦄ := by
  intro s' hw x hx hne
  rcases tmwExtra_mem hx with h | h
  · subst h
    rw [capA_eq]
    refine (WP.spec_ok _).2 ?_
    have h8 : (wa SLN 8#u64).val = RRb + 32000 + 8 := by rw [wa_valm, bwv_val (by omega)]; simp
    have v : (bwv (RRb + 32000)).val = RRb + 32000 := bwv_val (by omega)
    have e0 : bL.mem s' SLN = bL.mem S2t SLN :=
      hw.2.2 _ (by unfold Aligned; omega) (tmw_notNode ⟨by omega, by omega⟩)
    have e8 : bL.mem s' (wa SLN 8#u64) = bL.mem S2t (wa SLN 8#u64) :=
      hw.2.2 _ (by unfold Aligned; omega) (tmw_notNode ⟨by omega, by omega⟩)
    have c : capA bst s' SLN = .Null := by
      rw [← tmw_capN (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)]
      unfold capA
      rw [e0, e8]
    rw [c]
    exact capOK_null
  · exact absurd h hne

/-- **`DecPre` at `S2t`** for the `Thread RT` cap and `tmwExtra`. -/
theorem tmw_decPre : DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits w1U (H1).scs S2t (.Thread (bwv RTb)) tmwExtra :=
  s2c_decPre (c0 := WitMsg.tmo) capOK_th tmw_extraOK

/-- **`SysPlace` at `S2t`** for `tmwExtra` and root slot 1. -/
theorem tmw_sysPlace :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) S2t tmwExtra SL1 :=
  s2c_sysPlace (c0 := WitMsg.tmo)
    (fun x hx hne => (tmwExtra_mem hx).elim (fun h => h ▸ slN_mem) (fun h => absurd h hne))
    sl1_mem (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v)

/-- **`SnDecI` at the `TCBSetTimeoutEndpoint` state** (module docstring). -/
theorem tmw_snDecI (U : WitUwT uw) : SnDecI bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (H1).scs S2t 1#u64 := by
  intro r1 cap buf info e hl hc hm hb he
  rw [curW2] at hl hm hb he
  rw [tmw_slot1] at hl
  have e1 := ok_inj_ff hl
  injection e1 with e1
  subst e1
  change obj.Slot.cap bst SL1 S2t = ok cap at hc
  rw [capA_eq, tmw_cap1] at hc
  have e2 := ok_inj_ff hc
  subst e2
  have eI := ok_inj_ff (hm.symm.trans tmw_msgInfo)
  have eB := ok_inj_ff (hb.symm.trans wit_ipcBuffer)
  subst eI eB
  have eE := ok_inj_ff (he.symm.trans (tmw_extra U))
  injection eE with eE
  subst eE
  refine ⟨Or.inr ⟨_, rfl, by simp [fl4_abi.label.TCBSetTimeoutEndpoint]⟩, tmw_decPre, tmw_sysPlace, ?_⟩
  intro t ht _
  injection ht with ht
  subst ht
  exact tmw_hth

end

end Fl4ProofsA64.P3.Wit
