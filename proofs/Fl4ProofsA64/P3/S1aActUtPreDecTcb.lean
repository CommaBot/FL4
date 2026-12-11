import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aActUtPreFi
import Fl4ProofsA64.P3.S1aActUtScFacts
import Fl4ProofsA64.P3.S1aCfgDec

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the decode of the Retype of a Thread succeeds, from the words** (`untyped.decode.tcbOk`).

At the state `P = rcPre s c` (the `RunCtx` state after the entry prefix) with the message and target facts `TcbMsg P c cn ib UT nfi` / `TcbTgt P cn UT nfi t`: the decode of `UntypedRetype` (length `6`, buffer `ib`, source slot `cn + 32·53` holding `Untyped UT 20 nfi false`, first extra cap the root CNode slot `cn + 32·2`)
returns `Ok`, ending in the retype's state `q`: `set_thread_state P c TS_RESTART = ok s2` and `untyped.retype … s2 … slot53 false t 1 0 cn 1001 1 false = ok (Ok (), q, a')`. Built on `untyped.decode.okNR` (`S1aActUtPreOk`): the six arguments are `X2..X5 = 1, 0, 0, 0` and buffer words `5, 6 = 1001, 1`,
`retype_size 1 0 = 12`, `retype_dest` from `retype_dest_okCn` (`S1aActUtScFacts`: radix 13, offset 1001, window 1), `ensure_empty_slots` of the one slot `1001` (`TcbTgt.dest`), `ensure_no_children = Err` (`TcbTgt.child`), the free-space shifts (`sb = 20`), `align_up` (`TcbTgt.align`).
Premises: hypotheses only (`hfi : nfi ≤ 2^20`, the Untyped's free index; `hroom : UT + nfi + 4096 ≤ 2^64`, so that `align_up (UT + nfi) 12` does not wrap: both hold of a valid Untyped at a kernel-window address). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `syscall_arg` of word `5` reads the buffer word `6`. -/
theorem rc_syscallArg_buf5 {s : S} {c buf : U64} (hb : buf ≠ 0#u64) :
    msg.syscall_arg st s c buf 5#u64 = ok (L.mem s (bufWA buf 6#u64)) := by
  unfold msg.syscall_arg
  have : ¬ (5#u64 : U64) < msg.N_MSG_REGISTERS := by
    rw [UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]
  rw [if_neg this, if_pos (by simpa using hb)]
  simp only [lift, bind_ok]
  rw [buf_get_eqA]
  rfl

/-- The loop of `ensure_empty_slots` answers `Ok` when every slot from `i` to `hi` is null. -/
theorem untyped.ensure_empty_slots_loop.ok (s : S) (cnode hi : U64) (i : U64)
    (hn : ∀ k : U64, i.val ≤ k.val → k.val < hi.val → capA st s (slotIdx cnode k) = .Null) :
    untyped.ensure_empty_slots_loop st s cnode hi (.Ok ()) i ⦃ r' => r' = .Ok () ⦄ := by
  unfold untyped.ensure_empty_slots_loop
  apply loop.spec_decr_nat (measure := fun x : core.result.Result Unit error.Exc × U64 => hi.val - x.2.val)
    (inv := fun x : core.result.Result Unit error.Exc × U64 => x.1 = .Ok () ∧
      ∀ k : U64, x.2.val ≤ k.val → k.val < hi.val → capA st s (slotIdx cnode k) = .Null)
  · rintro ⟨r1, i1⟩ ⟨w1, w2⟩
    dsimp only at w1 w2 ⊢
    unfold untyped.ensure_empty_slots_loop.body
    by_cases hlt : i1 < hi
    · rw [if_pos hlt]
      have hlt' : i1.val < hi.val := hlt
      subst w1
      simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte]
      refine WP.spec_bind (slot_index_in cnode i1) fun e he => ?_
      subst he
      unfold cdt.ensure_empty_slot
      rw [capA_eq, bind_ok]
      have hn1 := w2 i1 (le_refl _) hlt'
      rw [hn1, is_null_t, bind_ok, if_pos rfl, bind_ok]
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = i1.val + 1 := by scalar_tac
      try rw [WP.spec_ok]
      first
        | exact ⟨⟨rfl, fun k hk1 hk2 => w2 k (by omega) hk2⟩, by omega⟩
        | exact ⟨fun k hk1 hk2 => w2 k (by omega) hk2, by omega⟩
    · rw [if_neg hlt, WP.spec_ok]
      exact w1
  · exact ⟨rfl, hn⟩

/-- `ensure_empty_slots` of the one slot `off` (a null slot) answers `Ok`. -/
theorem untyped.ensure_empty_slots.ok_one (s : S) (cnode off : U64) (hoff : off.val + 1 < 2 ^ 64)
    (hn : capA st s (slotIdx cnode off) = .Null) :
    untyped.ensure_empty_slots st s cnode off (wa off 1#u64) = ok (core.result.Result.Ok ()) := by
  have hv : (wa off 1#u64).val = off.val + 1 := by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have h := untyped.ensure_empty_slots_loop.ok (st := st) s cnode (wa off 1#u64) off (fun k hk1 hk2 => by
    have : k = off := UScalar.eq_of_val_eq (by omega)
    rw [this]; exact hn)
  obtain ⟨r, hr, e⟩ := spec_exists_u h
  unfold untyped.ensure_empty_slots
  rw [hr, e]

end

/-- **The decode of the Retype of a Thread succeeds** (module docstring). -/
theorem untyped.decode.tcbOk {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {T : Set U64} {s : BS} (a : A)
    {c sc cn ib UT nfi t : U64} (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s c) c cn ib UT nfi) (G : TcbTgt (rcPre s c) cn UT nfi t)
    (hfi : nfi.val ≤ 2 ^ 20) (hroom : UT.val + nfi.val + 4096 ≤ 2 ^ 64) :
    ∃ (s2 q : BS) (a' : A), sched.set_thread_state bst (rcPre s c) c sched.TS_RESTART = ok s2 ∧
      untyped.retype bst ar s2 a (tcbSrc cn) false t 1#u64 0#u64 cn 1001#u64 1#u64 false = ok (core.result.Result.Ok (), q, a') ∧
      untyped.decode bst ar (rcPre s c) a fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn) (.Untyped UT 20#u64 nfi false) ib
        (rcExtra (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64))) = ok (core.result.Result.Ok (), q, a') := by
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  have m2 : (core.num.U64.wrapping_mul 2#u64 32#u64).val = 64 := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]
  have hsa : (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64)).val = cn.val + 64 := by
    rw [core.num.U64.wrapping_add_val_eq, m2]; simp [U64.size_def, U64.numBits]; omega
  have hsa0 : wa cn (core.num.U64.wrapping_mul 2#u64 32#u64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [hsa] at this; simp at this
  have hct : sched.cur_thread bst (rcPre s c) = ok c := by
    rw [cur_thread_ok]; exact congrArg ok R1.cur
  have hx : Array.index_usize (rcExtra (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64))) 0#usize =
      ok (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64)) := by unfold rcExtra; rfl
  -- the six arguments
  have ar0 : msg.msg_register 0#u64 = ok layout.reg.X2 := by simp [msg.msg_register]
  have ar1 : msg.msg_register 1#u64 = ok layout.reg.X3 := by simp [msg.msg_register]
  have ar2 : msg.msg_register 2#u64 = ok layout.reg.X4 := by simp [msg.msg_register]
  have ar3 : msg.msg_register 3#u64 = ok layout.reg.X5 := by simp [msg.msg_register]
  have a0 := rc_syscallArg_reg (st := bst) (s := rcPre s c) (c := c) (buf := ib) (i := 0#u64) (by simp) ar0
  have a1 := rc_syscallArg_reg (st := bst) (s := rcPre s c) (c := c) (buf := ib) (i := 1#u64) (by simp) ar1
  have a2 := rc_syscallArg_reg (st := bst) (s := rcPre s c) (c := c) (buf := ib) (i := 2#u64) (by simp) ar2
  have a3 := rc_syscallArg_reg (st := bst) (s := rcPre s c) (c := c) (buf := ib) (i := 3#u64) (by simp) ar3
  have a4 := rc_syscallArg_buf (st := bst) (s := rcPre s c) (c := c) M.ibne
  have a5 := rc_syscallArg_buf5 (st := bst) (s := rcPre s c) (c := c) M.ibne
  rw [M.x2] at a0
  rw [M.x3] at a1
  rw [M.x4] at a2
  rw [M.x5] at a3
  rw [M.w5] at a4
  rw [M.w6] at a5
  -- the object size, destination, empty slot, no children
  have ers : untyped.retype_size 1#u64 0#u64 = ok (core.result.Result.Ok 12#u64) := by
    unfold untyped.retype_size
    rw [if_neg (by simp [fl4_abi.consts.object.Count]), object_size_eqA 1#u64 0#u64 (by norm_num), bind_ok]
    dsimp only
    rw [if_neg (by simp)]
    simp_all [fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped, fl4_abi.consts.object.SchedContext,
      fl4_abi.consts.bits.MAX_UNTYPED, fl4_abi.consts.bits.MIN_UNTYPED, fl4_abi.consts.bits.MIN_SCHED_CONTEXT, zA,
      error.invalid_arg, error.range]
  have hcnd : obj.Slot.cap bst (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64)) (rcPre s c) =
      ok (.CNode cn 13#u64 51#u64 0#u64) := (capA_eq _ _).trans (congrArg ok M.capCN)
  have erd : untyped.retype_dest bst (rcPre s c) (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64)) 0#u64 0#u64 1001#u64 1#u64 =
      ok (core.result.Result.Ok cn) :=
    retype_dest_okCn hcnd (by decide) (by simp) (by simp) (by simp) (by simp)
  have ere : untyped.ensure_empty_slots bst (rcPre s c) cn 1001#u64 (wa 1001#u64 1#u64) = ok (core.result.Result.Ok ()) :=
    untyped.ensure_empty_slots.ok_one _ _ _ (by simp) G.dest
  obtain ⟨rn, hrn, -⟩ := spec_exists_u (Fl4ProofsA64.P0.cdt.ensure_no_children.p0 bst (rcPre s c) (tcbSrc cn) bstTotal)
  obtain ⟨e, ern⟩ : ∃ e, cdt.ensure_no_children bst (rcPre s c) (tcbSrc cn) = ok (core.result.Result.Err e) := by
    cases rn with
    | Ok v => exact absurd hrn (G.child v)
    | Err e => exact ⟨e, hrn⟩
  -- the free-space shifts
  obtain ⟨i2, e2, hi2⟩ := spec_exists_u (shl1_val (x := 20#u64) (by simp))
  have hi2' : i2.val = 2 ^ 20 := by rw [hi2]; rfl
  have hs3 : (core.num.U64.wrapping_sub i2 nfi).val = 2 ^ 20 - nfi.val := by
    rw [core.num.U64.wrapping_sub_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have h63 : (12#u64 &&& 63#u64 : U64) = 12#u64 := by rfl
  have e4 : (core.num.U64.wrapping_sub i2 nfi >>> (12#u64 &&& 63#u64) : Result U64) =
      ok ⟨(core.num.U64.wrapping_sub i2 nfi).bv >>> 12⟩ := by
    rw [h63]; exact Fl4ProofsA64.P1.CapRt.shr_u64_eq _ _ (by simp)
  have hi4 : (UScalar.mk ((core.num.U64.wrapping_sub i2 nfi).bv >>> 12) : U64).val = (2 ^ 20 - nfi.val) / 4096 := by
    show ((core.num.U64.wrapping_sub i2 nfi).bv >>> 12).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show (core.num.U64.wrapping_sub i2 nfi).val / 2 ^ 12 = _
    rw [hs3]
  -- t is at or above `UT + nfi`, hence the window fits
  have hy : (wa UT nfi).val = UT.val + nfi.val := by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have ht := G.align
  rw [align_up_eqA _ _ (by simp)] at ht
  have htv : t.val = ((wa UT nfi).val + 2 ^ 12 - 1) / 2 ^ 12 * 2 ^ 12 := by
    have := congrArg UScalar.val (okinj ht)
    rw [← this]
    show (Fl4SpecA64.alignUp (wa UT nfi).bv 12).toNat = _
    unfold Fl4SpecA64.alignUp
    rw [alignUpA_toNat _ 12 (by norm_num) (by show (wa UT nfi).val + 2 ^ 12 ≤ 2 ^ 64; omega)]
    rfl
  have hge : UT.val + nfi.val ≤ t.val := by rw [htv, hy]; omega
  have hfits := G.fits
  have hwin : (1#u64 : U64).val ≤ (UScalar.mk ((core.num.U64.wrapping_sub i2 nfi).bv >>> 12) : U64).val := by
    rw [hi4]; simp; omega
  obtain ⟨s2, q, a', hst, hrt, hdec⟩ := untyped.decode.okNR (st := bst) hA (s := rcPre s c)
    (extra := rcExtra (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64))) (slot := tcbSrc cn) (ptr := UT) (sb := 20#u64)
    (fi := nfi) a fl4_abi.label.UntypedRetype 6#u64 ib rfl (by simp) hx hsa0 hct a0 a1 a2 a3 a4 a5
    (by simp [fl4_abi.consts.object.ArmVcpu]) (by simp [fl4_abi.consts.object.ArmStage2VSpace])
    ers (by simp) erd ere ern e2 e4 hwin G.align
  exact ⟨s2, q, a', hst, hrt, hdec⟩

end

end Fl4ProofsA64.P3
