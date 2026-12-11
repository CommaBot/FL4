import Fl4ProofsA64.P3.S1aActUtPreLk
import Fl4ProofsA64.P3.S1aActUtPreDecTcb

/-!
P3 (aarch64, W36, c3): **the message, target and decode of an `Untyped_Retype` of one fixed-size object, for any object type** (`RtMsg`, `RtTgt`, `rt_lookups`, `untyped.decode.rtOk`).

The type `nt`, its size argument `us` and its size bits `sz` are parameters; the only type facts are `retype_size nt us = sz` and that `nt` is not a VCPU or a stage-2 VSpace. Slots are `Tcb3Cfg`'s (type-agnostic: source, destination, root CNode cap).
Generalised from `TcbMsg` / `TcbTgt` / `tcb_lookups` (`S1aActUtPreDefs`, `S1aActUtPreLk`) and `untyped.decode.tcbOk` (`S1aActUtPreDecTcb`); the TCB versions are to become instances of these at wave close (dedup item).
Premises: hypotheses only. No [S]/[J]/[W]. Not covered: objects that need the kernel-window fact, or a window above one. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The Retype message and its two capabilities at `s`**, for type `nt` with size argument `us` (generalised from `TcbMsg`: `X2 = nt`, `X3 = us`). -/
structure RtMsg (s : BS) (c cn ib UT nfi nt us : U64) (cf : Tcb3Cfg) : Prop where
  cptr : bL.mem s (regWA c layout.reg.CAP) = cf.k
  info : bL.mem s (regWA c layout.reg.MSG_INFO) = 4230#u64
  x2 : bL.mem s (regWA c layout.reg.X2) = nt
  x3 : bL.mem s (regWA c layout.reg.X3) = us
  x4 : bL.mem s (regWA c layout.reg.X4) = 0#u64
  x5 : bL.mem s (regWA c layout.reg.X5) = 0#u64
  ibne : ib ≠ 0#u64
  w5 : bL.mem s (bufWA ib 5#u64) = cf.d
  w6 : bL.mem s (bufWA ib 6#u64) = 1#u64
  w122 : bL.mem s (bufWA ib 122#u64) = cf.x
  capUT : capA bst s (tcbSrc cn cf) = .Untyped UT cf.sb nfi false
  capCN : capA bst s (tcbExt cn cf) = .CNode cn 13#u64 51#u64 0#u64

/-- **The target of the Retype** of an object of `2^sz` bytes (generalised from `TcbTgt`, which is `sz = 12`). -/
structure RtTgt (s : BS) (cn UT nfi t sz : U64) (cf : Tcb3Cfg) : Prop where
  child : ∀ v, cdt.ensure_no_children bst s (tcbSrc cn cf) ≠ ok (core.result.Result.Ok v)
  align : untyped.align_up (wa UT nfi) sz = ok t
  lo : UT.val + nfi.val ≤ t.val
  fits : t.val + 2 ^ sz.val ≤ UT.val + 2 ^ cf.sb.val
  dest : capA bst s (tcbDst cn cf) = .Null
  win : RtWin UT cf.sb

/-- **The entry reads of the Retype**, for any type (generalised from `tcb_lookups`; the TCB version is to become this lemma's instance). -/
theorem rt_lookups {T : Set U64} {s : BS} {c sc cn ib UT nfi nt us : U64} {cf : Tcb3Cfg} (R : RunCtx bst T c sc cn ib s)
    (M : RtMsg s c cn ib UT nfi nt us cf) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) :
    obj.Tcb.reg bst c s layout.reg.CAP = ok cf.k ∧
    cspace.lookup_slot bst s c cf.k = ok (.Ok { slot := tcbSrc cn cf, bits_left := 0#u64 }) ∧
    obj.Slot.cap bst (tcbSrc cn cf) s = ok (.Untyped UT cf.sb nfi false) ∧
    msg.msg_info bst s c = ok { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } ∧
    msg.lookup_ipc_buffer bst s false c = ok ib ∧
    ipc.lookup_extra_caps bst s c ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } =
      ok (.Ok (rcExtra (tcbExt cn cf))) := by
  have mk : (core.num.U64.wrapping_mul cf.k 32#u64).val = 32 * cf.k.val := by
    have := cf.klt
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have mx : (core.num.U64.wrapping_mul cf.x 32#u64).val = 32 * cf.x.val := by
    have := cf.xlt
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have hk : (tcbSrc cn cf).val = cn.val + 32 * cf.k.val := by
    have := cf.klt
    unfold tcbSrc
    rw [core.num.U64.wrapping_add_val_eq, mk]; simp [U64.size_def, U64.numBits]; omega
  have hx : (tcbExt cn cf).val = cn.val + 32 * cf.x.val := by
    have := cf.xlt
    unfold tcbExt
    rw [core.num.U64.wrapping_add_val_eq, mx]; simp [U64.size_def, U64.numBits]; omega
  have ne : ib ≠ 0#u64 := M.ibne
  refine ⟨?_, rc_lookupSlot R.cnode hcn cf.klt hk, ?_, rc_msgInfoRetype M.info, rc_ipcBuffer R, ?_⟩
  · rw [tcb_reg_eqA]; exact congrArg ok M.cptr
  · rw [capA_eq]; exact congrArg ok M.capUT
  · rw [lookup_extra_caps_congr (st := bst) s c ib { label := 1#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 6#u64 } { label := 36#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } rfl]
    exact rc_extraCaps R ne hcn cf.xlt hx M.w122

set_option maxHeartbeats 1000000 in
/-- **The decode of the Retype succeeds**, for any type (generalised from `untyped.decode.tcbOk`; the TCB version is to become this lemma's instance). -/
theorem untyped.decode.rtOk {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {T : Set U64} {s : BS} (a : A)
    {c sc cn ib UT nfi t nt us sz : U64} {cf : Tcb3Cfg} (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (hcn0 : 0 < cn.val)
    (M : RtMsg (rcPre s c) c cn ib UT nfi nt us cf) (G : RtTgt (rcPre s c) cn UT nfi t sz cf)
    (hnv : nt ≠ fl4_abi.consts.object.ArmVcpu) (hns : nt ≠ fl4_abi.consts.object.ArmStage2VSpace)
    (ers : untyped.retype_size nt us = ok (core.result.Result.Ok sz)) (hsz : sz.val < 64) :
    ∃ (s2 q : BS) (a' : A), sched.set_thread_state bst (rcPre s c) c sched.TS_RESTART = ok s2 ∧
      untyped.retype bst ar s2 a (tcbSrc cn cf) false t nt us cn cf.d 1#u64 false = ok (core.result.Result.Ok (), q, a') ∧
      untyped.decode bst ar (rcPre s c) a fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
        (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, a') ∧
      UtArgs bst (rcPre s c) (rcExtra (tcbExt cn cf)) (tcbSrc cn cf) UT cf.sb nfi false false t
        nt us cn cf.d 1#u64 := by
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  have mx : (core.num.U64.wrapping_mul cf.x 32#u64).val = 32 * cf.x.val := by
    have := cf.xlt
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have hsa : (tcbExt cn cf).val = cn.val + 32 * cf.x.val := by
    have := cf.xlt
    unfold tcbExt
    rw [core.num.U64.wrapping_add_val_eq, mx]; simp [U64.size_def, U64.numBits]; omega
  have hsa0 : tcbExt cn cf ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [hsa] at this; simp at this; omega
  have hct : sched.cur_thread bst (rcPre s c) = ok c := by
    rw [cur_thread_ok]; exact congrArg ok R1.cur
  have hx : Array.index_usize (rcExtra (tcbExt cn cf)) 0#usize = ok (tcbExt cn cf) := by unfold rcExtra; rfl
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
  have hcnd : obj.Slot.cap bst (tcbExt cn cf) (rcPre s c) = ok (.CNode cn 13#u64 51#u64 0#u64) :=
    (capA_eq _ _).trans (congrArg ok M.capCN)
  have hd := cf.dlt
  have erd : untyped.retype_dest bst (rcPre s c) (tcbExt cn cf) 0#u64 0#u64 cf.d 1#u64 = ok (core.result.Result.Ok cn) :=
    retype_dest_okCn hcnd (by decide) (by simp; omega) (by simp) (by simp) (by simp; omega)
  have ere : untyped.ensure_empty_slots bst (rcPre s c) cn cf.d (wa cf.d 1#u64) = ok (core.result.Result.Ok ()) :=
    untyped.ensure_empty_slots.ok_one _ _ _ (by omega) G.dest
  obtain ⟨rn, hrn, -⟩ := spec_exists_u (Fl4ProofsA64.P0.cdt.ensure_no_children.p0 bst (rcPre s c) (tcbSrc cn cf) bstTotal)
  obtain ⟨e, ern⟩ : ∃ e, cdt.ensure_no_children bst (rcPre s c) (tcbSrc cn cf) = ok (core.result.Result.Err e) := by
    cases rn with
    | Ok v => exact absurd hrn (G.child v)
    | Err e => exact ⟨e, hrn⟩
  -- the free-space shifts (`G.lo` and `G.fits`: `nfi + 4096 ≤ 2^sb`)
  have hsb : cf.sb.val < 64 := by
    have h := G.win
    unfold RtWin at h
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ cf.sb.val := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq] at h
    omega
  obtain ⟨i2, e2, hi2⟩ := spec_exists_u (shl1_val (x := cf.sb) hsb)
  have hfi : nfi.val + 2 ^ sz.val ≤ i2.val := by
    have := G.lo; have := G.fits; rw [hi2]; omega
  have hle : nfi.val ≤ i2.val := le_trans (Nat.le_add_right _ _) hfi
  have b2 := UScalar.hBounds i2
  have bn := UScalar.hBounds nfi
  simp [U64.size_def, U64.numBits] at b2 bn
  have hs3 : (core.num.U64.wrapping_sub i2 nfi).val = i2.val - nfi.val := by
    rw [core.num.U64.wrapping_sub_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have h63 : (sz &&& 63#u64 : U64) = sz := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    show sz.val &&& 63 = sz.val
    have h := Nat.and_two_pow_sub_one_eq_mod sz.val 6
    norm_num at h
    rw [h]; exact Nat.mod_eq_of_lt hsz
  have e4 : (core.num.U64.wrapping_sub i2 nfi >>> (sz &&& 63#u64) : Result U64) =
      ok ⟨(core.num.U64.wrapping_sub i2 nfi).bv >>> sz.val⟩ := by
    rw [h63]; exact Fl4ProofsA64.P1.CapRt.shr_u64_eq _ _ hsz
  have hi4 : (UScalar.mk ((core.num.U64.wrapping_sub i2 nfi).bv >>> sz.val) : U64).val = (i2.val - nfi.val) / 2 ^ sz.val := by
    show ((core.num.U64.wrapping_sub i2 nfi).bv >>> sz.val).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show (core.num.U64.wrapping_sub i2 nfi).val / 2 ^ sz.val = _
    rw [hs3]
  have hwin : (1#u64 : U64).val ≤ (UScalar.mk ((core.num.U64.wrapping_sub i2 nfi).bv >>> sz.val) : U64).val := by
    rw [hi4]
    show 1 ≤ _
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    omega
  obtain ⟨s2, q, a', hst, hrt, hdec⟩ := untyped.decode.okNR (st := bst) hA (s := rcPre s c)
    (extra := rcExtra (tcbExt cn cf)) (slot := tcbSrc cn cf) (ptr := UT) (sb := cf.sb)
    (fi := nfi) a fl4_abi.label.UntypedRetype 6#u64 ib rfl (by simp) hx hsa0 hct a0 a1 a2 a3 a4 a5
    hnv hns
    ers hsz erd ere ern e2 e4 hwin G.align
  have hargs : UtArgs bst (rcPre s c) (rcExtra (tcbExt cn cf)) (tcbSrc cn cf) UT cf.sb nfi
      false false t nt us cn cf.d 1#u64 :=
    ⟨tcbExt cn cf, by simp [rcExtra], hsa0, 0#u64, 0#u64, sz, ers, hsz, erd, ere,
      ⟨fun h => absurd h (by decide), fun ⟨v, hv⟩ => absurd hv (G.child v)⟩, by simpa using G.align,
      ⟨i2, _, e2, by simpa using e4, hwin⟩, fun h => absurd h (by decide)⟩
  exact ⟨s2, q, a', hst, hrt, hdec, hargs⟩

end

end Fl4ProofsA64.P3
