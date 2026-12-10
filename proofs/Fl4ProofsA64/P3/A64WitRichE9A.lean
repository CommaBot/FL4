/-
P3 (aarch64, A64 P7, line `rich`, E9): **the device Untyped Retype arm at `w1r`: `UtScopeA.retypeDevRst`.**

The root thread invokes the device Untyped (root CNode slot `63 + nc = 64`, `Untyped DVn 12 0 true`, no CDT child) with
`UntypedRetype`: an `Untyped` child of `2^12` bytes (`new_type = 0`, `size_bits = 12`), the destination the root CNode itself
(`node_depth = 0`), `node_offset = 1000`, `node_window = 1`. The IPC-buffer words are `UtUw`'s (the extra cap's cptr `2`,
`MR4 = 1000`, `MR5 = 1`).

* `RichMsgE9`: the message registers;
* `rich_nullE9`, `rich_nochildE9`: root slot `1000` is empty and slot `64` has no CDT child;
* `rich_decE9`: `fl4DecodeUntypedInvocationVirt` of the message succeeds, the state unchanged (`hdecS`).

Named premises: [W] `OpaqueUtWA` (`fl4A64Virt = false`, `retypeFanOutLimit = 256`, as `A64WitUtScopeA`). New module.
-/
import Fl4ProofsA64.P3.A64WitUtScopeA
import Fl4ProofsA64.P3.A64WitRichStage3A
import Fl4ProofsA64.P3.A64WitRichPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

/-- **The Retype message of the device witness** (module docstring): `x0 = 64` (the CAP cptr), `x1 = 4230`
(label `UntypedRetype`, one extra cap, length 6), `MR0..MR3 = 0, 12, 0, 0`. -/
abbrev RichMsgE9 : WitMsg := ⟨64#u64, 4230#u64, 0#u64, 12#u64, 0#u64, 0#u64, 0#u64⟩

/-- The message's arguments, as the spec reads them. -/
abbrev richArgsE9 : List Data := [0, 12, 0, 0, 1000, 1]

/-- Root slot `1000` is empty at `w1r`. -/
theorem rich_nullE9 : richCsA 1 (natToCref 13 1000) = some .nullCap := by
  unfold richCsA
  rw [if_pos (natToCref_length_utA 13 1000 (by norm_num)), natToCref_utA 13 1000 (by norm_num), blvA_bitsOfA]
  have : rcapOf 1 (1000 % 2 ^ 64 % 2 ^ 13) = .Null := by
    show rcapOf 1 1000 = .Null
    unfold rcapOf
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    unfold BootWit.capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  rw [this]; rfl

/-- The device slot has no CDT child at `w1r`. -/
theorem rich_nochildE9 : ¬ ∃ x, w1CdtA x = some (w1RrSlotA 64) := by
  rintro ⟨x, hx⟩
  unfold w1CdtA at hx
  split_ifs at hx <;> simp only [Option.some.injEq] at hx <;>
    exact absurd (congrArg (fun p => blvA p.2) hx) (by simp [w1RrSlotA, blvA_bitsOfA])

/-- `run_whenE_falseA` with the decidability instance explicit (the spec's last guard uses a classical one). -/
theorem whenE_falseE9 {σ ε : Type} {P : Prop} (i : Decidable P) (h : ¬ P) (m : NonDetE σ ε Unit) (s : σ) :
    (@NonDetE.whenE σ ε P i m).run s = ({(.ok (), s)}, False) :=
  @run_whenE_falseA σ ε P i h m s

/-- **The device Retype decode returns `Ok`** at `w1r`, the state unchanged (`hdecS`). -/
theorem rich_decE9 (OU : OpaqueUtWA) {τ : State Unit} {slbl : Data}
    (hlbl : genInvocationType slbl = .untypedRetype)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA 1)))
    (hcdt : τ.cdt = w1CdtA) {cap rc : Cap} (hcap : cap = .untypedCap true (specPtr (bwv DVn)) 12 0)
    (hrc : rc = .cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)) :
    ∃ inv, (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl richArgsE9
      (w1RrSlotA 64) cap [rc]).run τ = ({(.ok inv, τ)}, False) := by
  classical
  subst hcap hrc
  rw [fl4DecodeUntypedInvocationVirt_other (by
    simp [fl4UntypedVirtRefused, Fl4SpecA64.the, dataToNat, unat])]
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  refine ⟨?w, ?_⟩
  rotate_left
  simp only [NonDetE.returnOk, ndE_pure_bindA]
  wU
  wW
  wW
  have hT : (fl4DataToObjType (Z := Unit) (the richArgsE9[0]?)).run τ = ({(.ok .untyped, τ)}, False) := by
    rw [fl4DataToObjType_runA]
    simp [richArgsE9, Fl4SpecA64.the, objTypeOfA]
  rw [run_bind_okA hT]
  wU
  wW
  wW
  wW
  rw [ite_eq_left (show dataToNat (the richArgsE9[3]?) = 0 by simp [richArgsE9, Fl4SpecA64.the, dataToNat, unat])]
  simp only [ndE_pure_bindA]
  rw [ite_eq_left (show isCnodeCap (the [Cap.cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)][0]?) = true by
    simp [isCnodeCap, Fl4SpecA64.the])]
  wW
  wW
  wW
  have hME : ∀ slots : List CslotPtr, (∀ sl ∈ slots, getCap (Z := Unit) sl τ = ({(.nullCap, τ)}, False)) →
      (NonDetE.mapMEx (ensureEmpty (Z := Unit)) slots).run τ = ({(.ok (), τ)}, False) := fun slots h => by
    rw [mapMEx_ensureEmpty_runA τ (fun _ => .nullCap) slots h]
    simp
  rw [run_bind_okA (hME _ ?_)]
  have hnc : decide (¬ ∃ x, τ.cdt x = some (w1RrSlotA 64)) = true :=
    decide_eq_true (by rw [hcdt]; exact rich_nochildE9)
  have hcr := run_liftEA (ε := SyscallError) (constOnFailure_runA τ (w1RrSlotA 64))
  rw [hnc] at hcr
  erw [run_bind_okA hcr]
  simp only [ndE_pure_bindA, if_true]
  wW
  rw [run_bind_okA (whenE_falseE9 _ ?_ _ _)]
  all_goals first
    | exact hlbl
    | (congr 1 <;> first | rfl | decide +kernel)
    | (simp [richArgsE9, Fl4SpecA64.the, dataToNat, unat, isFrameType, objSize, fl4ObjBitsApi, bitsOf, natToCref, wordBits, untypedMaxBits, untypedMinBits, objBitsApi, endpointBits]; done)
    | (simp [richArgsE9, Fl4SpecA64.the, dataToNat, unat, OU.fan]; done)
    | (intro sl hsl
       simp [richArgsE9, Fl4SpecA64.the, dataToNat, unat, objRefOf, bitsOf] at hsl
       subst hsl
       have : getCap (Z := Unit) (specPtr (bwv RRb), natToCref 13 1000) τ = ({(.nullCap, τ)}, False) := by
         unfold getCap
         show (getObject _ >>= _) τ = _
         rw [nd_bind_singleA (getObject_oneA hk)]
         dsimp only
         have h2 : (NonDet.assert (wellFormedCnodeN 13 (richCsA 1)) : NonDet (State Unit) Unit) τ = ({((), τ)}, False) := by
           simp [NonDet.assert, richCsA_wf]
         simp only [nd_bind_singleA h2, nd_pure_bindA]
         exact assertOpt_oneA rich_nullE9 τ
       exact this)

/-! ## The reads of the post-`schedule` rich state -/

section rd
variable {r now mt sl : U64} {uw : U64 → U64}
local notation "wa" => core.num.U64.wrapping_add
local notation "S2" => richWS RichMsgE9 1 r now mt sl uw
local notation "SR" => richS KB IB 1 r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

theorem rich_regE9 (i : U64) (hi : i.val < 6) :
    obj.Tcb.reg bst RT S2 i = ok (witRtW RichMsgE9 (256 + 8 * i.val)) := by
  rw [tcb_reg_eqA]
  have v : (regWA RT i).val = RTb + (256 + 8 * i.val) := by
    have h := Endp.regA_val (t := RT) (i := i) RP.rtAddr (by omega)
    rw [vRT] at h
    show (Endp.regA RT i).val = _
    omega
  refine congrArg ok ?_
  have h : bL.mem S2 (regWA RT i) = RP.richRtW RichMsgE9 (256 + 8 * i.val) :=
    RP.wit_rtWords (regWA RT i) (256 + 8 * i.val) (by omega) (by omega) (by rw [v, vRT])
  rw [h]; unfold RP.richRtW; rw [if_neg (by omega)]

theorem rich_ipbE9 {k : Nat} (hk : k < 512) {b : U64} (hb : b.val = IPb + 8 * k) : bL.mem S2 b = uw b := by
  rw [RP.mem2 (by unfold WitW; omega), richMem_old (by norm_num) (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩)]
  refine (w1S_m (by show b.val % 8 = 0; rw [hb]; omega)).trans ?_
  rw [w1M_root lay1 (o := 401408 + 8 * k) (by omega) (by omega)]
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem rich_bufE9 {k : U64} (hk : k.val < 512) {b : U64} (hb : b.val = IPb + 8 * k.val) :
    msg.buf_get bst S2 (bwv IPb) k = ok (uw b) := by
  rw [buf_get_eqA]
  have e : bufWA (bwv IPb) k = b := by
    apply UScalar.eq_of_val_eq
    unfold bufWA
    have e8 : (8#u64 : U64).val = 8 := rfl
    rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vIP, hb, e8]
    have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, rich_ipbE9 (k := k.val) hk hb]

/-- A root-CNode slot is read as at `w1r`. -/
theorem rich_rsE9 {x : U64} {i : Nat} (hi : i < 8192) (hx : x.val = RRb + 32 * i) :
    capA bst S2 x = capA bst SR x := by
  have h8 : (wa x 8#u64).val = RRb + 32 * i + 8 := by rw [wa_valm, hx]; simp; omega
  unfold capA
  rw [RP.ks_keep (b := x) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    RP.ks_keep (b := wa x 8#u64) (Or.inr (Or.inl ⟨by omega, by omega⟩))]

local notation "SL2" => (bwv (RRb + 64))
local notation "SLD" => (bwv (RRb + 32 * 64))

theorem sl2vE9 : (SL2).val = RRb + 32 * 2 := bwv_val (by omega)
theorem sldvE9 : (SLD).val = dvLo 1 := by rw [bwv_val (by omega)] <;> omega

/-- Root slot 2 is the root CNode cap. -/
theorem rich_sl2E9 : capA bst S2 SL2 = RC := by
  rw [rich_rsE9 (i := 2) (by omega) sl2vE9,
    richCapR_keep (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega)
      (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega),
    capV_keep (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega) (by rw [sl2vE9]; omega),
    cap_root lay1 (by omega) sl2vE9]
  unfold BootWit.capOf
  rw [slotC_lo (by omega)]
  rfl

/-- **The invoked cap**: root slot `64` is the device Untyped. -/
theorem rich_devE9 : capA bst S2 SLD = devC := by
  rw [rich_rsE9 (i := 64) (by omega) (by rw [bwv_val (by omega)]), capR_dv sldvE9 (by rw [sldvE9]; omega)]

/-- The root TCB's slot `i < 7` is `w1`'s. -/
theorem rich_tsE9 {i : U64} (hi : i.val < 7) :
    capA bst S2 (slotIdx RT i) = capA bst (w1S KB IB 1 r now mt sl uw) (slotIdx RT i) := by
  have v : (slotIdx RT i).val = RTb + 32 * i.val := by
    have e : slotIdx RT i = ts i := rfl
    rw [e, ts_val (by omega)]; omega
  rw [RP.capS2_ts hi, richCapR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    capV_keep (by omega) (by omega) (by omega) (by omega)]

theorem rich_ipcBufE9 : msg.lookup_ipc_buffer bst S2 false RT = ok (bwv IPb) := by
  have ipo : layout.tcb.IPC_BUFFER = ok 3512#u64 := by
    unfold layout.tcb.IPC_BUFFER layout.tcb.F; rfl
  have w : obj.Tcb.ipc_buffer bst RT S2 = ok (bwv 4198400) := by
    unfold obj.Tcb.ipc_buffer
    rw [ipo]
    simp only [bind_ok, lift]
    have v : (wa RT 3512#u64).val = RTb + 3512 := by
      rw [RP.fldV RP.rtMem1 (by simp), vRT]; simp
    refine congrArg ok ?_
    exact (RP.wit_rtWords _ 3512 (by omega) (by omega) (by rw [v, vRT])).trans (by simp [RP.richRtW, witRtW, rtW])
  have sb : layout.tcb.SLOT_BUFFER = 2#u64 := by simp [layout.tcb.SLOT_BUFFER]
  have c : capA bst S2 (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by
    rw [rich_tsE9 (by simp), cap_rt lay1 (by simp)]
    simp
  unfold msg.lookup_ipc_buffer
  rw [w, bind_ok, sb, RP.tcbSlot_ok 2#u64 (by simp), bind_ok, capA_eq, c, bind_ok]
  have rw3 : (3#u64 : U64) = capability.VM_READ_WRITE := by simp [capability.VM_READ_WRITE]
  simp only [Bool.false_eq_true, if_false, rw3, if_true]
  have fb : capability.FrameSize.bits .Small = ok 12#u64 := by rfl
  have s1 : (12#u64 : U64) &&& 63#u64 = 12#u64 := by rfl
  have s2 : (1#u64 : U64) <<< (12#u64 : U64) = ok 4096#u64 := by rfl
  have s3 : core.num.U64.wrapping_sub 4096#u64 1#u64 = 4095#u64 := by rfl
  have s4 : (bwv 4198400) &&& 4095#u64 = 0#u64 := by rfl
  have s5 : wa (bwv IPb) 0#u64 = bwv IPb := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm, vIP]; simp
  rw [fb, bind_ok]
  simp only [lift, bind_ok, s1]
  rw [s2, bind_ok]
  simp only [bind_ok, s3, s4, s5]


/-- **The CSpace walk of the root CNode**: one level, 13 bits behind a 51-bit zero guard. -/
theorem rich_resolveE9 (s : BS) {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.resolve_address_bits bst s RC cptr 64#u64 = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have body : cspace.resolve_address_bits_loop.body bst s cptr RC 64#u64 65#u64 =
      ok (ControlFlow.done (.Ok { slot := slot, bits_left := 0#u64 })) := by
    have l : core.num.U64.wrapping_add 13#u64 51#u64 = 64#u64 := by rfl
    have f : (65#u64 : U64) - 1#u64 = ok 64#u64 := by rfl
    have sh : (core.num.U64.wrapping_sub 64#u64 51#u64) &&& 63#u64 = 13#u64 := by rfl
    have c13 : cptr >>> (13#u64 : U64) = ok 0#u64 := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 13#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp [Nat.shiftRight_eq_div_pow]
      omega
    have m51 : cspace.mask 51#u64 = ok 2251799813685247#u64 := by
      have a : (51#u64 : U64) &&& 63#u64 = 51#u64 := by rfl
      have b : (1#u64 : U64) <<< (51#u64 : U64) = ok 2251799813685248#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have g : (0#u64 : U64) &&& 2251799813685247#u64 = 0#u64 := by rfl
    have s64 : (64#u64 : U64) - 64#u64 = ok 0#u64 := by rfl
    have z63 : (0#u64 : U64) &&& 63#u64 = 0#u64 := by rfl
    have c0 : cptr >>> (0#u64 : U64) = ok cptr := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 0#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp
    have m13 : cspace.mask 13#u64 = ok 8191#u64 := by
      have a : (13#u64 : U64) &&& 63#u64 = 13#u64 := by rfl
      have b : (1#u64 : U64) <<< (13#u64 : U64) = ok 8192#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have off : cptr &&& 8191#u64 = cptr := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      have : (8191#u64 : U64).val = 2 ^ 13 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have idx : obj.Slot.index (bwv RRb) cptr = ok slot := by
      unfold obj.Slot.index
      simp only [lift, bind_ok]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      have z : layout.cte.SIZE.val = 32 := by simp [layout.cte.SIZE]
      have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valm, core.num.U64.wrapping_mul_val_eq, vRR, z, this, hs, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    unfold cspace.resolve_address_bits_loop.body
    simp only [lift, bind_ok, l, f, sh, c13, m51, g, s64, z63, c0, m13, off, idx]
    simp
  unfold cspace.resolve_address_bits
  rw [rabLoop_unfold, body, bind_ok]


theorem rich_lookupE9 {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = RRb + 32 * cptr.val) :
    cspace.lookup_slot bst S2 RT cptr = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have c : capA bst S2 (slotIdx RT 0#u64) = RC := by
    rw [rich_tsE9 (by simp), cap_rt lay1 (by simp)]
    simp
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot
  rw [ct, RP.tcbSlot_ok 0#u64 (by simp), bind_ok, capA_eq, c, bind_ok, w]
  exact rich_resolveE9 _ hc hs


theorem rich_extraE9 {lbl len : U64} (hcap : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) :
    ipc.lookup_extra_caps bst S2 RT (bwv IPb)
    { label := lbl, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := len } = ok (.Ok witExtra) := by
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
  have g : msg.buf_get bst S2 (bwv IPb) 122#u64 = ok 2#u64 := by
    have v : (bwv (IPb + 976)).val = IPb + 976 := bwv_val (by omega)
    rw [rich_bufE9 (k := 122#u64) (b := bwv (IPb + 976)) (by simp) (by rw [v]; simp), hcap _ v]
  have l := rich_lookupE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := 2#u64) (by simp)
    (slot := SL2) (by rw [sl2vE9]; simp)
  have b0 : ipc.lookup_extra_caps_loop.body bst S2 RT (bwv IPb) 1#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.cont (witExtra, 1#u64)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_pos (by simp), if_pos (by simp), bc, bind_ok]
    simp only [lift, bind_ok]
    have u : ipc.NO_EXTRA_CAPS.update (UScalar.cast .Usize 0#u64) SL2 = ok witExtra := by
      have c : UScalar.cast .Usize 0#u64 = 0#usize := by
        apply UScalar.eq_of_val_eq; simp
      rw [c]
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.update_spec ipc.NO_EXTRA_CAPS 0#usize SL2 (by simp))
      rw [hz, hv]
      refine congrArg ok ?_
      first
        | (apply Subtype.eq; rfl)
        | (unfold ipc.NO_EXTRA_CAPS witExtra Aeneas.Std.Array.make Aeneas.Std.Array.set; rfl)
        | (simp [ipc.NO_EXTRA_CAPS, witExtra, Aeneas.Std.Array.make, Aeneas.Std.Array.set]; done)
    have q : (0#u64 : U64) + 1#u64 = ok 1#u64 := by rfl
    rw [show core.num.U64.wrapping_add 122#u64 0#u64 = 122#u64 from rfl, g, bind_ok, l, bind_ok]
    simp only []
    rw [u, bind_ok, q, bind_ok]
  have b1 : ipc.lookup_extra_caps_loop.body bst S2 RT (bwv IPb) 1#u64 witExtra 1#u64 =
      ok (ControlFlow.done (.Ok witExtra)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]
  rw [loop.eq_def]
  simp only [b1, bind_ok]


theorem rich_msgInfoE9 : msg.msg_info bst S2 RT = ok witInfoU := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW RichMsgE9 (256 + 8 * (1#u64 : U64).val) = 4230#u64 := by simp [witRtW, RichMsgE9]
  have s12 : (4230#u64 : U64) >>> 12#i32 = ok 1#u64 := by rfl
  have s9 : (4230#u64 : U64) >>> 9#i32 = ok 8#u64 := by rfl
  have s7 : (4230#u64 : U64) >>> 7#i32 = ok 33#u64 := by rfl
  have m1 : (8#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (33#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (4230#u64 : U64) &&& 127#u64 = 6#u64 := by rfl
  have le : ¬ (6#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, rich_regE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]
  rfl

theorem rich_capWordE9 : bL.mem S2 (regWA RT layout.reg.CAP) = 64#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := rich_regE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW, RichMsgE9])

/-- **The run's prefix**: any successful lookups are the device Retype's. -/
theorem rich_prefixE9 (hcap : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) {info : msginfo.MessageInfo} {buf : U64}
    {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize}
    (h1 : msg.msg_info bst S2 (bL.curW S2) = ok info)
    (h2 : msg.lookup_ipc_buffer bst S2 false (bL.curW S2) = ok buf)
    (h3 : cspace.lookup_slot bst S2 (bL.curW S2) (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2 (bL.curW S2) buf info = ok (.Ok e)) :
    info = witInfoU ∧ buf = bwv IPb ∧ r1 = { slot := SLD, bits_left := 0#u64 } ∧ e = witExtra := by
  rw [RP.curW2] at h1 h2 h3 h4
  rw [rich_msgInfoE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)] at h1
  rw [rich_ipcBufE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)] at h2
  rw [rich_capWordE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw),
    rich_lookupE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (cptr := 64#u64) (by simp)
      (slot := SLD) (by rw [bwv_val (by omega)]; simp)] at h3
  have e1 := ok_inj_ff h1
  have e2 := ok_inj_ff h2
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e2
  rw [witInfoU, rich_extraE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hcap] at h4
  have e4 := ok_inj_ff h4
  injection e4 with e4
  exact ⟨rfl, rfl, e3.symm, e4.symm⟩

/-- **The extra caps**: exactly the root CNode cap of slot 2. -/
theorem rich_excapsE9 {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb)
    {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    (hx : ExtraOKA th (bL.mem S2) witExtra excaps) :
    ∃ y, excaps = [y] ∧ cslotAddrA y.2 = bwv (RRb + 64) ∧ y.1 = absCapA (.CNode (bwv RRb) 13#u64 51#u64 0#u64) := by
  obtain ⟨-, H⟩ := ExtraOKA.xc hP hx
  rw [exAt_witExtra0, exAt_witExtra1, exAt_witExtra2] at H
  have ne : bwv (RRb + 64) ≠ 0#u64 := by
    intro h
    have := congrArg UScalar.val h
    rw [bwv_val (by omega)] at this
    simp at this
  obtain ⟨h0a, h0b⟩ := H 0 (bwv (RRb + 64)) rfl
  obtain ⟨h1a, -⟩ := H 1 0#u64 rfl
  have l1 : excaps.length ≤ 1 := h1a.1 rfl
  have l0 : ¬ excaps.length ≤ 0 := fun h => ne (h0a.2 h)
  rcases excaps with _ | ⟨y, _ | ⟨y', t⟩⟩
  · exact absurd (le_refl _) l0
  · obtain ⟨hx0, hcap, -⟩ := h0b y rfl
    refine ⟨y, rfl, hx0.symm, ?_⟩
    rw [capAtA_eq (st := bst), rich_sl2E9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)] at hcap
    exact (show absCapA (.CNode (bwv RRb) 13#u64 51#u64 0#u64) = y.1 from hcap).symm
  · simp at l1

/-- **The message arguments**: `[0, 12, 0, 0, 1000, 1]`. -/
theorem rich_argsE9 (hoff : ∀ b : U64, b.val = IPb + 40 → uw b = 1000#u64)
    (hwin : ∀ b : U64, b.val = IPb + 48 → uw b = 1#u64) {args : List U64}
    (hlen : (msgLenA witInfoU (bwv IPb)).val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg bst S2 (bL.curW S2) (bwv IPb) i = ok x) :
    args = [0#u64, 12#u64, 0#u64, 0#u64, 1000#u64, 1#u64] := by
  rw [wit_msgLenU] at hlen
  rw [RP.curW2] at hargs
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have arg : ∀ (i k : U64), i.val < 4 → msg.msg_register i = ok k → k.val < 6 →
      msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) i = ok (witRtW RichMsgE9 (256 + 8 * k.val)) := fun i k hi e hk => by
    unfold msg.syscall_arg
    rw [n, if_pos (by scalar_tac), e, bind_ok,
      rich_regE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) k hk]
  have a0 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 0#u64 = ok 0#u64 := by
    rw [arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
    simp [witRtW, RichMsgE9]
  have a1 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 1#u64 = ok 12#u64 := by
    rw [arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
    simp [witRtW, RichMsgE9]
  have a2 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 2#u64 = ok 0#u64 := by
    rw [arg 2#u64 4#u64 (by simp) (by simp [msg.msg_register, layout.reg.X4]) (by simp)]
    simp [witRtW, RichMsgE9]
  have a3 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 3#u64 = ok 0#u64 := by
    rw [arg 3#u64 5#u64 (by simp) (by simp [msg.msg_register, layout.reg.X5]) (by simp)]
    simp [witRtW, RichMsgE9]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have a4 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 4#u64 = ok 1000#u64 := by
    have v : (bwv (IPb + 40)).val = IPb + 40 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 4#u64 1#u64 = 5#u64 from rfl,
      rich_bufE9 (k := 5#u64) (b := bwv (IPb + 40)) (by simp) (by rw [v]; simp), hoff _ v]
  have a5 : msg.syscall_arg bst S2 (bwv RTb) (bwv IPb) 5#u64 = ok 1#u64 := by
    have v : (bwv (IPb + 48)).val = IPb + 48 := bwv_val (by omega)
    unfold msg.syscall_arg
    rw [n, if_neg (by scalar_tac), if_pos (by simpa using ne)]
    simp only [lift, bind_ok]
    rw [show core.num.U64.wrapping_add 5#u64 1#u64 = 6#u64 from rfl,
      rich_bufE9 (k := 6#u64) (b := bwv (IPb + 48)) (by simp) (by rw [v]; simp), hwin _ v]
  rcases args with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, t⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  have e0 := ok_inj_ff ((hargs 0#u64 x0 rfl).symm.trans a0)
  have e1 := ok_inj_ff ((hargs 1#u64 x1 rfl).symm.trans a1)
  have e2 := ok_inj_ff ((hargs 2#u64 x2 rfl).symm.trans a2)
  have e3 := ok_inj_ff ((hargs 3#u64 x3 rfl).symm.trans a3)
  have e4 := ok_inj_ff ((hargs 4#u64 x4 rfl).symm.trans a4)
  have e5 := ok_inj_ff ((hargs 5#u64 x5 rfl).symm.trans a5)
  rw [e0, e1, e2, e3, e4, e5]


/-- **`UtScopeA.retypeDevRst` at `w1r`**: the device Retype at the invocation site `SiteA` of the post-`schedule` state. Every
premise comes from the record, the facts above and the arch ([P] `hvir`, `hIpa`, `numNodes = 1`, `hCs`). -/
theorem rich_utScopeE9 (OU : OpaqueUtWA) (U : UtUw uw) {A : Type} {AR : A → HwRootA → Prop} {ar : machine.Arch A} {a : A}
    {Z : XSetsA} {τ : State Unit}
    (hZ : Z.th = richThA KB IB 1) (hcdt : τ.cdt = w1CdtA) (hkh : τ.kheap = (richWSA RichMsgE9 KB IB 1 now mt sl uw).kheap)
    {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : MessageInfo} {sl' : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {argsU : List U64}
    (h1 : msg.msg_info bst S2 (bL.curW S2) = ok info) (h2 : msg.lookup_ipc_buffer bst S2 false (bL.curW S2) = ok buf)
    (h3 : cspace.lookup_slot bst S2 (bL.curW S2) (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2 (bL.curW S2) buf info = ok (.Ok e))
    (S : SiteA bst Z (richOS KB IB 1) S2 τ info buf r1.slot e mi sl' c excaps buffer argsU)
    (hvir : ar.virtualization a = ok 0#u64) (hIpa : S2IpaE ar a)
    (h1n : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (calling blocking donate : Bool) :
    ∃ Out, UtScopeA bst AR Fl4SpecA64.fl4A64Platform.numNodes Z (richOS KB IB 1) ar S2 a τ
      info.label (msgLenA info buf) r1.slot blocking calling donate false buf e Out := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := rich_prefixE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) U.cap0 h1 h2 h3 h4
  have hP := S.place
  have hsl' : sl' = w1RrSlotA 64 :=
    (cslotAddrA_inj hP (by rw [hZ]; exact rich_absLift layA layK lay1 (w1RrSlotA_abs 64)) S.F.pin.habs
      ((cslotAddr_rrA layA layK lay1 (j := 64) (by norm_num)).trans S.F.pin.hslot)).symm
  subst hsl'
  have hargs := rich_argsE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) U.off U.win S.F.len S.F.args
  have hc : c = .untypedCap true (specPtr (bwv DVn)) 12 0 := by
    have h := S.F.cap.2
    rw [rich_devE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)] at h
    exact h.symm
  obtain ⟨y, hy, hya, hy1⟩ := rich_excapsE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hP S.F.extra
  subst hargs hy hc
  have hrr : specPtr (bwv RRb) ≠ specPtr (bwv RTb) := fun h => by
    have := congrArg UScalar.val (specPtr_inj h)
    rw [vRR, vRT] at this
    revert this
    norm_num
  have hk' : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA 1)) := by
    rw [hkh]
    exact (Function.update_of_ne hrr _ _).trans richK_rr
  have hlbl : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .untypedRetype ↔
      witInfoU.label = fl4_abi.label.UntypedRetype := by
    rw [S.F.lab]; exact ut_labelA _
  have hlbl' := hlbl.2 (by simp [witInfoU, fl4_abi.label.UntypedRetype])
  obtain ⟨inv, hd⟩ := rich_decE9 OU hlbl' hk' hcdt (cap := .untypedCap true (specPtr (bwv DVn)) 12 0) rfl
    (rc := y.1) hy1
  exact ⟨_, UtScopeA.retypeDevRst (blk := blocking) (call := calling) (don := donate) (hslot := S.hOS) (hcov := S.cov)
    (hext := S.hext) (hslc := rich_devE9 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw))
    (sl := w1RrSlotA 64) (hsl := S.F.pin.hslot) (hsrc := S.F.cnode) (vi := 0#u64) (hvi := hvir)
    (hvirt := ⟨fun _ => OU.virt, fun _ => rfl⟩) (hfan := OU.fan) (slbl := specLabelWord (fl4LabelOf mi.miLabel))
    (hlbl := hlbl) (hlen := S.F.len) (hargs := S.F.args) (hex := S.F.extra)
    (hnochild := by rw [hcdt]; exact rich_nochildE9) (inv := inv) (hdecS := hd)
    (hnN := le_refl _) (h1 := h1n) (hCs := hCs) (hIpa := hIpa)
    (hpin := DecPinA.of_frontA S.F.pin (fun cptr => run_liftME_okA hd))⟩


end rd

end

end Fl4ProofsA64.P3.Wit
