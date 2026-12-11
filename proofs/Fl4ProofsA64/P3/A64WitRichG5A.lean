/-
P3 (aarch64, A64 P7, line `rich`, E3 part 1): **`RichG5` (the VCPU group of `JStage3A`) at `w1r`.**

The fields `vcRun` / `vcSym1` / `runVcpu` / `vcSym2` / `vcBack` / `runBack` / `vcSnap` / `vcOS` / `curVcpuNone` at the state `richS`
and the spec state `richSUA`, with `Z = richZA` (`Z.T` the TCBs `w1`'s idle threads, the root TCB and `tv`; `Z.V = {vb, vr}`),
`OS = richOS`. The layout is `bind_run_disj`'s: the root TCB is bound to `vb` (`+3664 = vb`, `RUN_VCPU = 0`) and `tv` runs `vr`
(`+3664 = 0`, `RUN_VCPU = vr`, `TS_RUNNING_VM`); the memory-level instances are `rich_rt_bind` / `rich_rt_run` / `rich_tv_run` /
`rich_tv_bind` / `rich_tv_state` / `rich_vr_caller` / `rich_vb_tcb` (`P3/A64WitRichRdA`). The spec side (`vcSnap`) reads the two
spec VCPUs `vcpuBA` / `vcpuRA` (`P3/A64WitRichStA`).

* **`rich_TS`**: a TCB of `richH` is a `w1` TCB (idle or root) or `tv`;
* **`rich_g5`**: the whole group.

Hypotheses: `BootLay1`, `BootLayA`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g5
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-! ## Words off the new ranges are `w1`'s -/

/-- A word of the low area (idle TCBs) or of the root TCB other than its VCPU-bound word is `w1`'s. -/
theorem rich_old {b : U64} (hnc : nc ≤ 128)
    (h : b.val < newLo nc ∨ (RTb ≤ b.val ∧ b.val + 8 ≤ RTb + 4096 ∧ b.val ≠ RTb + 3664)) :
    bL.mem SR b = bL.mem S1 b := by
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  show w1vFM nc _ b = _
  rw [w1vFM_out (by omega), w1vM_keep (by omega) (by omega) (by omega)]

/-! ## The TCBs of `richH` -/

/-- **A TCB of `richH` is a `w1` TCB or `tv`.** -/
theorem rich_TS (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (richH kb ib nc).tcbs) :
    t ∈ (w1H kb ib nc).tcbs ∨ t = bwv TVn := by
  have h : richH kb ib nc t = some .tcb := ht
  unfold richH at h
  by_cases e1 : t.val = TVn
  · exact Or.inr (UScalar.eq_of_val_eq (by rw [e1, vTV]))
  rw [if_neg e1] at h
  by_cases e2 : t.val = VRn ∨ t.val = VBn
  · rw [if_pos e2] at h; cases h
  rw [if_neg e2] at h
  by_cases e3 : t.val = FRn
  · rw [if_pos e3] at h; cases h
  rw [if_neg e3] at h
  by_cases e4 : t.val = S2n ∨ t.val = HWn
  · rw [if_pos e4] at h; cases h
  rw [if_neg e4] at h
  by_cases e5 : t.val = T2n ∨ t.val = UPn
  · rw [if_pos e5] at h; cases h
  rw [if_neg e5] at h
  exact Or.inl h

/-- A `w1` TCB is an idle TCB (below the root block) or the root TCB. -/
theorem rich_w1_loc (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs) :
    t.val + 4096 ≤ RRn ∨ t = bwv RTb := by
  have hib := P.ibR
  rcases w1T P ht with h | h
  · obtain ⟨c, hc, e⟩ := bootT_of hL h
    have := idleTA_val hL hc
    left; rw [e]; omega
  · exact Or.inr h

/-- **The three kinds of TCBs of `w1r`.** -/
theorem rich_T3 (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) {t : U64} (ht : t ∈ (richH kb ib nc).tcbs) :
    (t ∈ (w1H kb ib nc).tcbs ∧ t.val + 4096 ≤ RRn) ∨ t = bwv RTb ∨ t = bwv TVn := by
  rcases rich_TS P ht with h | h
  · rcases rich_w1_loc P hL h with l | l
    · exact Or.inl ⟨h, l⟩
    · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr h)

theorem rich_rtT (P : BootLay1 kb ib nc) : bwv RTb ∈ (richH kb ib nc).tcbs := by
  show richH kb ib nc (bwv RTb) = some .tcb
  unfold richH
  rw [if_neg (by rw [vRT]; omega), if_neg (by rw [vRT]; omega), if_neg (by rw [vRT]; omega),
    if_neg (by rw [vRT]; omega), if_neg (by rw [vRT]; omega)]
  exact w1H_rt

theorem rich_tvT : bwv TVn ∈ (richH kb ib nc).tcbs := by
  show richH kb ib nc (bwv TVn) = some .tcb
  unfold richH
  rw [if_pos vTV]

/-- An idle TCB's bound-VCPU word is `0`. -/
theorem rich_w1_bind (P : BootLay1 kb ib nc) (hnc : nc ≤ 128) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs)
    (hl : t.val + 4096 ≤ RRn) : bL.mem SR (wa t 3664#u64) = 0#u64 := by
  have hp := w1_tcbPlaced P t ht
  have v : (wa t 3664#u64).val = t.val + 3664 := field_val hp (by decide)
  rw [rich_old hnc (Or.inl (by omega))]
  exact w1_tvcpuA P ht hp

/-- An idle TCB's `RUN_VCPU` word is `0`. -/
theorem rich_w1_run (P : BootLay1 kb ib nc) (hnc : nc ≤ 128) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs)
    (hl : t.val + 4096 ≤ RRn) : bL.mem SR (runVcpuA t) = 0#u64 := by
  have hp := w1_tcbPlaced P t ht
  have v : (wa t 3672#u64).val = t.val + 3672 := field_val hp (by decide)
  change bL.mem SR (wa t 3672#u64) = 0#u64
  rw [rich_old hnc (Or.inl (by omega))]
  exact w1_trunVcpuA P ht hp

/-- `vb`'s `RUN_CALLER` word is `0`. -/
theorem rich_vb_caller (hnc : nc ≤ 128) : bL.mem SR (wa (bwv VBn) 24#u64) = 0#u64 := by
  have h : (wa (bwv VBn) 24#u64).val = VBn + 24 := by
    rw [wal (y := 24#u64) (k := 24) rfl (by rw [vVB]; norm_num), vVB]
  rw [richMem (by show (wa (bwv VBn) 24#u64).val % 8 = 0; rw [h]), richFM_vb (o := 24) hnc (by norm_num) h]
  unfold vbW; simp

theorem richV_cases {v : U64} (h : v ∈ richV) : v = bwv VBn ∨ v = bwv VRn := h

/-! ## The group -/

/-- `VcW` words of the two VCPUs lie in `[VRn, VBn + 4096)`. -/
theorem rich_vcW_loc {b : U64} (h : VcW richV b) : VRn ≤ b.val ∧ b.val < VBn + 4096 := by
  obtain ⟨v, hv, o, ho, -, rfl⟩ := h
  rcases richV_cases hv with rfl | rfl
  · have : (wa (bwv VBn) o).val = (bwv VBn).val + o.val := wadd_val (by rw [vVB]; omega)
    rw [this, vVB]; omega
  · have : (wa (bwv VRn) o).val = (bwv VRn).val + o.val := wadd_val (by rw [vVR]; omega)
    rw [this, vVR]; omega

/-- **`vcOS`: no VCPU word is in a slot of `richOS`.** -/
theorem rich_vcOS (P : BootLay1 kb ib nc) : ∀ b, VcW richV b → ¬ InOS (richOS kb ib nc) b := by
  intro b hb ⟨y, hy, h1, h2⟩
  obtain ⟨l1, l2⟩ := rich_vcW_loc hb
  rcases hy with hy | ⟨i, hi, rfl⟩
  · rcases osR_loc P hy with h | ⟨h3, h4⟩ | ⟨i, hi, e⟩ <;> omega
  · have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) hi
    rw [vTV] at this
    omega

section words
variable (hnc : nc ≤ 128)
include hnc

/-- The word of `vb` at an offset off its `TCB` word and its registers is `0`. -/
theorem rich_vb_zero {o : Nat} (ho : o < 4096) (h0 : o ≠ 0) (h1 : o < 64 ∨ 576 ≤ o ∨ o % 8 ≠ 0) {b : U64}
    (hb : b.val = VBn + o) : bL.mem SR b = 0#u64 := by
  refine richMem_val (fun _ => ?_) (fun _ => rfl)
  rw [richFM_vb (o := o) hnc ho hb]
  unfold vbW
  rw [if_neg h0, if_neg (by omega)]

theorem rich_vr_zero {o : Nat} (ho : o < 4096) (h0 : o ≠ 24) (h1 : o < 64 ∨ 576 ≤ o ∨ o % 8 ≠ 0) {b : U64}
    (hb : b.val = VRn + o) : bL.mem SR b = 0#u64 := by
  refine richMem_val (fun _ => ?_) (fun _ => rfl)
  rw [richFM_vr (o := o) hnc ho hb]
  unfold vrW
  rw [if_neg h0, if_neg (by omega)]

theorem rich_vb_reg {i : Nat} (hi : i < 64) {b : U64} (hb : b.val = VBn + (64 + 8 * i)) :
    (bL.mem SR b).bv = Fl4SpecA64.fl4VcpuRegGet vcpuBA i := by
  rw [richMem (by show b.val % 8 = 0; rw [hb]; omega), richFM_vb (o := 64 + 8 * i) hnc (by omega) hb]
  unfold vbW
  rw [if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
  show Fl4SpecA64.fl4VcpuRegGet vcpuBA ((64 + 8 * i - 64) / 8) = _
  rw [show (64 + 8 * i - 64) / 8 = i by omega]

theorem rich_vr_reg {i : Nat} (hi : i < 64) {b : U64} (hb : b.val = VRn + (64 + 8 * i)) :
    (bL.mem SR b).bv = Fl4SpecA64.fl4VcpuRegGet vcpuRA i := by
  rw [richMem (by show b.val % 8 = 0; rw [hb]; omega), richFM_vr (o := 64 + 8 * i) hnc (by omega) hb]
  unfold vrW
  rw [if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
  show Fl4SpecA64.fl4VcpuRegGet vcpuRA ((64 + 8 * i - 64) / 8) = _
  rw [show (64 + 8 * i - 64) / 8 = i by omega]

end words

theorem lit_val {o : Nat} (h : o < 2 ^ 64) : (⟨BitVec.ofNat 64 o⟩ : U64).val = o := by
  show (BitVec.ofNat 64 o).toNat = o
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- **`vcSnap` at `w1r`.** -/
theorem rich_vcSnap (hnc : nc ≤ 128) :
    VcpuStateSnapA richV (bL.mem SR) (richSUA kb ib nc now mt sl uw) := by
  refine ⟨fun v hv x h => ?_, fun v hv x h => ?_⟩
  · rcases richV_cases hv with rfl | rfl
    · change richKA kb ib nc now mt sl (specPtr (bwv VBn)) = _ at h
      rw [richK_vb] at h; cases h
      refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
      · have o : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := lit_val (by omega)
        have : (wa (bwv VBn) ⟨BitVec.ofNat 64 (64 + 8 * i)⟩).val = VBn + (64 + 8 * i) := by
          rw [wadd_val (by rw [vVB, o]; omega), vVB, o]
        exact rich_vb_reg hnc hi this
      · rw [rich_vb_zero hnc (o := 16) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VBn) (y := 16#u64) (k := 16) rfl (by rw [vVB]; norm_num) |>.trans (by rw [vVB]))]
        simp [vcpuBA]
      · rw [rich_vb_zero hnc (o := 32) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VBn) (y := 32#u64) (k := 32) rfl (by rw [vVB]; norm_num) |>.trans (by rw [vVB]))]
        rfl
      · rw [rich_vb_zero hnc (o := 40) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VBn) (y := 40#u64) (k := 40) rfl (by rw [vVB]; norm_num) |>.trans (by rw [vVB]))]
        rfl
      · rw [rich_vb_zero hnc (o := 8) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VBn) (y := 8#u64) (k := 8) rfl (by rw [vVB]; norm_num) |>.trans (by rw [vVB]))]
        decide
    · change richKA kb ib nc now mt sl (specPtr (bwv VRn)) = _ at h
      rw [richK_vr] at h; cases h
      refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
      · have o : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := lit_val (by omega)
        have : (wa (bwv VRn) ⟨BitVec.ofNat 64 (64 + 8 * i)⟩).val = VRn + (64 + 8 * i) := by
          rw [wadd_val (by rw [vVR, o]; omega), vVR, o]
        exact rich_vr_reg hnc hi this
      · rw [rich_vr_zero hnc (o := 16) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VRn) (y := 16#u64) (k := 16) rfl (by rw [vVR]; norm_num) |>.trans (by rw [vVR]))]
        simp [vcpuRA]
      · rw [rich_vr_zero hnc (o := 32) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VRn) (y := 32#u64) (k := 32) rfl (by rw [vVR]; norm_num) |>.trans (by rw [vVR]))]
        rfl
      · rw [rich_vr_zero hnc (o := 40) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VRn) (y := 40#u64) (k := 40) rfl (by rw [vVR]; norm_num) |>.trans (by rw [vVR]))]
        rfl
      · rw [rich_vr_zero hnc (o := 8) (by norm_num) (by norm_num) (Or.inl (by norm_num))
          (wal (t := bwv VRn) (y := 8#u64) (k := 8) rfl (by rw [vVR]; norm_num) |>.trans (by rw [vVR]))]
        decide
  · rcases richV_cases hv with rfl | rfl
    · change richKA kb ib nc now mt sl (specPtr (bwv VBn)) = _ at h
      rw [richK_vb] at h; cases h
      simp [vcpuBA, Fl4SpecA64.ExtVcpu.blank]
    · change richKA kb ib nc now mt sl (specPtr (bwv VRn)) = _ at h
      rw [richK_vr] at h; cases h
      simp [vcpuRA, Fl4SpecA64.ExtVcpu.blank]

/-- **`RichG5` at `w1r`.** -/
theorem rich_g5 {A : Type} {AR : A → HwRootA → Prop} {H : Heap} {U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA BS} {a : A} {m : Fl4SpecA64.McState}
    (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) :
    RichG5 bst AR (richZA kb ib nc) H (richOS kb ib nc) U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7
      (richS kb ib nc r now mt sl uw) a (richSUA kb ib nc now mt sl uw) m := by
  have hnc : nc ≤ 128 := P.w0.nc128
  have rt := rich_rt_bind (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have rtr := rich_rt_run (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have tvr := rich_tv_run (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have tvb := rich_tv_bind (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have tvs := rich_tv_state (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have vrc := rich_vr_caller (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have vrt := rich_vr_tcb (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have vbt := rich_vb_tcb (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have vbc := rich_vb_caller (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc
  have hvb : bwv VBn ∈ richV := Or.inl rfl
  have hvr : bwv VRn ∈ richV := Or.inr rfl
  have T3 : ∀ t ∈ (richZA kb ib nc).T, (t ∈ (w1H kb ib nc).tcbs ∧ t.val + 4096 ≤ RRn) ∨ t = bwv RTb ∨ t = bwv TVn :=
    fun t ht => rich_T3 P hL ht
  have rtT : bwv RTb ∈ (richZA kb ib nc).T := rich_rtT P
  have tvT : bwv TVn ∈ (richZA kb ib nc).T := rich_tvT
  have ne_rt : (bwv RTb : U64) ≠ bwv VBn := fun h => by
    have := congrArg UScalar.val h; rw [vRT, vVB] at this; omega
  have ne_vb0 : bwv VBn ≠ (0#u64 : U64) := fun h => by
    have := congrArg UScalar.val h; rw [vVB] at this; simp at this
  have ne_tv0 : bwv TVn ≠ (0#u64 : U64) := fun h => by
    have := congrArg UScalar.val h; rw [vTV] at this; simp at this
  have ne_vr0 : bwv VRn ≠ (0#u64 : U64) := fun h => by
    have := congrArg UScalar.val h; rw [vVR] at this; simp at this
  have ne_rt0 : (bwv RTb : U64) ≠ 0#u64 := fun h => by
    have := congrArg UScalar.val h; rw [vRT] at this; simp at this
  have ne_tvvr : bwv TVn ≠ (bwv VRn : U64) := fun h => by
    have := congrArg UScalar.val h; rw [vTV, vVR] at this; omega
  refine
    { vcRun := ⟨fun t ht => ?_, fun v hv => ?_, fun v hv => ?_, fun t ht => ?_, fun t ht h0 => ?_⟩
      vcSym1 := fun t ht h0 => ?_
      runVcpu := fun t ht h0 => ?_
      vcSym2 := fun v hv h0 => ?_
      vcBack := fun v hv h0 => ?_
      runBack := fun t ht h0 => ?_
      vcSnap := rich_vcSnap hnc
      vcOS := rich_vcOS P
      curVcpuNone := rfl }
  -- vcRun.tcb
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact Or.inl (rich_w1_bind P hnc hw hl)
    · exact Or.inr (by rw [rt]; exact hvb)
    · exact Or.inl tvb
  -- vcRun.vcpu
  · rcases richV_cases hv with rfl | rfl
    · exact Or.inl vbc
    · exact Or.inr (by rw [vrc]; exact tvT)
  -- vcRun.vtcb
  · rcases richV_cases hv with rfl | rfl
    · exact Or.inr (by rw [vbt]; exact rtT)
    · exact Or.inl vrt
  -- vcRun.run
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact Or.inl (rich_w1_run P hnc hw hl)
    · exact Or.inl rtr
    · exact Or.inr (by rw [tvr]; exact hvr)
  -- vcRun.disj
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact absurd (rich_w1_bind P hnc hw hl) h0
    · exact rtr
    · exact absurd tvb h0
  -- vcSym1
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact absurd (rich_w1_bind P hnc hw hl) h0
    · rw [rt]; exact vbt
    · exact absurd tvb h0
  -- runVcpu
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact absurd (rich_w1_run P hnc hw hl) h0
    · exact absurd rtr h0
    · exact tvs
  -- vcSym2
  · rcases richV_cases hv with rfl | rfl
    · exact absurd vbc h0
    · rw [vrc]; exact tvr
  -- vcBack
  · rcases richV_cases hv with rfl | rfl
    · rw [vbt]; exact rt
    · exact absurd vrt h0
  -- runBack
  · rcases T3 t ht with ⟨hw, hl⟩ | rfl | rfl
    · exact absurd (rich_w1_run P hnc hw hl) h0
    · exact absurd rtr h0
    · rw [tvr]; exact vrc

end g5

end

end Fl4ProofsA64.P3.Wit
