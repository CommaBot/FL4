/-
P3 (aarch64, A64 P7, line `rich`, E0 part 3): **readings at `w1r`**: the caps of the slots, the links between the TCBs and the
VCPUs, and the typed heap.

* `capR_vc` / `capR_dv` / `capR_tv`: the two VCPU caps, the device Untyped and `tv`'s `Null` slots decode as `vcC` / `devC` /
  `Null`; `richCapR_keep` / **`capR_split`**: every slot of `richOS` reads its `w1v` cap, or is one of the new slots (two VCPU caps, `Thread tv`, device Untyped), or is a
  `tv` slot (`Null`);
* **`rich_bind_run`**: the words of the bound / run links of the root TCB, `tv`, `vb` and `vr` (`VcpuRelA.bind_v2t` /
  `bind_t2v` / `run_v2c` / `run_c2v` / `run_state` / `bind_run_disj` at these four objects).

Hypotheses: `BootLay1`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichStA
import Fl4ProofsA64.P3.VcpuRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section rd
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw

theorem richMem {b : U64} (hal : Aligned b) : bL.mem SR b = richFM nc (w1M kb ib nc r now mt sl uw) b :=
  BS.of_m _ _ _ hal
theorem w1vMem {b : U64} (hal : Aligned b) : bL.mem SV b = w1vFM nc (w1M kb ib nc r now mt sl uw) b :=
  BS.of_m _ _ _ hal

/-- A word of the rich witness: its value at an aligned address, and `0` at an unaligned one. -/
theorem richMem_val {b v : U64} (hA : Aligned b → richFM nc (w1M kb ib nc r now mt sl uw) b = v)
    (hU : ¬ Aligned b → v = 0#u64) : bL.mem SR b = v := by
  by_cases ha : Aligned b
  · exact (richMem ha).trans (hA ha)
  · exact (BS.m_un _ ha).trans (hU ha).symm

/-- Two rich-witness words agree when their raw maps agree on aligned addresses. -/
theorem richMem_keepEq {b : U64}
    (h : Aligned b → richFM nc (w1M kb ib nc r now mt sl uw) b = w1vFM nc (w1M kb ib nc r now mt sl uw) b) :
    bL.mem SR b = bL.mem SV b := BS.of_m_congr _ h

theorem richMem_S1 {b : U64}
    (h : Aligned b → richFM nc (w1M kb ib nc r now mt sl uw) b = w1M kb ib nc r now mt sl uw b) :
    bL.mem SR b = bL.mem (w1S kb ib nc r now mt sl uw) b := BS.of_m_congr _ h

theorem tvW_un {o : Nat} (h : o % 8 ≠ 0) : tvW o = 0#u64 := by
  unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem wa8 {x : U64} (h : x.val + 8 < 2 ^ 64) : (wa x 8#u64).val = x.val + 8 := by
  have e8 : (8#u64 : U64).val = 8 := by simp
  rw [wadd_val (by rw [e8]; omega), e8]

/-- A slot off every new range and off the root TCB's bound-VCPU word reads its `w1v` cap. -/
theorem richCapR_keep {x : U64} (h1 : x.val + 32 ≤ vcLo nc ∨ vcLo nc + 64 ≤ x.val)
    (h2 : x.val + 32 ≤ tsLo nc ∨ dvLo nc + 32 ≤ x.val) (h3 : x.val + 32 ≤ TVn ∨ TVn + 4096 ≤ x.val)
    (h4 : x.val + 32 ≤ VRn ∨ VRn + 4096 ≤ x.val) (h5 : x.val + 32 ≤ VBn ∨ VBn + 4096 ≤ x.val)
    (h6 : x.val + 32 ≤ RTb + 3664 ∨ RTb + 3664 + 8 ≤ x.val) (hw : x.val + 32 ≤ 2 ^ 64) :
    capA bst SR x = capA bst SV x := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w, capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv =
    CapRt.decodeF (bL.mem SV x).bv (bL.mem SV (wa x 8#u64)).bv
  rw [show bL.mem SR x = bL.mem SV x from BS.of_m_congr _ (fun _ =>
      richFM_keep (b := x) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)),
    show bL.mem SR (wa x 8#u64) = bL.mem SV (wa x 8#u64) from BS.of_m_congr _ (fun _ =>
      richFM_keep (b := wa x 8#u64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]

/-- **A new VCPU slot's cap.** -/
theorem capR_vc {x : U64} {k : Nat} (hk : k < 2) (hx : x.val = vcLo nc + 32 * k) (hw : x.val + 32 ≤ 2 ^ 64) :
    capA bst SR x = vcC k := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv = _
  have a0 : Aligned x := by show x.val % 8 = 0; omega
  have a1 : Aligned (wa x 8#u64) := by show (wa x 8#u64).val % 8 = 0; rw [h8]; omega
  rw [richMem a0, richMem a1, richFM_vc (d := 32 * k + 0) (by omega) (by omega),
    richFM_vc (d := 32 * k + 8) (by omega) (by omega)]
  have w0 : vcSlotW (32 * k + 0) = encW0 (vcC k) := by
    unfold vcSlotW; rw [if_pos (by omega), show (32 * k + 0) / 32 = k by omega]
  have w1 : vcSlotW (32 * k + 8) = encW1 (vcC k) := by
    unfold vcSlotW; rw [if_neg (by omega), if_pos (by omega), show (32 * k + 8) / 32 = k by omega]
  rw [w0, w1]
  exact vcC_dec k

/-- **The `Thread tv` slot's cap.** -/
theorem capR_ts {x : U64} (hx : x.val = tsLo nc) (hw : x.val + 32 ≤ 2 ^ 64) : capA bst SR x = tvC := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv = _
  have a0 : Aligned x := by show x.val % 8 = 0; omega
  have a1 : Aligned (wa x 8#u64) := by show (wa x 8#u64).val % 8 = 0; rw [h8]; omega
  rw [richMem a0, richMem a1, richFM_ts (d := 0) (by omega) (by omega), richFM_ts (d := 8) (by omega) (by omega)]
  unfold tsSlotW
  rw [if_pos rfl, if_neg (by omega), if_pos rfl]
  exact tvC_dec

/-- **The device slot's cap.** -/
theorem capR_dv {x : U64} (hx : x.val = dvLo nc) (hw : x.val + 32 ≤ 2 ^ 64) : capA bst SR x = devC := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv = _
  have a0 : Aligned x := by show x.val % 8 = 0; omega
  have a1 : Aligned (wa x 8#u64) := by show (wa x 8#u64).val % 8 = 0; rw [h8]; omega
  rw [richMem a0, richMem a1, richFM_dv (d := 0) (by omega) (by omega), richFM_dv (d := 8) (by omega) (by omega)]
  unfold devSlotW
  rw [if_pos rfl, if_neg (by omega), if_pos rfl]
  exact devC_dec

/-- **A `tv` slot is `Null`.** -/
theorem capR_tv {x : U64} {i : Nat} (hnc : nc ≤ 128) (hi : i < 7) (hx : x.val = TVn + 32 * i) : capA bst SR x = .Null := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv = _
  have a0 : Aligned x := by show x.val % 8 = 0; omega
  have a1 : Aligned (wa x 8#u64) := by show (wa x 8#u64).val % 8 = 0; rw [h8]; omega
  rw [richMem a0, richMem a1, richFM_tv (o := 32 * i) hnc (by omega) (by omega),
    richFM_tv (o := 32 * i + 8) hnc (by omega) (by omega)]
  have z : ∀ o, o < 224 → tvW o = 0#u64 := fun o ho => by
    unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [z _ (by omega), z _ (by omega)]
  rfl

/-- Where the slots of `w1OS` lie (`w1v`'s `osV_loc`). -/
theorem osR_loc (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    x.val + 32 ≤ RRn ∨ (18446604435733233664 ≤ x.val ∧ x.val + 32 ≤ 18446604435733233664 + 224) ∨
      ∃ i, i < 8192 ∧ x.val = RRn + 32 * i :=
  osV_loc P hx

/-- **Every slot of `richOS` reads its `w1v` cap, or is a new VCPU / device slot, or is a `Null` slot of `tv`.** -/
theorem capR_split (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst SV x) ∨
      (∃ k, k < 2 ∧ x.val = vcLo nc + 32 * k ∧ capA bst SR x = vcC k) ∨
      (x.val = dvLo nc ∧ capA bst SR x = devC) ∨
      (∃ i : Nat, i < 7 ∧ x.val = TVn + 32 * i ∧ capA bst SR x = .Null) ∨
      (x.val = tsLo nc ∧ capA bst SR x = tvC) := by
  have h128 : nc ≤ 128 := P.w0.nc128
  rcases hx with hx | ⟨i, hi, e⟩
  · rcases osR_loc P hx with h | ⟨h1, h2⟩ | ⟨i, hi, e⟩
    · exact Or.inl ⟨hx, richCapR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inl ⟨hx, richCapR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · by_cases h1 : 58 + nc ≤ i ∧ i < 60 + nc
      · exact Or.inr (Or.inl ⟨i - (58 + nc), by omega, by omega, capR_vc (by omega) (by omega) (by omega)⟩)
      by_cases h3 : i = 62 + nc
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, capR_ts (by omega) (by omega)⟩)))
      by_cases h2 : i = 63 + nc
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, capR_dv (by omega) (by omega)⟩))
      exact Or.inl ⟨hx, richCapR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · have hv : x.val = TVn + 32 * i.val := by
      rw [e]
      have := slotIdx_val (t := bwv TVn) (by rw [vTV]; norm_num) (i := i) (by omega)
      rw [this, vTV]; omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, hi, hv, capR_tv h128 hi hv⟩)))

/-! ## The bound / run links -/

theorem wal {t : U64} {k : Nat} {y : U64} (hy : y.val = k) (ht : t.val + k < 2 ^ 64) : (wa t y).val = t.val + k :=
  wa_lit hy ht

/-- The root TCB's `+3664` word names `vb`. -/
theorem rich_rt_bind (hnc : nc ≤ 128) : bL.mem SR (wa (bwv RTb) 3664#u64) = bwv VBn := by
  have h := wal (t := bwv RTb) (y := 3664#u64) (k := 3664) rfl (by rw [vRT']; norm_num)
  rw [richMem (by show (wa (bwv RTb) 3664#u64).val % 8 = 0; rw [h, vRT'])]; exact richFM_rt hnc (by rw [h, vRT'])

/-- The root TCB's `RUN_VCPU` word is `0`. -/
theorem rich_rt_run (P : BootLay1 kb ib nc) : bL.mem SR (runVcpuA (bwv RTb)) = 0#u64 := by
  have h : (runVcpuA (bwv RTb)).val = RTb + 3672 := by
    unfold runVcpuA; rw [wal (y := 3672#u64) (k := 3672) rfl (by rw [vRT']; norm_num), vRT']
  have h128 : nc ≤ 128 := P.w0.nc128
  have hk := P.kbR
  rw [richMem (by show (runVcpuA (bwv RTb)).val % 8 = 0; rw [h]), richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold w1vFM
  rw [if_neg (by omega)]
  unfold w1vM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [w1M_root (o := 409600 + 3672) P (by norm_num) (by omega)]
  simp [rootW, rtW]

/-- `tv`'s `RUN_VCPU` word names `vr`. -/
theorem rich_tv_run (hnc : nc ≤ 128) : bL.mem SR (runVcpuA (bwv TVn)) = bwv VRn := by
  have h : (runVcpuA (bwv TVn)).val = TVn + 3672 := by
    unfold runVcpuA; rw [wal (y := 3672#u64) (k := 3672) rfl (by rw [vTV]; norm_num), vTV]
  rw [richMem (by show (runVcpuA (bwv TVn)).val % 8 = 0; rw [h]), richFM_tv (o := 3672) hnc (by norm_num) h]
  unfold tvW; simp

/-- `tv` has no bound VCPU. -/
theorem rich_tv_bind (hnc : nc ≤ 128) : bL.mem SR (wa (bwv TVn) 3664#u64) = 0#u64 := by
  have h : (wa (bwv TVn) 3664#u64).val = TVn + 3664 := by
    rw [wal (y := 3664#u64) (k := 3664) rfl (by rw [vTV]; norm_num), vTV]
  rw [richMem (by show (wa (bwv TVn) 3664#u64).val % 8 = 0; rw [h]), richFM_tv (o := 3664) hnc (by norm_num) h]
  unfold tvW; simp

/-- `tv` is `TS_RUNNING_VM`. -/
theorem rich_tv_state (hnc : nc ≤ 128) : bL.mem SR (stA (bwv TVn)) = sched.TS_RUNNING_VM := by
  rw [Fl4ProofsA64.P3.Vcpu.stA_eq_wa]
  have h : (wa (bwv TVn) 3328#u64).val = TVn + 3328 := by
    rw [wal (y := 3328#u64) (k := 3328) rfl (by rw [vTV]; norm_num), vTV]
  rw [richMem (by show (wa (bwv TVn) 3328#u64).val % 8 = 0; rw [h]), richFM_tv (o := 3328) hnc (by norm_num) h]
  unfold tvW; simp
  apply UScalar.eq_of_val_eq
  rw [Fl4ProofsA64.P0.Consts.sched.TS_RUNNING_VM.val_eq]; rfl

/-- `vr`'s run caller is `tv`; its `TCB` word is `0`. -/
theorem rich_vr_caller (hnc : nc ≤ 128) : bL.mem SR (wa (bwv VRn) 24#u64) = bwv TVn := by
  have h : (wa (bwv VRn) 24#u64).val = VRn + 24 := by
    rw [wal (y := 24#u64) (k := 24) rfl (by rw [vVR]; norm_num), vVR]
  rw [richMem (by show (wa (bwv VRn) 24#u64).val % 8 = 0; rw [h]), richFM_vr (o := 24) hnc (by norm_num) h]
  unfold vrW; simp

theorem rich_vr_tcb (hnc : nc ≤ 128) : bL.mem SR (bwv VRn) = 0#u64 := by
  rw [richMem (by show (bwv VRn).val % 8 = 0; rw [vVR]), richFM_vr (o := 0) hnc (by norm_num) (by rw [vVR])]
  unfold vrW; simp

/-- `vb`'s `TCB` word is the root TCB. -/
theorem rich_vb_tcb (hnc : nc ≤ 128) : bL.mem SR (bwv VBn) = bwv RTb := by
  rw [richMem (by show (bwv VBn).val % 8 = 0; rw [vVB]), richFM_vb (o := 0) hnc (by norm_num) (by rw [vVB])]
  unfold vbW; simp

end rd

end

end Fl4ProofsA64.P3.Wit
