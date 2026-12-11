/-
P3 (aarch64, A64 P7, line `rich`, E1-sys part 3): **`SysL` at `w1r`, the assembly.**

The rest of `BootSysL1.lean`'s `w1_*` items over `richH` / `richOS` / `richS` (the new objects `tv`, the VCPUs, the Large
frame, the Stage-2 / window / table pages; the new caps in root slots `53 + nc … 59 + nc`, `62 + nc`, `63 + nc`):
`rich_utRev`, `rich_vu`, `rich_uz`, `rich_zf`, `rich_ksOff`, `rich_coverZ`, `rich_utRV` (the RAM untyped and the
device untyped), `rich_frameOK` / `rich_frOff` (the `Large` frame at `FRn` is an exact `other 21` object, off every
slot), `rich_liveNamed` (`tv` is named by root slot `62 + nc`), `rich_validReplies`, `rich_a64Layout`, then
`rich_sysZ` and **`rich_sysL`**. The cap-local fields (`CnOmega`, `BufHold`, `IdP`, `ScCapP`, `CtOff`, `EptSlot`,
`IpcAl`) and `MdbST` are `A64WitRichSysLA`'s.
-/
import Fl4ProofsA64.P3.A64WitRichSysLA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

theorem rootCap_buf : RootCap bufC := by unfold bufC; rcap

/-- What every `w1r` slot's cap is, for frames. -/
structure RichFr (c : capability.Cap) : Prop where
  fr : ∀ p sz rt dv x1 x2 x3 x4, c = .Frame p sz rt dv x1 x2 x3 x4 →
    (sz = .Small ∧ FrPg p.val) ∨ (p = bwv FRn ∧ sz = .Large)

theorem richFr_root {c : capability.Cap} (h : RootCap c) : RichFr c :=
  ⟨fun p sz rt dv x1 x2 x3 x4 e => Or.inl (h.fr p sz rt dv x1 x2 x3 x4 e)⟩

theorem richFr_newC (k : Nat) : RichFr (newC k) := by
  unfold newC
  refine ⟨fun p sz rt dv x1 x2 x3 x4 e => ?_⟩
  split_ifs at e <;> first | (cases e; done) | (cases e; exact Or.inr ⟨rfl, rfl⟩)

theorem richFr_rcapOf (nc i : Nat) : RichFr (rcapOf nc i) := by
  unfold rcapOf
  split_ifs
  · exact richFr_newC _
  · exact ⟨fun p sz rt dv x1 x2 x3 x4 e => by unfold vcC at e; split_ifs at e <;> cases e⟩
  · exact ⟨fun p sz rt dv x1 x2 x3 x4 e => by unfold tvC at e; cases e⟩
  · exact ⟨fun p sz rt dv x1 x2 x3 x4 e => by unfold devC at e; cases e⟩
  · exact richFr_root (rootCap_of nc i)

section sl
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "SR" => richS kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "HR" => richH kb ib nc
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OSR" => richOS kb ib nc

theorem rs_osR {i : Nat} (hi : i < 8192) : rs i ∈ OSR := Or.inl (slot_os hi)

theorem capR_rs_old {i : Nat} (hi : i < 8192) (h : rcapOf nc i = capOf nc i) : capA bst SR (rs i) = capOf nc i := by
  rw [rich_cap_rs_sl P hi, h]

/-- Every `w1r` slot's cap, for frames. -/
theorem rich_fr {y : U64} (hy : y ∈ OSR) : RichFr (capA bst SR y) := by
  rcases rich_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact richFr_root rootCap_null
  · exact richFr_rcapOf nc i
  · exact richFr_root (rootCap_of nc 2)
  · exact richFr_root (rootCap_of nc 3)
  · exact richFr_root rootCap_buf
  · exact richFr_root rootCap_null

/-- **No `w1r` object meets the RAM untyped's region.** -/
theorem rich_offUT {q : U64} {k : HKind} (h : HR q = some k) :
    q.val + 2 ^ k.bits ≤ UTb ∨ UTb + 1048576 ≤ q.val := by
  rcases rich_kind P h with ⟨g, -⟩ | g
  · rcases newH_cases g with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      (simp only [HKind.bits]; omega)
  · exact w1H_offUT P g

/-! ## `SysZ` -/

/-- **`UtRev` at `w1r`**: both untypeds' slots have `NEXT = REVOCABLE | FIRST_BADGED`. -/
theorem rich_utRev : UtRev bst OSR SR := by
  intro u hu hut
  obtain ⟨p, b, i, d, h⟩ := isUt_ex _ hut
  have h128 := P.w0.nc128
  rw [revocable_eqA]
  have hb : ((bwv (3 * P48b) &&& RVB) != 0#u64) = true := by decide
  rcases rich_ut_sl P hu h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have hc := rich_cap_rs_sl P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (i := 52 + nc) (by omega)
    rw [rcapOf_lt (by omega), h] at hc
    obtain ⟨-, h0⟩ := capOf_ne (nc := nc) (i := 52 + nc) (by rw [← hc]; exact fun e => by cases e)
    rw [rs_old_mem (i := 52 + nc) (by omega) (Or.inl (by omega)) h128 (K := 24#u64) (Or.inr (by simp)),
      rs_md P (i := 52 + nc) (by omega) (k := 24) rfl (by omega) (by omega)]
    unfold mdbR
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hb]
  · have v24 : (wa (rs (63 + nc)) 24#u64).val = RRb + 32 * (63 + nc) + 24 := by
      have hi8 : 63 + nc < 8192 := by omega
      rw [wadd_val (by rw [rs_val hi8]; simp; omega), rs_val hi8]; simp
    rw [richMem (by show (wa (rs (63 + nc)) 24#u64).val % 8 = 0; rw [v24]; omega), richFM_dv (b := wa (rs (63 + nc)) 24#u64) (d := 24) (by omega) (by omega), devSlotW_24, hb]

/-- **`ValidUntypedA` at `w1r`.** -/
theorem rich_vu : ValidUntypedA bst HR OSR SR := by
  intro u hu p b i h q k hq
  rcases rich_ut_sl P hu h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, -, -, -, hd⟩
  · have := rich_offUT P hq
    rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl, show (0#u64 : U64).val = 0 from rfl]
    omega
  · exact absurd hd (by decide)

/-- **`UtZeroA` at `w1r`**: the RAM untyped's memory is zero (every new word lies elsewhere). -/
theorem rich_uz : UtZeroA bst OSR SR := by
  intro u hu p b i h a _ h1 h2
  rcases rich_ut_sl P hu h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, -, -, -, hd⟩
  · rw [vUT, show (0#u64 : U64).val = 0 from rfl] at h1
    rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl] at h2
    have := P.kbR; have := P.ibR; have := P.w0.nc0; have := P.w0.nc128
    rw [richMemR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    by_cases hal : Aligned a
    swap; exact BS.m_un _ hal
    show (w1S kb ib nc r now mt sl uw).m a = 0#u64
    rw [w1S_m hal]
    unfold w1M bootM
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  · exact absurd hd (by decide)

/-- **`ZombiesFinal` at `w1r`** (no `Zombie`). -/
theorem rich_zf : ZombiesFinal bst OSR SR := fun _ hz p t n h => absurd h ((rich_capK P hz).nz p t n)

/-- **`KsOffA` at `w1r`.** -/
theorem rich_ksOff : KsOffA bst (bootCs nc) OSR SR := by
  intro u hu p b i h
  rcases rich_ut_sl P hu h with ⟨-, rfl, rfl, -, -⟩ | ⟨-, -, -, -, hd⟩
  · have := P.kbR; have := P.w0.nc128
    refine ⟨fun c hc => Or.inl ?_, Or.inl ?_⟩
    · have hc' : c.val < nc := hc
      show kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv UTb).val
      rw [vUT]; omega
    · show kb.val + 788736 ≤ (bwv UTb).val
      rw [vUT]; omega
  · exact absurd hd (by decide)

/-- A root TCB slot `k < 7` is covered by the thread cap of root slot 1. -/
theorem cov_tsR {k : U64} (hk : k.val < 7) : ∃ z ∈ OSR, CovZ (capA bst SR z) (ts k) := by
  have hv := ts_val hk
  refine ⟨rs 1, rs_osR P (by omega), ?_⟩
  rw [rich_cap_rs_sl P (i := 1) (by omega), rcapOf_lt (by omega), cap1]
  exact ⟨covBy_ofA (ptrA_of rfl) (sz_th _) bw_two12 (by omega) (by rw [vRT]; norm_num) (physA_of rfl) rfl
      (by rw [vRT, hv]; omega) (by rw [vRT, hv]; omega), (fun _ _ _ e => by cases e),
    Or.inr (Or.inl ⟨_, rfl, by rw [vRT, hv]; omega⟩)⟩

/-- **`CoverZ` at `w1r`**: root CNode slots by the CNode cap (slot 2), root TCB slots by the thread cap (slot 1);
`tv`'s slots are `Null`. -/
theorem rich_coverZ : CoverZ bst OSR SR := by
  intro y hy _ hn
  rcases rich_capS P hy with h | ⟨i, hi, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨i, -, -, rfl, h⟩
  · exact absurd h hn
  · have hv := rs_val hi
    refine ⟨rs 2, rs_osR P (by omega), ?_⟩
    rw [rich_cap_rs_sl P (i := 2) (by omega), rcapOf_lt (by omega), cap2]
    exact ⟨covBy_ofA (ptrA_of rfl) (sz_cn _ _ _) bw_two18 (by omega) (by rw [vRR]; norm_num) (physA_of rfl) rfl
        (by rw [vRR, hv]; omega) (by rw [vRR, hv]; omega), (fun _ _ _ e => by cases e),
      Or.inl ⟨_, _, _, _, rfl⟩⟩
  · exact cov_tsR P (by simp)
  · exact cov_tsR P (by simp)
  · exact cov_tsR P (by simp)
  · exact absurd h hn

/-- **`UtRV` at `w1r`**: both untypeds are aligned; the RAM one meets no heap object. -/
theorem rich_utRV : UtRV bst HR OSR SR := by
  intro y hy p sb fi dev h
  rcases rich_ut_sl P hy h with ⟨-, rfl, rfl, -, rfl⟩ | ⟨-, rfl, rfl, -, rfl⟩
  · rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl]
    refine ⟨⟨by norm_num, by decide, by decide⟩, fun _ q k hq hm => ?_⟩
    exfalso
    have := rich_offUT P hq
    unfold MeetsR at hm
    omega
  · rw [vDV]
    exact ⟨⟨by norm_num, by decide, by decide⟩, fun hd => absurd hd (by decide)⟩

/-- **`FrameOK` at `w1r`**: the `Large` frame is the exact `other 21` object at `FRn`. -/
theorem rich_frameOK : FrameOK bst HR OSR SR := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hb
  rcases (rich_fr P hy).fr _ _ _ _ _ _ _ _ hc with ⟨rfl, hF⟩ | ⟨rfl, rfl⟩
  · exact FrAt.ofObj (by rw [small_bits hb]; exact richH_of_w1 P (frPg_obj hF))
  · have : bits = 21#u64 := (okinj hb).symm
    subst this
    exact FrAt.ofObj (by rw [show (21#u64 : U64).val = 21 from rfl]; exact richH_new (by simp [newH, vFR]))

/-- **`SysZ` at `w1r`.** -/
theorem rich_sysZ : SysZ bst HR (bootCs nc) OSR SR :=
  ⟨⟨⟨rich_mdbST P, rich_utRev P, rich_vu P, rich_uz P, (rich_coverZ P).toA⟩, rich_zf P, rich_ksOff P⟩,
    rich_frameOK P, rich_coverZ P, rich_utRV P⟩

/-! ## Liveness, replies, layout, frames -/

/-- **`LiveNamed` at `w1r`** over the idle area: `tv` is named by root slot `62 + nc`, the root TCB by slot 1, the root SC
by slot 14. -/
theorem rich_liveNamed (Cs : Set U64) : LiveNamed bst HR Cs OSR ib.val (ib.val + nc * 8192) SR := by
  intro q k hq hl hn
  have := P.kbR; have := P.ibR; have h128 := P.w0.nc128
  rcases rich_kind P hq with ⟨g, -⟩ | g
  · rcases newH_cases g with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · obtain rfl : q = bwv TVn := UScalar.eq_of_val_eq (by rw [e, vTV])
      refine ⟨rs (62 + nc), rs_osR P (by omega), ?_⟩
      rw [rich_cap_rs_sl P (i := 62 + nc) (by omega)]
      unfold rcapOf
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      have ep : ptrA tvC = bwv TVn := ptrA_of rfl
      refine ⟨RngKeyA.thread _, by rw [ep, vTV], by rw [ep, vTV]; simp only [HKind.bits, bw_two12]; omega,
        by unfold tvC; simp [kindA], rfl⟩
    all_goals exact (liveQ_other hq hl).elim
  · rcases w1H_pos P g with ⟨g, -⟩ | ⟨-, rfl⟩ | ⟨e, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨e, rfl⟩ | ⟨-, rfl⟩
    · rcases bootH_pos P.w0 g with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, -⟩ | ⟨e, -⟩⟩
      · exact (liveQ_other hq hl).elim
      · exact (hn ⟨by omega, by omega⟩).elim
      · exact (hn ⟨by omega, by omega⟩).elim
    · exact (liveQ_other hq hl).elim
    · obtain rfl := rtEq e
      refine ⟨rs 1, rs_osR P (by omega), ?_⟩
      rw [rich_cap_rs_sl P (i := 1) (by omega), rcapOf_lt (by omega), cap1]
      have ep : ptrA (.Thread (bwv RTb)) = bwv RTb := ptrA_of rfl
      refine ⟨RngKeyA.thread _, by rw [ep], by rw [ep, vRT]; simp only [HKind.bits, bw_two12]; omega,
        by simp [kindA], rfl⟩
    · exact (liveQ_other hq hl).elim
    · obtain rfl : q = bwv SCb := UScalar.eq_of_val_eq (by rw [e, vSC])
      refine ⟨rs 14, rs_osR P (by omega), ?_⟩
      rw [rich_cap_rs_sl P (i := 14) (by omega), rcapOf_lt (by omega), cap14]
      have ep : ptrA (.SchedContext (bwv SCb) 7#u64) = bwv SCb := ptrA_of rfl
      refine ⟨RngKeyA.sc _ _, by rw [ep], by rw [ep, vSC]; simp only [HKind.bits, bw_two7]; omega,
        by simp [kindA], rfl⟩
    · exact (liveQ_other hq hl).elim

/-- **`ValidReplies` at `w1r`**: no reply, every SC's reply stack empty. -/
theorem rich_validReplies : ValidReplies bst HR SR :=
  ValidReplies.empty (fun _ h => noRp_r P h) (fun _ hc => r_scReply P hc)

/-- **`A64Layout` at `w1r`** over the idle area. -/
theorem rich_a64Layout : A64Layout bst HR OSR ib.val (ib.val + nc * 8192) SR := by
  have := P.kbR; have := P.ibR; have := P.w0.nc0; have h128 := P.w0.nc128
  have hI := w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hS := w1_idleScV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hid : bL.idleW S1 ∈ (H1).tcbs := w1_idleT P (bootH_tcbs (idle1_mem P))
  have hI' : (bL.idleW SR).val = ib.val := by rw [idle_r P]; exact hI
  have hS' : (bL.mem SR (scA (bL.idleW SR))).val = ib.val + 4096 := by rw [idle_r P, r_sc_old P hid]; exact hS
  refine ⟨richH_zero P, P.w0.kbw, by rw [hI']; omega, by rw [hS']; omega, fun u hu p b i h => ?_,
    fun u hu p b i h => ?_, fun o ho y hy ⟨g1, g2⟩ => ?_⟩
  · rcases rich_ut_sl P hu h with ⟨-, rfl, rfl, -, -⟩ | ⟨-, -, -, -, hd⟩
    · left; rw [vUT]; omega
    · exact absurd hd (by decide)
  · rcases rich_ut_sl P hu h with ⟨-, rfl, -, -, -⟩ | ⟨-, -, -, -, hd⟩
    · rw [vUT]; norm_num
    · exact absurd hd (by decide)
  · have hk := P.w0.kbw; have hA := P.w0.apart; have hw := P.w0.ibw
    have hv : (wa (bL.ksb SR) o).val = kb.val + o.val := wadd_val (x := kb) (by omega)
    rcases hy with hy | ⟨i, hi, rfl⟩
    · rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨i, hi, -, ey⟩ | ⟨i, hi, ey⟩ | ⟨j, hj, -, ey⟩
      · have : (c + 1) * 8192 ≤ nc * 8192 := Nat.mul_le_mul_right _ hc
        omega
      all_goals omega
    · have := tvslot_val hi; omega

/-- **`FrOff` at `w1r`**: every frame cap's page is off the `OS` slots, the nodes and the globals. -/
theorem rich_frOff : FrOff bst (bootCs nc) OSR (LawfulStore.ksb (st := bst) SR) SR := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hbits
  have := P.kbR; have := P.ibR; have := P.w0.nc128; have := P.w0.apart
  rcases (rich_fr P hy).fr _ _ _ _ _ _ _ _ hc with ⟨rfl, hF⟩ | ⟨rfl, rfl⟩
  · rw [small_bits hbits, bw_two12]
    unfold FrPg at hF
    refine ⟨fun y' hy' => ?_, fun c hc => ?_, ?_⟩
    · rcases hy' with hy' | ⟨i, hi, rfl⟩
      · rcases w1OS_val P hy' with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ |
          ⟨j, hj, -, ex⟩ <;>
          rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
      · have := tvslot_val hi
        rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
    · have hc' : c.val < nc := hc
      show kb.val + 223488 + c.val * 4288 + 4288 ≤ ptr.val ∨ _
      left; rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
    · show kb.val + 223488 ≤ ptr.val ∨ _
      left; rcases hF with ⟨f1, f2, -⟩ | e | e | e <;> omega
  · have e21 : bits = 21#u64 := (okinj hbits).symm
    subst e21
    have v21 : (21#u64 : U64).val = 21 := rfl
    rw [vFR, v21]
    refine ⟨fun y' hy' => ?_, fun c hc => ?_, ?_⟩
    · rcases hy' with hy' | ⟨i, hi, rfl⟩
      · rcases w1OS_val P hy' with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ |
          ⟨j, hj, -, ex⟩ <;> omega
      · have := tvslot_val hi
        have := lay_new
        omega
    · have hc' : c.val < nc := hc
      show kb.val + 223488 + c.val * 4288 + 4288 ≤ FRn ∨ _
      left; omega
    · show kb.val + 223488 ≤ FRn ∨ _
      left; omega

/-! ## The bundle -/

/-- **`SysL` at `w1r`**, at the cores `bootCs nc`, over the idle area `[ib, ib + 8192·nc)`. -/
theorem rich_sysL : SysL bst HR (bootCs nc) OSR ib.val (ib.val + nc * 8192) SR :=
  ⟨rich_sysZ P, rich_liveNamed P _, rich_validReplies P, rich_a64Layout P, rich_cnOmega P, rich_bufHold P,
    rich_idP P, rich_scCap P, rich_ctOff P, rich_frOff P, rich_ept P, rich_ipcAl P⟩

end sl

end

end Fl4ProofsA64.P3.Wit
