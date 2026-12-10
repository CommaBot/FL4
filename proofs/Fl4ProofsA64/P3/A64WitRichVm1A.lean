/-
P3 (aarch64, A64 P6 guest-A, Wave-11 slot 3, E4/E11 stage 1 spike): **the root-as-guest store `rwvm_*` over the post-`schedule` rich state.**

`vcpu_enter_run_vm_stage3A` (`P3/Stage3T3ArmsVcpuRunA`) needs a caller with no bound VCPU and no run link, and a VCPU with no run
caller. At `w1r`'s post-`schedule` state `S2 = richWS …` the root TCB is bound to `vb` (`root + 3664 = vb`, `vb + 0 = root`), so the
overlay first **unbinds** (`rwvmUbS`: `root + 3664 := 0`, `vb + 0 := 0`) and then **enters the run** (`rwvmVmS`: `vb + RUN_CALLER := root`,
`+ RUN_OFFSET := a0`, `+ RUN_OUT_MASK := a2`, `root + RUN_VCPU := vb`). Both are `bL.wr` chains (`rwvmUbS_eq`).

Proved here (the word-level premises of `vcpu_enter_run_vm_stage3A` at the unbound state): `rwvm_hrc0`, `rwvm_htv0`, `rwvm_hrv0`,
`rwvm_hsc`, `rwvm_hrm`, `rwvm_hiq`, `rwvm_hNotRel`; and `rwvm_vc_al`, the `al` field of `VcPlacedA` at `richWZA`.
Not here (stage 2): the record `JStage3A` at the unbound state, `VcpuRec6A`, the `VcPlacedA` disjointness fields, `hvc_live`.

Hypotheses: none beyond `lay1`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitRichRdA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "H1" => richH KB IB 1
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw

/-! ## The overlay -/

/-- **Unbind `root ↔ vb`**: `root + 3664 := 0`, `vb + 0 := 0`. -/
def rwvmUbS (S : BS) : BS := bL.wr (bL.wr S (wa (bwv RTb) 3664#u64) 0#u64) (bwv VBn) 0#u64

theorem rwvmUbS_eq (S : BS) :
    rwvmUbS S = bL.wr (bL.wr S (wa (bwv RTb) 3664#u64) 0#u64) (bwv VBn) 0#u64 := rfl

/-- **The run link words** (`vcpu_enter_run_vm`'s four writes, `decode_run` steps 3–4 before `set_stage2_root`). -/
def rwvmVmS (S : BS) (a0 a2 : U64) : BS :=
  bL.wr (bL.wr (bL.wr (bL.wr S (wa (bwv VBn) vcpu.RUN_CALLER) (bwv RTb))
    (wa (bwv VBn) vcpu.RUN_OFFSET) a0) (wa (bwv VBn) vcpu.RUN_OUT_MASK) a2) (runVcpuA (bwv RTb)) (bwv VBn)

theorem rwvmVmS_eq (S : BS) (a0 a2 : U64) :
    rwvmVmS S a0 a2 = bL.wr (bL.wr (bL.wr (bL.wr S (wa (bwv VBn) vcpu.RUN_CALLER) (bwv RTb))
      (wa (bwv VBn) vcpu.RUN_OFFSET) a0) (wa (bwv VBn) vcpu.RUN_OUT_MASK) a2) (runVcpuA (bwv RTb)) (bwv VBn) := rfl

/-! ## Words off the two unbind writes -/

theorem rwvm_rtv {o : U64} {k : Nat} (hk : o.val = k) (h : k < 4096) : (wa (bwv RTb) o).val = RTb + k := by
  rw [fldV rtMem1 (by omega), vRT', hk]

theorem rwvm_vbv {o : U64} {k : Nat} (hk : o.val = k) (h : k < 4096) : (wa (bwv VBn) o).val = VBn + k := by
  have := wal (t := bwv VBn) (y := o) (k := k) hk (by rw [vVB]; omega)
  rw [this, vVB]

theorem rwvmUb_keep' (S : BS) {b : U64} (h1 : b.val ≠ RTb + 3664) (h2 : b.val ≠ VBn) :
    (rwvmUbS S).m b = S.m b := by
  have a1 : b ≠ wa (bwv RTb) 3664#u64 := fun e => h1 (by rw [e]; exact rwvm_rtv rfl (by omega))
  have a2 : b ≠ bwv VBn := fun e => h2 (by rw [e, vVB])
  unfold rwvmUbS
  show ((S.wr _ _).wr _ _).m b = S.m b
  rw [BS.wr_m_ne _ _ _ a2, BS.wr_m_ne _ _ _ a1]

theorem rwvmUb_keep {b : U64} (h1 : b.val ≠ RTb + 3664) (h2 : b.val ≠ VBn) :
    bL.mem (rwvmUbS S2) b = bL.mem S2 b := rwvmUb_keep' S2 h1 h2

theorem rwvmUb_rt (S : BS) : (rwvmUbS S).m (wa (bwv RTb) 3664#u64) = 0#u64 := by
  have v := rwvm_rtv (o := 3664#u64) (k := 3664) rfl (by omega)
  have ne : wa (bwv RTb) 3664#u64 ≠ bwv VBn := fun e => by
    have := congrArg UScalar.val e; rw [v, vVB] at this; omega
  unfold rwvmUbS
  show ((S.wr _ _).wr _ _).m _ = _
  rw [BS.wr_m_ne _ _ _ ne]
  exact BS.wr_m_self _ _ (by show (wa (bwv RTb) 3664#u64).val % 8 = 0; rw [v])

/-- A word of a TCB, off the root registers, `S2` agrees with `S1`; `vb`'s words are `vbW`. -/
theorem rwvm_hrc0 : bL.mem (rwvmUbS S2) (wa (bwv VBn) 24#u64) = 0#u64 := by
  have v := rwvm_vbv (o := 24#u64) (k := 24) rfl (by omega)
  rw [rwvmUb_keep (by rw [v]; omega) (by rw [v]; omega)]
  rw [ks_keep (Or.inr (Or.inr (by rw [v]; omega)))]
  have hb : (wa (bwv VBn) 24#u64).val = VBn + 24 := v
  rw [richMem (by show (wa (bwv VBn) 24#u64).val % 8 = 0; rw [hb]), richFM_vb (nc := 1) (by norm_num) (o := 24) (by norm_num) hb]
  simp [vbW]

theorem rwvm_htv0 : bL.mem (rwvmUbS S2) (wa (bwv RTb) 3664#u64) = 0#u64 := rwvmUb_rt S2

theorem rwvm_hrv0 : bL.mem (rwvmUbS S2) (runVcpuA (bwv RTb)) = 0#u64 := by
  have v : (runVcpuA (bwv RTb)).val = RTb + 3672 := by unfold runVcpuA; exact rwvm_rtv rfl (by omega)
  rw [rwvmUb_keep (by rw [v]; omega) (by rw [v]; omega), ks_keep (Or.inr (Or.inr (by rw [v]; omega)))]
  exact rich_rt_run lay1

theorem rwvm_hsc : bL.mem (rwvmUbS S2) (scA (bwv RTb)) ≠ 0#u64 := by
  have v : (scA (bwv RTb)).val = RTb + 3464 := by unfold scA; exact rwvm_rtv rfl (by omega)
  rw [rwvmUb_keep (by rw [v]; omega) (by rw [v]; omega), scA2 rtMem1, rt_scA1]
  intro h
  have := congrArg UScalar.val h
  have h0 : (0#u64 : U64).val = 0 := rfl
  rw [vSC, h0] at this
  omega

theorem rwvm_hrm : bL.rmax (rwvmUbS S2) (bL.mem (rwvmUbS S2) (scA (bwv RTb))) ≠ 0#u64 := by
  have v : (scA (bwv RTb)).val = RTb + 3464 := by unfold scA; exact rwvm_rtv rfl (by omega)
  rw [rwvmUb_keep (by rw [v]; omega) (by rw [v]; omega), scA2 rtMem1, rt_scA1]
  have hm : bL.mem (rwvmUbS S2) (maxA (bwv SCb)) = bL.mem S1 (maxA (bwv SCb)) := by
    have hv : (maxA (bwv SCb)).val = SCb + (layout.sc.REFILL_MAX).val := by
      unfold maxA; rw [wa_valm, vSC]; exact Nat.mod_eq_of_lt (by simp [layout.sc.REFILL_MAX] <;> omega)
    have hl : (layout.sc.REFILL_MAX).val < 128 := by simp [layout.sc.REFILL_MAX]
    rw [rwvmUb_keep (by rw [hv]; omega) (by rw [hv]; omega)]
    exact scW_keep rsc1 hl
  have h := ((rich_scsok (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1).act (bwv SCb) rsc1).1 rsc1
  exact fun e => h (by rw [show bL.rmax S1 (bwv SCb) = bL.mem S1 (maxA (bwv SCb)) from rfl, ← hm]; exact e)

theorem rwvm_hiq : (bL.mem (rwvmUbS S2) (inqA (bwv RTb)) &&& sched.Q_RELEASE) = 0#u64 := by
  have v : (inqA (bwv RTb)).val = RTb + 3592 := by unfold inqA; exact rwvm_rtv rfl (by omega)
  rw [rwvmUb_keep (by rw [v]; omega) (by rw [v]; omega), inqA2 rtMem1]
  have : bL.mem S1 (inqA (bwv RTb)) = 0#u64 :=
    (rt_word (o := 3592#u64) (k := 3592) (by simp) (by omega)).trans (by simp [rtW])
  rw [this]; simp

theorem rwvm_hNotRel : specPtr (bwv RTb) ∉ (σ2).releaseQueue := by
  rw [show (σ2).releaseQueue = [] from rfl]; simp

/-- The `al` field of `VcPlacedA` at `richWZA`: both VCPU pages are non-null, page-aligned and in range. -/
theorem rwvm_vc_al : ∀ v ∈ (richWZA KB IB 1).V, v ≠ 0#u64 ∧ v.val % 4096 = 0 ∧ v.val + 4096 ≤ 2 ^ 64 := by
  intro v hv
  rcases richV_val hv with e | e <;>
    refine ⟨fun h => ?_, by omega, by omega⟩ <;> (have := congrArg UScalar.val h; rw [e] at this; simp at this <;> omega)

end

end Fl4ProofsA64.P3.Wit.RP
