/-
P3 (aarch64, line `witguest`, module 2a): **the words of `w1g`** (`P3/A64WitGuestStA`): the five new words, and the
frame lemmas for every other TCB, node, SC and kernel-state word.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitGuestStA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.G
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "S3" => guestS c0 r now mt sl uw
local notation "H1" => richH KB IB 1

theorem tvMem : bwv TVn ∈ (H1).tcbs := rich_tvT

/-! ## The new words -/

theorem memG (b : U64) : bL.mem S3 b = guestM (witM c0 (richFM 1 (w1M KB IB 1 r now mt sl uw))) b := rfl

theorem curW3 : bL.curW S3 = bwv TVn := by
  have v := RP.nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_THREAD) (by simp) (by simp [layout.node.CUR_THREAD])
  change guestM _ (bL.nodeAt S3 0#u64 layout.node.CUR_THREAD) = _
  rw [nodeAt32, RP.nodeAt21]
  unfold guestM
  rw [if_pos (by rw [v]; simp [layout.node.CUR_THREAD])]

/-- A node word other than core 0's `CUR_THREAD`. -/
theorem node_keep3 {c o : U64} (hc : c.val < 128) (ho : o.val < 4288) (h : c.val = 0 → o.val ≠ 0) :
    bL.mem S3 (bL.nodeAt S2 c o) = bL.mem S2 (bL.nodeAt S2 c o) := by
  refine mem3 fun w => ?_
  have v := RP.nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) ho
  rw [RP.nodeAt21] at w
  unfold GuestW at w
  omega

theorem actW3 : bL.actionW S3 = 0#u64 := by
  change bL.mem S3 (bL.nodeAt S3 0#u64 layout.node.SCHED_ACTION) = _
  rw [nodeAt32, node_keep3 (by simp) (by simp [layout.node.SCHED_ACTION])
    (fun _ => by simp [layout.node.SCHED_ACTION])]
  exact RP.actW2

theorem cscW3 : bL.cscW S3 = bwv SCb := by
  change bL.mem S3 (bL.nodeAt S3 0#u64 layout.node.CUR_SC) = _
  rw [nodeAt32, node_keep3 (by simp) (by simp [layout.node.CUR_SC]) (fun _ => by simp [layout.node.CUR_SC])]
  exact RP.cscW2

theorem idleW3 : bL.idleW S3 = bL.idleW S2 := by
  change bL.mem S3 (bL.nodeAt S3 0#u64 layout.node.IDLE_THREAD) = bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.IDLE_THREAD)
  rw [nodeAt32]
  exact node_keep3 (by simp) (by simp [layout.node.IDLE_THREAD]) fun _ => by simp [layout.node.IDLE_THREAD]

/-- A TCB word other than the `STATE` / SC words of the root and the SC word of `tv`. -/
theorem fld3 {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096)
    (h1 : t.val = RTb → K.val ≠ 3328 ∧ K.val ≠ 3464) (h2 : t.val = TVn → K.val ≠ 3464) :
    bL.mem S3 (wa t K) = bL.mem S2 (wa t K) := by
  refine mem3 fun w => ?_
  rw [GuestW, RP.fldV ht hK] at w
  rcases RP.tcbLoc ht with l | l | l <;> omega

/-- Any field but `STATE` and SC. -/
theorem fld3o {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3464) :
    bL.mem S3 (wa t K) = bL.mem S2 (wa t K) := fld3 ht hK (fun _ => ⟨h1, h2⟩) (fun _ => h2)

theorem inqA3 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S3 (inqA t) = bL.mem S2 (inqA t) :=
  fld3o ht (by simp) (by simp) (by simp)
theorem affA3 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S3 (affA t) = bL.mem S2 (affA t) :=
  fld3o ht (by simp) (by simp) (by simp)
theorem prioA3 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S3 (prioA t) = bL.mem S2 (prioA t) :=
  fld3o ht (by simp) (by simp) (by simp)

theorem stA3 {t : U64} (ht : t ∈ (H1).tcbs) (h : t.val ≠ RTb) : bL.mem S3 (stA t) = bL.mem S2 (stA t) := by
  rw [stA_eq]; exact fld3 ht (by simp) (fun e => absurd e h) (fun _ => by simp)

theorem scA3 {t : U64} (ht : t ∈ (H1).tcbs) (h1 : t.val ≠ RTb) (h2 : t.val ≠ TVn) :
    bL.mem S3 (scA t) = bL.mem S2 (scA t) :=
  fld3 ht (by simp) (fun e => absurd e h1) (fun e => absurd e h2)

theorem rt_st3 : bL.mem S3 (stA (bwv RTb)) = 0#u64 := by
  have v : (stA (bwv RTb)).val = RTb + 3328 := by
    rw [stA_eq, RP.fldV RP.rtMem1 (by simp), vRT]; simp
  rw [memG]
  unfold guestM
  rw [if_neg (by rw [v]; omega), if_pos v]

theorem rt_sc3 : bL.mem S3 (scA (bwv RTb)) = 0#u64 := by
  have v : (scA (bwv RTb)).val = RTb + 3464 := by
    unfold scA; rw [RP.fldV RP.rtMem1 (by simp), vRT]; simp
  rw [memG]
  unfold guestM
  rw [if_neg (by rw [v]; omega), if_neg (by rw [v]; omega), if_pos v]

theorem tv_sc3 : bL.mem S3 (scA (bwv TVn)) = bwv SCb := by
  have v : (scA (bwv TVn)).val = TVn + 3464 := by
    unfold scA; rw [RP.fldV tvMem (by simp), vTV]; simp
  rw [memG]
  unfold guestM
  rw [if_neg (by rw [v]; omega), if_neg (by rw [v]; omega), if_neg (by rw [v]; omega), if_pos v]

theorem sc_tcb3 : bL.mem S3 (scTcbA (bwv SCb)) = bwv TVn := by
  have v : (scTcbA (bwv SCb)).val = SCb + 24 := by
    unfold scTcbA
    rw [core.num.U64.wrapping_add_val_eq, vSC]
    simp [layout.sc.TCB, U64.size_def, U64.numBits]
  rw [memG]
  unfold guestM
  rw [if_neg (by rw [v]; omega), if_neg (by rw [v]; omega), if_neg (by rw [v]; omega),
    if_neg (by rw [v]; omega), if_pos v]

/-- An SC word other than the moved SC's `TCB` word. -/
theorem scW3 {c o : U64} (hc : c ∈ (H1).scs) (ho : o.val < 128) (h : c = bwv SCb → o.val ≠ 24) :
    bL.mem S3 (wa c o) = bL.mem S2 (wa c o) := by
  have v : (wa c o).val = c.val + o.val := by
    rw [wa_valm]
    refine Nat.mod_eq_of_lt ?_
    rcases RP.scLoc hc with h' | ⟨h', -⟩
    · omega
    · rw [h', vSC]; omega
  refine mem3 fun w => ?_
  unfold GuestW at w
  rw [v] at w
  rcases RP.scLoc hc with h' | ⟨h', -⟩
  · omega
  · have := h h'
    rw [h', vSC] at w
    omega

theorem ksw3 {o : U64} (ho : o.val < 223488) : bL.mem S3 (wa KB o) = bL.mem S2 (wa KB o) := by
  refine mem3 fun w => ?_
  have v : (wa KB o).val = KBn + o.val := by
    rw [wa_valm, kbv]; exact Nat.mod_eq_of_lt (by omega)
  unfold GuestW at w
  omega

end

end Fl4ProofsA64.P3.Wit.G
