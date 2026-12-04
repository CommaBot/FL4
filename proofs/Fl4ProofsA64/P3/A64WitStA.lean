/-
P3 (aarch64, A64-P3 non-vacuity witness, part 1): **a post-`schedule` state** built from A64-Boot's `w1`
(`P3/Stage3BootA`, concrete `kb`, `ib`, 128 cores), and its FL4 frame facts.

The memory `witM` is `w1`'s with nine words changed:
* core 0's node: `CUR_THREAD` := the root TCB, `SCHED_ACTION` := 0 (`resume_cur_thread`), `CUR_SC` := the root SC
  (what `schedule` + `activate_thread` onto the root thread leave there);
* the root TCB's registers `x0`–`x5`: a CNode Copy message (`x0` = the CPtr of the root CNode cap, `x1` = the message
  info `CNodeCopy`, one extra cap, length 5; `x2`–`x5` = destination index / depth, source index / depth).

The state is built directly, not as the output of a run of `schedule` (no kernel-exit producer exists yet).

No premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3IpcGlueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
/-- The kernel-state block. -/
scoped notation "KBn" => (18446603337294938112 : Nat)
/-- The idle area. -/
scoped notation "IBn" => (18446603338368679936 : Nat)
scoped notation "KB" => (18446603337294938112#u64 : U64)
scoped notation "IB" => (18446603338368679936#u64 : U64)

theorem kbv : (KB : U64).val = KBn := by simp
theorem ibv : (IB : U64).val = IBn := by simp

theorem lay1 : BootLay1 KB IB 128 := ⟨bootLayC_ex, by rw [kbv]; norm_num, by rw [ibv]; norm_num⟩

theorem layA : BootLayA IB 128 := by
  have hsc : 18446603336221208576 < (IB : U64).val ∨ (IB : U64).val + 128 * 8192 ≤ 18446603336221208576 :=
    Or.inl (by rw [ibv]; omega)
  exact bootLayA_of bootLayC_ex hsc

theorem layK : BootKsA KB IB 128 := by
  have hsk : 18446603336221208576 < (KB : U64).val ∨ (KB : U64).val + 788736 ≤ 18446603336221208576 :=
    Or.inl (by rw [kbv]; omega)
  exact bootKsA_of bootLayC_ex hsk

/-! ## The state -/

/-- **The nine changed words** (module docstring). -/
def witM (mem : U64 → U64) (b : U64) : U64 :=
  if b.val = KBn + 223488 then bwv RTb
  else if b.val = KBn + 223504 then 0#u64
  else if b.val = KBn + 223512 then bwv SCb
  else if b.val = RTb + 256 then 2#u64
  else if b.val = RTb + 264 then 98437#u64
  else if b.val = RTb + 272 then 1000#u64
  else if b.val = RTb + 280 then 64#u64
  else if b.val = RTb + 288 then 2#u64
  else if b.val = RTb + 296 then 64#u64
  else mem b

/-- **The witness state.** -/
def witS (r now mt sl : U64) (uw : U64 → U64) : BS := ⟨witM (w1M KB IB 128 r now mt sl uw), KB, 0#u64⟩

/-- The words `witM` may change. -/
def WitW (b : U64) : Prop :=
  b.val = KBn + 223488 ∨ b.val = KBn + 223504 ∨ b.val = KBn + 223512 ∨ (RTb + 256 ≤ b.val ∧ b.val < RTb + 304)

theorem witM_keep {mem : U64 → U64} {b : U64} (h : ¬ WitW b) : witM mem b = mem b := by
  unfold WitW at h
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 128 r now mt sl uw
local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 128

theorem mem2 {b : U64} (h : ¬ WitW b) : bL.mem S2 b = bL.mem S1 b := witM_keep h

theorem ksb2 : bL.ksb S2 = KB := rfl
theorem ksb1 : bL.ksb S1 = KB := rfl
theorem cpu2 : bL.cpu S2 = 0#u64 := rfl
theorem cpu1 : bL.cpu S1 = 0#u64 := rfl

theorem writes12 : WritesIn bst S1 S2 WitW := ⟨rfl, rfl, fun _ _ h => mem2 h⟩

theorem nodeAt21 (c o : U64) : bL.nodeAt S2 c o = bL.nodeAt S1 c o := nodeAt_of_ksb (by rfl) c o

theorem nodeV {c o : U64} (hc : c.val ≤ 128) (ho : o.val < 4288) :
    (bL.nodeAt S1 c o).val = KBn + 223488 + c.val * 4288 + o.val := by
  have e : bL.nodeAt S1 c o = bL.nodeAt (bootS KB IB 128 r now mt) c o := nodeAt_of_ksb (by rfl) c o
  rw [e, nodeAt_bv (r := r) (now := now) (mt := mt) bootLayC_ex hc ho, kbv]

/-- A node word other than core 0's `CUR_THREAD`, `SCHED_ACTION`, `CUR_SC`. -/
theorem node_keep {c o : U64} (hc : c.val < 128) (ho : o.val < 4288)
    (h : c.val = 0 → o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 24) :
    bL.mem S2 (bL.nodeAt S1 c o) = bL.mem S1 (bL.nodeAt S1 c o) := by
  refine mem2 fun w => ?_
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) ho
  unfold WitW at w
  omega

/-! ## Where the objects lie -/

/-- A TCB is an idle TCB or the root TCB. -/
theorem tcbLoc {t : U64} (ht : t ∈ (H1).tcbs) :
    (IBn ≤ t.val ∧ t.val + 4096 ≤ IBn + 128 * 8192) ∨ t.val = RTb := by
  rcases w1H_tcbs lay1 ht with ⟨c, hc, e⟩ | e
  · rw [ibv] at e; exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr e

/-- An SC is an idle SC or the root SC. -/
theorem scLoc {c : U64} (hc : c ∈ (H1).scs) :
    (IBn + 4096 ≤ c.val ∧ c.val + 4096 ≤ IBn + 128 * 8192 ∧ (H1).scBits c = 8) ∨ (c = bwv SCb ∧ (H1).scBits c = 7) := by
  rcases w1Sc lay1 hc with ⟨h, z⟩ | h
  · obtain ⟨j, hj, e, -⟩ := memS bootLayC_ex h
    rw [ibv] at e
    exact Or.inl ⟨by omega, by omega, z⟩
  · exact Or.inr h

theorem tcbFit {t : U64} (ht : t ∈ (H1).tcbs) : t.val + 4096 < 2 ^ 64 := by
  rcases tcbLoc ht with h | h <;> omega

theorem fldV {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) : (wa t K).val = t.val + K.val := by
  have := tcbFit ht
  rw [wa_valm]
  exact Nat.mod_eq_of_lt (by omega)

/-- A TCB word other than the root TCB's registers `x0`–`x5`. -/
theorem fld_keep {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : t.val = RTb → K.val < 256 ∨ 304 ≤ K.val) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := by
  refine mem2 fun w => ?_
  rw [WitW, fldV ht hK] at w
  rcases tcbLoc ht with l | l <;> omega

/-- A TCB field from offset 304. -/
theorem fld_hi {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : 304 ≤ K.val) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fld_keep ht hK fun _ => Or.inr h

theorem scA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (scA t) = bL.mem S1 (scA t) :=
  fld_hi ht (by simp) (by simp)
theorem stA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (stA t) = bL.mem S1 (stA t) := by
  rw [stA_eq]; exact fld_hi ht (by simp) (by simp)
theorem inqA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (inqA t) = bL.mem S1 (inqA t) :=
  fld_hi ht (by simp) (by simp)
theorem affA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (affA t) = bL.mem S1 (affA t) :=
  fld_hi ht (by simp) (by simp)
theorem prioA2 {t : U64} (ht : t ∈ (H1).tcbs) : bL.mem S2 (prioA t) = bL.mem S1 (prioA t) :=
  fld_hi ht (by simp) (by simp)

/-- A word below the idle area's end that is not in core 0's node, or in the root-task block outside the root TCB. -/
theorem ks_keep {b : U64} (h : b.val < KBn + 223488 ∨ (KBn + 223520 ≤ b.val ∧ b.val < RTb + 256) ∨ RTb + 304 ≤ b.val) :
    bL.mem S2 b = bL.mem S1 b := by
  refine mem2 fun w => ?_
  unfold WitW at w
  omega

theorem ksw_keep {o : U64} (ho : o.val < 223488) : bL.mem S2 (wa KB o) = bL.mem S1 (wa KB o) := by
  refine ks_keep (Or.inl ?_)
  rw [wa_valm, kbv]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem scW_keep {c o : U64} (hc : c ∈ (H1).scs) (ho : o.val < 128) : bL.mem S2 (wa c o) = bL.mem S1 (wa c o) := by
  have v : (wa c o).val = c.val + o.val := by
    rw [wa_valm]
    refine Nat.mod_eq_of_lt ?_
    rcases scLoc hc with h | ⟨h, -⟩
    · omega
    · rw [h, vSC]; omega
  refine ks_keep ?_
  rw [v]
  rcases scLoc hc with h | ⟨h, -⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rw [h, vSC]; exact Or.inr (Or.inr (by omega))

/-! ## The new scheduler words -/

theorem curW2 : bL.curW S2 = bwv RTb := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_THREAD) (by simp) (by simp [layout.node.CUR_THREAD])
  change witM _ (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD) = _
  rw [nodeAt21]
  unfold witM
  rw [if_pos (by rw [v]; simp [layout.node.CUR_THREAD])]

theorem actW2 : bL.actionW S2 = 0#u64 := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.SCHED_ACTION) (by simp) (by simp [layout.node.SCHED_ACTION])
  have e : (bL.nodeAt S1 0#u64 layout.node.SCHED_ACTION).val = KBn + 223504 := by
    rw [v]; simp [layout.node.SCHED_ACTION]
  change witM _ (bL.nodeAt S2 0#u64 layout.node.SCHED_ACTION) = _
  rw [nodeAt21]
  unfold witM
  rw [if_neg (by omega), if_pos e]

theorem cscW2 : bL.cscW S2 = bwv SCb := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_SC) (by simp) (by simp [layout.node.CUR_SC])
  have e : (bL.nodeAt S1 0#u64 layout.node.CUR_SC).val = KBn + 223512 := by
    rw [v]; simp [layout.node.CUR_SC]
  change witM _ (bL.nodeAt S2 0#u64 layout.node.CUR_SC) = _
  rw [nodeAt21]
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_pos e]

theorem idleW2 : bL.idleW S2 = bL.idleW S1 := by
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.IDLE_THREAD) = bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.IDLE_THREAD)
  rw [nodeAt21]
  exact node_keep (by simp) (by simp [layout.node.IDLE_THREAD]) fun _ => by simp [layout.node.IDLE_THREAD]

/-! ## Root TCB words -/

theorem rtMem1 : bwv RTb ∈ (H1).tcbs := w1_rtT

theorem rt_word {o : U64} {k : Nat} (hk : o.val = k) (h : k < 4096) :
    bL.mem S1 (wa (bwv RTb) o) = rtW IB k := by
  have v := fldV (t := bwv RTb) (K := o) rtMem1 (by omega)
  exact w1M_rt lay1 h (by rw [v, vRT, hk])

theorem rt_scA1 : bL.mem S1 (scA (bwv RTb)) = bwv SCb :=
  (rt_word (o := 3464#u64) (k := 3464) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_stA1 : bL.mem S1 (stA (bwv RTb)) = 1#u64 := by
  rw [stA_eq]; exact (rt_word (k := 3328) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_affA1 : bL.mem S1 (affA (bwv RTb)) = 0#u64 :=
  (rt_word (o := 3520#u64) (k := 3520) (by simp) (by omega)).trans (by simp [rtW])

end

end Fl4ProofsA64.P3.Wit
