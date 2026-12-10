/-
P3 (aarch64, A64-P3 non-vacuity witness, part 1): **a post-`schedule` state** built from A64-Boot's `w1`
(`P3/A64WitW1A`, concrete `kb`, `ib`, one core), and its FL4 frame facts.

The memory `witM` is `w1`'s with nine words changed:
* core 0's node: `CUR_THREAD` := the root TCB, `SCHED_ACTION` := 0 (`resume_cur_thread`), `CUR_SC` := the root SC
  (what `schedule` + `activate_thread` onto the root thread leave there);
* the root TCB's registers `x0`–`x5`: a CNode Copy message (`x0` = the CPtr of the root CNode cap, `x1` = the message
  info `CNodeCopy`, one extra cap, length 5; `x2`–`x5` = destination index / depth, source index / depth).

The state is built directly, not as the output of a run of `schedule` (no kernel-exit producer exists yet).

No premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitMsgA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3IpcGlueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
/-! ## The state -/

/-- **The nine changed words** (module docstring). -/
def witM (c0 : WitMsg) (mem : U64 → U64) (b : U64) : U64 :=
  if b.val = KBn + 223488 then bwv RTb
  else if b.val = KBn + 223504 then 0#u64
  else if b.val = KBn + 223512 then bwv SCb
  else if b.val = RTb + 256 then c0.x0
  else if b.val = RTb + 264 then c0.x1
  else if b.val = RTb + 272 then c0.x2
  else if b.val = RTb + 280 then c0.x3
  else if b.val = RTb + 288 then c0.x4
  else if b.val = RTb + 296 then c0.x5
  else if b.val = RTb + 304 then c0.x6
  else if b.val = RTb + 528 then 4194300#u64
  else mem b

/-- **The witness state.** -/
def witSc (c0 : WitMsg) (r now mt sl : U64) (uw : U64 → U64) : BS := BS.of (witM c0 (w1M KB IB 1 r now mt sl uw)) KB 0#u64

/-- **The Send witness**: the CAP register names slot 2 (the root CNode cap, a CNode Copy message). -/
abbrev witS (r now mt sl : U64) (uw : U64 → U64) : BS := witSc WitMsg.copy r now mt sl uw

/-- The words `witM` may change. -/
def WitW (b : U64) : Prop :=
  b.val = KBn + 223488 ∨ b.val = KBn + 223504 ∨ b.val = KBn + 223512 ∨ (RTb + 256 ≤ b.val ∧ b.val < RTb + 552)

theorem witM_keep {c0 : WitMsg} {mem : U64 → U64} {b : U64} (h : ¬ WitW b) : witM c0 mem b = mem b := by
  unfold WitW at h
  unfold witM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "H1" => w1H KB IB 1

theorem witSc_m {a : U64} (hal : Aligned a) :
    bL.mem S2 a = witM c0 (w1M KB IB 1 r now mt sl uw) a := BS.of_m _ _ _ hal

theorem mem2 {b : U64} (h : ¬ WitW b) : bL.mem S2 b = bL.mem S1 b := by
  refine BS.of_m_congr _ (fun _ => ?_)
  exact witM_keep h

theorem ksb2 : bL.ksb S2 = KB := rfl
theorem ksb1 : bL.ksb S1 = KB := rfl
theorem cpu2 : bL.cpu S2 = 0#u64 := rfl
theorem cpu1 : bL.cpu S1 = 0#u64 := rfl

theorem writes12 : WritesIn bst S1 S2 WitW := ⟨rfl, rfl, fun _ _ h => mem2 h⟩

theorem nodeAt21 (c o : U64) : bL.nodeAt S2 c o = bL.nodeAt S1 c o := nodeAt_of_ksb (ksb2.trans ksb1.symm) c o

theorem nodeV {c o : U64} (hc : c.val ≤ 128) (ho : o.val < 4288) :
    (bL.nodeAt S1 c o).val = KBn + 223488 + c.val * 4288 + o.val := by
  have e : bL.nodeAt S1 c o = bL.nodeAt (bootS KB IB 1 r now mt) c o := nodeAt_of_ksb (Eq.trans ksb1 (BS.of_kb (bootM KB IB 1 r now mt) KB 0#u64).symm) c o
  rw [e, nodeAt_bv (r := r) (now := now) (mt := mt) lay0 hc ho, kbv]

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
    (IBn ≤ t.val ∧ t.val + 4096 ≤ IBn + 1 * 8192) ∨ t.val = RTb := by
  rcases w1H_tcbs lay1 ht with ⟨c, hc, e⟩ | e
  · rw [ibv] at e; exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr e

/-- An SC is an idle SC or the root SC. -/
theorem scLoc {c : U64} (hc : c ∈ (H1).scs) :
    (IBn + 4096 ≤ c.val ∧ c.val + 4096 ≤ IBn + 1 * 8192 ∧ (H1).scBits c = 8) ∨ (c = bwv SCb ∧ (H1).scBits c = 7) := by
  rcases w1Sc lay1 hc with ⟨h, z⟩ | h
  · obtain ⟨j, hj, e, -⟩ := memS lay0 h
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
theorem fld_keep {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : t.val = RTb → K.val < 256 ∨ 552 ≤ K.val) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := by
  refine mem2 fun w => ?_
  rw [WitW, fldV ht hK] at w
  rcases tcbLoc ht with l | l <;> omega

/-- A TCB field from offset 552 (past the register file). -/
theorem fld_hi {t K : U64} (ht : t ∈ (H1).tcbs) (hK : K.val < 4096) (h : 552 ≤ K.val) :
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
theorem ks_keep {b : U64} (h : b.val < KBn + 223488 ∨ (KBn + 223520 ≤ b.val ∧ b.val < RTb + 256) ∨ RTb + 552 ≤ b.val) :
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
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.CUR_THREAD).val % 8 = 0
    rw [v]; simp [layout.node.CUR_THREAD]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD) = _
  rw [witSc_m hal, nodeAt21]
  unfold witM
  rw [if_pos (by rw [v]; simp [layout.node.CUR_THREAD])]

theorem actW2 : bL.actionW S2 = 0#u64 := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.SCHED_ACTION) (by simp) (by simp [layout.node.SCHED_ACTION])
  have e : (bL.nodeAt S1 0#u64 layout.node.SCHED_ACTION).val = KBn + 223504 := by
    rw [v]; simp [layout.node.SCHED_ACTION]
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.SCHED_ACTION) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.SCHED_ACTION).val % 8 = 0
    rw [e]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.SCHED_ACTION) = _
  rw [witSc_m hal, nodeAt21]
  unfold witM
  rw [if_neg (by omega), if_pos e]

theorem cscW2 : bL.cscW S2 = bwv SCb := by
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64)
    (o := layout.node.CUR_SC) (by simp) (by simp [layout.node.CUR_SC])
  have e : (bL.nodeAt S1 0#u64 layout.node.CUR_SC).val = KBn + 223512 := by
    rw [v]; simp [layout.node.CUR_SC]
  have hal : Aligned (bL.nodeAt S2 0#u64 layout.node.CUR_SC) := by
    rw [nodeAt21]; show (bL.nodeAt S1 0#u64 layout.node.CUR_SC).val % 8 = 0
    rw [e]
  change bL.mem S2 (bL.nodeAt S2 0#u64 layout.node.CUR_SC) = _
  rw [witSc_m hal, nodeAt21]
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
  refine w1S_m_of (fun _ => w1M_rt lay1 h (by rw [v, vRT, hk])) (fun hna => rtW_un ?_)
  have : ¬ (wa (bwv RTb) o).val % 8 = 0 := hna
  rw [v, vRT, hk] at this; omega

theorem rt_scA1 : bL.mem S1 (scA (bwv RTb)) = bwv SCb :=
  (rt_word (o := 3464#u64) (k := 3464) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_stA1 : bL.mem S1 (stA (bwv RTb)) = 1#u64 := by
  rw [stA_eq]; exact (rt_word (k := 3328) (by simp) (by omega)).trans (by simp [rtW])

theorem rt_affA1 : bL.mem S1 (affA (bwv RTb)) = 0#u64 :=
  (rt_word (o := 3520#u64) (k := 3520) (by simp) (by omega)).trans (by simp [rtW])

/-! ## Root TCB slots (shared by every witness's reads) -/

/-- A root TCB slot is not changed by the witness's nine words. -/
theorem capS2_ts {i : U64} (hi : i.val < 7) : capA bst S2 (slotIdx (bwv RTb) i) = capA bst S1 (slotIdx (bwv RTb) i) := by
  have v : (slotIdx (bwv RTb) i).val = RTb + 32 * i.val := by
    have e : slotIdx (bwv RTb) i = ts i := rfl
    rw [e, ts_val (by omega)]
    omega
  have h8 : (wa (slotIdx (bwv RTb) i) 8#u64).val = RTb + 32 * i.val + 8 := by
    rw [wa_valm, v]; simp; omega
  have e1 : bL.mem S2 (slotIdx (bwv RTb) i) = bL.mem S1 (slotIdx (bwv RTb) i) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have e2 : bL.mem S2 (wa (slotIdx (bwv RTb) i) 8#u64) = bL.mem S1 (wa (slotIdx (bwv RTb) i) 8#u64) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold capA
  rw [e1, e2]

theorem tcbSlot_ok (i : U64) (hi : i.val < 7) : obj.Tcb.slot (bwv RTb) i = ok (slotIdx (bwv RTb) i) := by
  have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
  unfold obj.Tcb.slot slotIdx
  simp only [lift, bind_ok, z]

end

end Fl4ProofsA64.P3.Wit
