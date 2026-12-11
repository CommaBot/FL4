/-
P1 (aarch64, A64-Boot gen 3): **`BXI` at the post-`create_root_task` witness `w1`** (`BootW1`). The proofs follow
`BootBxi` (`w0`): every idle object's word is `w0`'s (`w1_tI`, `w1_sI`, `w1_node`), so each field is `w0`'s lemma for
the idle threads and SCs, plus the root TCB and the root SC read off `rtW` / `rscW`.

Sets: TCBs `T = H.tcbs` (the idle TCBs and the root TCB), cores `bootCs nc`, `Ω = H.omega`, `Sg = H.frame` (the idle
SCs' and the root SC's words), no reply, no notification, `Scs = Ac = H.scs`.

* **`w1_sqi`** (`SchedQueuesInv`: every queue empty; core 0's `SCHED_ACTION` the root TCB, runnable and in no release
  queue), **`w1_bound`** (`BoundInv`: the action thread holds the root SC);
* **`w1_reply`**, **`w1_scx`** (`ScExtra`: the root SC bound to the root TCB on core 0; core 0's debug list
  `idle₀ → root`; `ScAff`), `XInv` with `ObjsOK.of_heap`;
* **`w1_sgok`**, **`w1_scsok`** (the root SC's ring: `MIN_REFILLS` = 2 slots of the 128-byte SC's 2);
* **`w1_bxi`**: `BXI bst H.tcbs (bootCs nc) H.omega H H.frame H.replies H.scs H.ntfns H.scBits H.scs (w1S …)`.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootW1
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H1" => w1H kb ib nc

/-! ## Reading the objects -/

section read
variable (P : BootLay1 kb ib nc)
include P

/-- **An idle TCB's word** (off `idle₀.DEBUG_NEXT`) is `w0`'s. -/
theorem w1_tI {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) {K : U64} (hK : K.val < 4096)
    (h : t.val = ib.val → K.val ≠ 3576) : bL.mem S1 (wa t K) = bL.mem S0 (wa t K) := by
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  have hw := P.w0.ibw
  have hv : (wa t K).val = t.val + K.val := wadd_val (by omega)
  refine BS.of_m_congr _ (fun _ => ?_)
  exact w1M_idle P (by omega) (by omega) (fun h' => h (by omega) (by omega))

/-- **The root TCB's word.** -/
theorem w1_tR {K : U64} (hK : K.val < 4096) : bL.mem S1 (wa (bwv RTb) K) = rtW ib K.val := by
  have hv : (wa (bwv RTb) K).val = (bwv RTb).val + K.val := wadd_val (by rw [vRT]; omega)
  refine w1S_m_of (fun _ => w1M_rt P hK (by rw [hv, vRT])) (fun hna => rtW_un ?_)
  have : ¬ (wa (bwv RTb) K).val % 8 = 0 := hna
  rw [hv, vRT] at this; omega

/-- **An idle SC's word** is `w0`'s. -/
theorem w1_sI {p : U64} (hp : p ∈ (bootH kb ib nc).scs) {K : U64} (hK : K.val < 256) :
    bL.mem S1 (wa p K) = bL.mem S0 (wa p K) := by
  obtain ⟨c, hc, e, -⟩ := memS P.w0 hp
  have hw := P.w0.ibw
  have hv : (wa p K).val = p.val + K.val := wadd_val (by omega)
  refine BS.of_m_congr _ (fun _ => ?_)
  exact w1M_idle P (by omega) (by omega) (by omega)

theorem rootW_sc {k : Nat} (hk : k < 128) (b : U64) : rootW ib nc now sl uw (425984 + k) b = rscW now sl k := by
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 425984 + k - 425984 = k by omega]

/-- **The root SC's word.** -/
theorem w1_sR {K : U64} (hK : K.val < 128) : bL.mem S1 (wa (bwv SCb) K) = rscW now sl K.val := by
  have hv : (wa (bwv SCb) K).val = (bwv SCb).val + K.val := wadd_val (by rw [vSC]; omega)
  refine w1S_m_of (fun _ => (w1M_root P (o := 425984 + K.val) (by omega) (by rw [hv, vSC]; omega)).trans (rootW_sc P hK _))
    (fun hna => rscW_un ?_)
  have : ¬ (wa (bwv SCb) K).val % 8 = 0 := hna
  rw [hv, vSC] at this; omega

/-- A node word off core 0's `SCHED_ACTION`, zero at `w0`. -/
theorem nz1 {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k) (hK : k < 4288) (hz : NZ k)
    (h16 : k ≠ 16) : bL.mem S1 (bL.nodeAt S1 c K) = 0#u64 :=
  (w1_node P hc (by omega) (by omega)).trans (nz P.w0 hc hk hK hz)

theorem nw1 {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k) (hK : k < 4288) (h16 : k ≠ 16) :
    bL.mem S1 (bL.nodeAt S1 c K) = nodeW ib c.val now k :=
  (w1_node P hc (by omega) (by omega)).trans (nw P.w0 hc hk hK)

end read

theorem rtEq {t : U64} (e : t.val = RTb) : t = bwv RTb := UScalar.eq_of_val_eq (by rw [e, vRT])

/-- A `w1` TCB is idle or the root TCB. -/
theorem w1T (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs) : t ∈ (bootH kb ib nc).tcbs ∨ t = bwv RTb := by
  rcases w1H_tcbs P ht with h | h
  · obtain ⟨c, hc, e⟩ := h; exact Or.inl (bootH_tcb ⟨c, hc, e⟩)
  · exact Or.inr (rtEq h)

/-- A `w1` SC is idle or the root SC. -/
theorem w1Sc (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) :
    (p ∈ (bootH kb ib nc).scs ∧ (H1).scBits p = 8) ∨ (p = bwv SCb ∧ (H1).scBits p = 7) := by
  rcases w1_scBits P hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨UScalar.eq_of_val_eq (by rw [h2, vSC]), h1⟩

theorem w1_rsc : bwv SCb ∈ (H1).scs := ⟨7, w1H_sc⟩

/-! ### The TCB fields -/

section tcbw
variable (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (H1).tcbs)
include P ht

/-- A TCB word zero at both kinds of TCB. -/
theorem tz1 {K : U64} {k : Nat} (hk : K.val = k) (hK : k < 4096) (hz : TZ k) (hr : rtW ib k = 0#u64)
    (h3576 : k ≠ 3576) : bL.mem S1 (wa t K) = 0#u64 := by
  rcases w1T P ht with h | rfl
  · rw [w1_tI P h (by omega) (fun _ => by omega)]; exact tz P.w0 h hk hK hz
  · rw [w1_tR P (by omega), hk]; exact hr

theorem m1_inq : bL.mem S1 (inqA t) = 0#u64 :=
  tz1 P ht (K := 3592#u64) (k := 3592) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_bound : bL.mem S1 (boundA t) = 0#u64 :=
  tz1 P ht (K := 3368#u64) (k := 3368) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_yield : bL.mem S1 (yieldA t) = 0#u64 :=
  tz1 P ht (K := 3472#u64) (k := 3472) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_td : bL.mem S1 (tdA t) = 0#u64 :=
  tz1 P ht (K := 3528#u64) (k := 3528) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_tl : bL.mem S1 (tlA t) = 0#u64 :=
  tz1 P ht (K := 3544#u64) (k := 3544) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_tr : bL.mem S1 (trA t) = 0#u64 :=
  tz1 P ht (K := 3552#u64) (k := 3552) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_tp : bL.mem S1 (tpA t) = 0#u64 :=
  tz1 P ht (K := 3560#u64) (k := 3560) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_vc : bL.mem S1 (wa t 3664#u64) = 0#u64 :=
  tz1 P ht (K := 3664#u64) (k := 3664) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)
theorem m1_run : bL.mem S1 (runVcpuA t) = 0#u64 :=
  tz1 P ht (K := 3672#u64) (k := 3672) (by simp) (by omega) (by unfold TZ; decide) (by simp [rtW]) (by omega)

/-- The state: `TS_IDLE` (7) or, at the root TCB, `TS_RUNNING` (1). -/
theorem m1_st : (t ∈ (bootH kb ib nc).tcbs ∧ bL.mem S1 (stA t) = 7#u64) ∨
    (t = bwv RTb ∧ bL.mem S1 (stA t) = 1#u64) := by
  rw [stA_eq]
  rcases w1T P ht with h | rfl
  · refine Or.inl ⟨h, ?_⟩
    rw [w1_tI P h (K := 3328#u64) (by simp) (fun _ => by simp)]
    have := m_st (r := r) (now := now) (mt := mt) P.w0 h
    rwa [stA_eq] at this
  · exact Or.inr ⟨rfl, by rw [w1_tR P (K := 3328#u64) (by simp)]; simp [rtW]⟩

/-- The `SC` word: the idle SC, or the root SC. -/
theorem m1_sc : (t ∈ (bootH kb ib nc).tcbs ∧ bL.mem S1 (scA t) = bL.mem S0 (scA t)) ∨
    (t = bwv RTb ∧ bL.mem S1 (scA t) = bwv SCb) := by
  rcases w1T P ht with h | rfl
  · exact Or.inl ⟨h, w1_tI P h (K := 3464#u64) (by simp) (fun _ => by simp)⟩
  · exact Or.inr ⟨rfl, (w1_tR P (K := 3464#u64) (by simp)).trans (by simp [rtW])⟩

theorem m1_aff : (t ∈ (bootH kb ib nc).tcbs ∧ bL.mem S1 (affA t) = bL.mem S0 (affA t)) ∨
    (t = bwv RTb ∧ bL.mem S1 (affA t) = 0#u64) := by
  rcases w1T P ht with h | rfl
  · exact Or.inl ⟨h, w1_tI P h (K := 3520#u64) (by simp) (fun _ => by simp)⟩
  · exact Or.inr ⟨rfl, (w1_tR P (K := 3520#u64) (by simp)).trans (by simp [rtW])⟩

theorem m1_prio : (bL.mem S1 (prioA t)).val < 256 := by
  rcases w1T P ht with h | rfl
  · rw [show bL.mem S1 (prioA t) = bL.mem S0 (prioA t) from w1_tI P h (K := 3448#u64) (by simp) (fun _ => by simp),
      m_prio P.w0 h]; simp
  · rw [show bL.mem S1 (prioA (bwv RTb)) = 255#u64 from (w1_tR P (K := 3448#u64) (by simp)).trans (by simp [rtW])]
    simp

theorem sc1_mem : bL.mem S1 (scA t) ∈ (H1).scs := by
  rcases m1_sc P ht with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]; exact (w1_idleS P (sc_mem P.w0 h)).1
  · rw [e]; exact w1_rsc

theorem sc1_ne0 : bL.mem S1 (scA t) ≠ 0#u64 := by
  rcases m1_sc P ht with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]; exact sc_ne0 P.w0 h
  · rw [e]; intro h0; have := congrArg UScalar.val h0; rw [vSC] at this; simp at this

end tcbw

/-! ### The SC fields -/

section scw
variable (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs)
include P hp

/-- An SC word zero at both kinds of SC. -/
theorem sz1 {K : U64} {k : Nat} (hk : K.val = k) (hK : k < 128) (hz : SZ k) (hr : rscW now sl k = 0#u64) :
    bL.mem S1 (wa p K) = 0#u64 := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · rw [w1_sI P h (by omega)]; exact sz P.w0 h hk (by omega) hz
  · rw [w1_sR P (by omega), hk]; exact hr

theorem m1_scReply : bL.mem S1 (scReplyA p) = 0#u64 :=
  sz1 P hp (K := layout.sc.REPLY) (k := 32) (by simp [layout.sc.REPLY]) (by omega) (by unfold SZ; decide)
    (by simp [rscW])
theorem m1_scNtfn : bL.mem S1 (scNtfnA p) = 0#u64 :=
  sz1 P hp (K := layout.sc.NTFN) (k := 40) (by simp [layout.sc.NTFN]) (by omega) (by unfold SZ; decide)
    (by simp [rscW])
theorem m1_scYf : bL.mem S1 (scYieldFromA p) = 0#u64 :=
  sz1 P hp (K := layout.sc.YIELD_FROM) (k := 56) (by simp [layout.sc.YIELD_FROM]) (by omega) (by unfold SZ; decide)
    (by simp [rscW])
theorem m1_rhead : bL.rhead S1 p = 0#u64 :=
  sz1 P hp (K := layout.sc.REFILL_HEAD) (k := 80) (by simp [layout.sc.REFILL_HEAD]) (by omega) (by unfold SZ; decide)
    (by simp [rscW])

theorem m1_rmax : bL.rmax S1 p = 2#u64 := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact (w1_sI P h (K := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])).trans (rmax_v P.w0 h)
  · exact (w1_sR P (K := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])).trans
      (by simp [rscW, layout.sc.REFILL_MAX])

theorem m1_rtail : bL.rtail S1 p = 1#u64 := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact (w1_sI P h (K := layout.sc.REFILL_TAIL) (by simp [layout.sc.REFILL_TAIL])).trans (rtail_v P.w0 h)
  · exact (w1_sR P (K := layout.sc.REFILL_TAIL) (by simp [layout.sc.REFILL_TAIL])).trans
      (by simp [rscW, layout.sc.REFILL_TAIL])

/-- The SC's `TCB` word: the idle SC's idle TCB, or the root TCB. -/
theorem m1_scTcb : (p ∈ (bootH kb ib nc).scs ∧ bL.mem S1 (scTcbA p) = bL.mem S0 (scTcbA p)) ∨
    (p = bwv SCb ∧ bL.mem S1 (scTcbA p) = bwv RTb) := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact Or.inl ⟨h, w1_sI P h (K := layout.sc.TCB) (by simp [layout.sc.TCB])⟩
  · exact Or.inr ⟨rfl, (w1_sR P (K := layout.sc.TCB) (by simp [layout.sc.TCB])).trans
      (by simp [rscW, layout.sc.TCB])⟩

theorem m1_scCore : (p ∈ (bootH kb ib nc).scs ∧ bL.mem S1 (scCoreA p) = bL.mem S0 (scCoreA p)) ∨
    (p = bwv SCb ∧ bL.mem S1 (scCoreA p) = 0#u64) := by
  rcases w1Sc P hp with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact Or.inl ⟨h, w1_sI P h (K := layout.sc.CORE) (by simp [layout.sc.CORE])⟩
  · exact Or.inr ⟨rfl, (w1_sR P (K := layout.sc.CORE) (by simp [layout.sc.CORE])).trans
      (by simp [rscW, layout.sc.CORE])⟩

theorem scTcb1_mem : bL.mem S1 (scTcbA p) ∈ (H1).tcbs := by
  rcases m1_scTcb P hp with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]; obtain ⟨c, hc, -, h'⟩ := scTcb_of (r := r) (now := now) (mt := mt) P.w0 h
    rw [h']; exact w1_idleT P ⟨c, hc, idT_v P.w0 hc⟩
  · rw [e]; exact w1_rtT

theorem scCore1_mem : bL.mem S1 (scCoreA p) ∈ bootCs nc := by
  rcases m1_scCore P hp with ⟨h, e⟩ | ⟨-, e⟩
  · rw [e]; obtain ⟨c, hc, h'⟩ := scCore_of (r := r) (now := now) (mt := mt) P.w0 h
    rw [h']; exact cs_mem P.w0 hc
  · rw [e]; exact zero_cs P.w0

end scw

/-! ### Core 0's node -/

theorem cur1 (P : BootLay1 kb ib nc) : bL.curW S1 = bL.curW S0 :=
  w1_node P (c := 0#u64) (K := layout.node.CUR_THREAD) (by rw [w0c]; exact P.w0.nc0) (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD])

theorem idle1 (P : BootLay1 kb ib nc) : bL.idleW S1 = bL.idleW S0 :=
  w1_node P (c := 0#u64) (K := layout.node.IDLE_THREAD) (by rw [w0c]; exact P.w0.nc0)
    (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])

theorem csc1 (P : BootLay1 kb ib nc) : bL.cscW S1 = bL.cscW S0 :=
  w1_node P (c := 0#u64) (K := layout.node.CUR_SC) (by rw [w0c]; exact P.w0.nc0) (by simp [layout.node.CUR_SC])
    (by simp [layout.node.CUR_SC])

theorem cur1_mem (P : BootLay1 kb ib nc) : bL.curW S1 ∈ (H1).tcbs := by
  rw [cur1 P]; obtain ⟨c, hc, e⟩ := bootH_tcbs (cur_mem P.w0 (r := r) (now := now) (mt := mt))
  exact w1_idleT P ⟨c, hc, e⟩

theorem idle1_mem (P : BootLay1 kb ib nc) : bL.idleW S1 ∈ (bootH kb ib nc).tcbs := by
  rw [idle1 P]; exact idle_mem P.w0

theorem act1 (P : BootLay1 kb ib nc) : bL.actionW S1 = bwv RTb := w1_act P

theorem rt_ne0 : (bwv RTb) ≠ 0#u64 := by
  intro h; have := congrArg UScalar.val h; rw [vRT] at this; simp at this

theorem bwR1 : (1#u64) = sched.TS_RUNNING := by unfold sched.TS_RUNNING; rfl
theorem b1N4 : (1#u64) ≠ sched.TS_BLOCKED_ON_SEND := by unfold sched.TS_BLOCKED_ON_SEND; decide
theorem b1N3 : (1#u64) ≠ sched.TS_BLOCKED_ON_RECV := by unfold sched.TS_BLOCKED_ON_RECV; decide
theorem b1N6 : (1#u64) ≠ sched.TS_BLOCKED_ON_NTFN := by unfold sched.TS_BLOCKED_ON_NTFN; decide
theorem b1N5 : (1#u64) ≠ sched.TS_BLOCKED_ON_REPLY := by unfold sched.TS_BLOCKED_ON_REPLY; decide

theorem b1Nbl : ¬ Blocked (1#u64) := by
  rintro (h | h | h)
  · exact b1N4 h
  · exact b1N3 h
  · exact b1N6 h

/-! ### Kinds of the heap -/

theorem w1_kind (P : BootLay1 kb ib nc) {p : U64} {k : HKind} (h : H1 p = some k) :
    k = .tcb ∨ (∃ z, k = .sc z) ∨ ∃ z, k = .other z := by
  rcases w1H_pos P h with ⟨g, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, -, -, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rcases bootH_kind P.w0 g with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨8, rfl⟩)
    · exact Or.inr (Or.inr ⟨6, rfl⟩)
  · exact Or.inr (Or.inr ⟨18, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨12, rfl⟩)
  · exact Or.inr (Or.inl ⟨7, rfl⟩)
  · exact Or.inr (Or.inr ⟨12, rfl⟩)

theorem noRp1 (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).replies) : False := by
  rcases w1_kind P (show H1 p = some .reply from hp) with e | ⟨z, e⟩ | ⟨z, e⟩ <;> cases e

theorem noNt1 (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).ntfns) : False := by
  rcases w1_kind P (show H1 p = some .ntfn from hp) with e | ⟨z, e⟩ | ⟨z, e⟩ <;> cases e

theorem noK1 (P : BootLay1 kb ib nc) {p : U64} {k : HKind} (hp : H1 p = some k) (h : k = .ep ∨ k = .ntfn) :
    False := by
  rcases w1_kind P hp with e | ⟨z, e⟩ | ⟨z, e⟩ <;> rcases h with h | h <;> rw [h] at e <;> cases e

/-! ### Where `Ω` and `Sg` lie -/

theorem om_old (P : BootLay1 kb ib nc) {b : U64} (h : b ∈ (bootH kb ib nc).omega) : b ∈ (H1).omega := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := h
  exact ⟨ha, p, k, by rw [w1H_old (by have := bootH_lt P hp; have := Nat.one_le_two_pow (n := k.bits); omega)]; exact hp,
    hk, hin⟩

/-- An `Ω` word of `w1`: a `w0` one, or a word of a root object other than the TCB. -/
theorem omega1_pos (P : BootLay1 kb ib nc) {a : U64} (ha : a ∈ (H1).omega) : a.val % 8 = 0 ∧
    (a ∈ (bootH kb ib nc).omega ∨ (RRb ≤ a.val ∧ a.val < RRb + 688256 ∧ (a.val < RTb ∨ RTb + 4096 ≤ a.val)) ∨
      (IMb ≤ a.val ∧ a.val < IMb + 4096)) := by
  obtain ⟨hal, p, k, hp, hk, h1, h2⟩ := ha
  refine ⟨hal, ?_⟩
  rcases w1H_pos P hp with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨hal, p, k, g, hk, h1, h2⟩
  · simp only [HKind.bits, bw_two18] at h2; right; left; omega
  · rcases hk with e' | ⟨z, e'⟩ | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · simp only [HKind.bits, bw_two12] at h2; right; left; omega
  · simp only [HKind.bits, bw_two7] at h2; right; left; omega
  · simp only [HKind.bits, bw_two12] at h2; right; right; omega

/-- A frame word of `w1`: a `w0` one, or a word of the root SC. -/
theorem frame1_pos (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (H1).frame) :
    b ∈ (bootH kb ib nc).frame ∨ (SCb ≤ b.val ∧ b.val < SCb + 128) := by
  obtain ⟨hal, p, k, hp, hk, h1, h2⟩ := hb
  rcases w1H_pos P hp with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, -, -, -, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨hal, p, k, g, hk, h1, h2⟩
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · simp only [HKind.bits, bw_two7] at h2; right; omega
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'

theorem sc1_frame (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) {b : U64} (hb : Aligned b)
    (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ (H1).scBits p) : b ∈ (H1).frame := by
  obtain ⟨z, hz⟩ := hp
  exact ⟨hb, p, .sc z, hz, Or.inr (Or.inl ⟨z, rfl⟩), h1, by rw [Heap.scBits_eq hz] at h2; exact h2⟩

theorem scw1_frame (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) {K : U64} {k : Nat}
    (hk : K.val = k) (hK : k < 128) (h8 : k % 8 = 0) : wa p K ∈ (H1).frame := by
  have hb := P.w0.ib4k
  have hw := P.w0.ibw
  rcases w1Sc P hp with ⟨h, hz⟩ | ⟨rfl, hz⟩
  · obtain ⟨c, hc, e, -⟩ := memS P.w0 h
    have hv : (wa p K).val = p.val + k := wa_lit hk (by omega)
    exact sc1_frame P hp (show (wa p K).val % 8 = 0 by rw [hv]; omega) (by omega) (by rw [hz, bw_two8]; omega)
  · have hv : (wa (bwv SCb) K).val = (bwv SCb).val + k := wa_lit hk (by rw [vSC]; omega)
    exact sc1_frame P hp (show (wa (bwv SCb) K).val % 8 = 0 by rw [hv, vSC]; omega) (by omega)
      (by rw [hz, bw_two7, hv, vSC]; omega)

/-! ## The invariants -/

theorem w1_tcbPlaced (P : BootLay1 kb ib nc) : TcbPlaced (H1).tcbs := fun t ht => by
  rcases w1T P ht with h | rfl
  · exact boot_tcbPlaced P.w0 t h
  · exact ⟨by rw [vRT] <;> omega, by rw [vRT, bw_two12] <;> omega, by rw [vRT, bw_two12] <;> omega⟩

theorem w1_nodePlaced (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) : NodePlaced bst (H1).tcbs S1 c := by
  have N := boot_nodePlaced (r := r) (now := now) (mt := mt) P.w0 hc
  have hc' : c.val < nc := hc
  have := P.w0.nc128
  have := P.kbR
  refine ⟨N.align, N.fits, fun t ht => ?_⟩
  rcases w1T P ht with h | rfl
  · exact N.disj t h
  · show (bwv RTb).val + 2 ^ 12 ≤ kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv RTb).val
    rw [vRT]; omega

theorem rq_nil1 (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) (p : U64) (hp : p.val < 256) :
    bL.rqQ S1 c p = ⟨0#u64, 0#u64⟩ := by
  unfold LawfulStore.rqQ
  rw [nz1 P hc (rqOff_val hp) (by omega) (NZ.ge (by omega)) (by omega),
    nz1 P hc (rqTailOff_val hp) (by omega) (NZ.ge (by omega)) (by omega)]

theorem rel_nil1 (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) : bL.relQ S1 c = ⟨0#u64, 0#u64⟩ := by
  unfold LawfulStore.relQ
  have h1 : (layout.node.RELEASE_HEAD).val = 64 := by simp [layout.node.RELEASE_HEAD]
  have h2 : (core.num.U64.wrapping_add layout.node.RELEASE_HEAD 8#u64).val = 72 := by
    unfold layout.node.RELEASE_HEAD; rfl
  rw [nz1 P hc h1 (by omega) (by unfold NZ; decide) (by omega), nz1 P hc h2 (by omega) (by unfold NZ; decide) (by omega)]

theorem l1_zero1 (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) : bL.l1W S1 c = 0#u64 :=
  nz1 P hc l1Off_val (by omega) (NZ.ge (by omega)) (by omega)

theorem l2_zero1 (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ bootCs nc) (g : Nat) (hg : g < 4) :
    bL.l2W S1 c g = 0#u64 :=
  nz1 P hc (l2Off_val hg) (by omega) (NZ.ge (by omega)) (by omega)

/-- **`SchedQueuesInv` at `w1`** (every queue empty; the action thread the root TCB). -/
theorem w1_sqi (P : BootLay1 kb ib nc) :
    SchedQueuesInv bst (H1).tcbs (bootCs nc) (H1).omega H1 S1 (fun _ _ => []) (fun _ => []) where
  tcbs := w1_tcbPlaced P
  nodes c hc := w1_nodePlaced P hc
  cur := zero_cs P.w0
  aff t ht := by
    rcases m1_aff P ht with ⟨h, e⟩ | ⟨-, e⟩
    · rw [e]; obtain ⟨c, hc, h'⟩ := aff_of (r := r) (now := now) (mt := mt) P.w0 h
      rw [h']; exact cs_mem P.w0 hc
    · rw [e]; exact zero_cs P.w0
  prio t ht := m1_prio P ht
  ready c hc := ⟨⟨fun p hp => by rw [rq_nil1 P hc p hp]; exact QueueRel.nil,
      fun _ _ _ _ _ x hx => (List.not_mem_nil hx).elim⟩,
    ⟨fun p hp => by
      rw [l2_zero1 P hc _ (by omega)]
      simp,
    fun i hi => by
      rw [l1_zero1 P hc]
      simp only [show (0#u64).bv.getLsbD i = false by simp, Bool.false_eq_true, false_iff, not_and, not_not]
      intro h; rw [l2_zero1 P hc i h]⟩⟩
  release c hc := by rw [rel_nil1 P hc]; exact QueueRel.nil
  inQ _ _ _ _ _ h := (List.not_mem_nil h).elim
  inR _ _ _ h := (List.not_mem_nil h).elim
  queued t ht := by rw [m1_inq P ht]; simp
  released t ht := by rw [m1_inq P ht]; simp
  excl _ _ h := (List.not_mem_nil h).elim
  action := Or.inr (Or.inr (by rw [act1 P]; exact w1_rtT))
  runQ _ _ _ _ _ h := (List.not_mem_nil h).elim
  runR _ _ _ h := (List.not_mem_nil h).elim
  actOK _ := by
    rw [act1 P]
    refine ⟨?_, fun _ _ h => (List.not_mem_nil h).elim⟩
    rcases m1_st P (w1_rtT (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e⟩
    · obtain ⟨c, hc', e⟩ := bootH_tcbs h; rw [vRT] at e; have := P.ibR; omega
    · rw [e]; exact Or.inl bwR1
  eps := ⟨∅, fun _ => [], fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim,
    fun t ht _ hb => by
      rcases m1_st P ht with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hb
      · exact absurd hb bwNbl
      · exact absurd hb b1Nbl,
    fun t ht _ hs => by
      rcases m1_st P ht with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hs
      · rcases hs with h | h
        · exact absurd h bwN4
        · exact absurd h bwN3
      · rcases hs with h | h
        · exact absurd h b1N4
        · exact absurd h b1N3,
    fun t ht _ hs => by
      rcases m1_st P ht with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hs
      · exact absurd hs bwN6
      · exact absurd hs b1N6,
    fun e => ⟨fun he => he.elim, fun h => by
      rcases h with h | h
      · exact (noK1 P h (Or.inl rfl)).elim
      · exact (noK1 P h (Or.inr rfl)).elim⟩,
    fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim⟩
  curT := cur1_mem P
  idleT := w1_idleT P (bootH_tcbs (idle1_mem P))
  ksOut t ht := by
    have := P.kbR
    rcases w1T P ht with h | rfl
    · obtain ⟨c, hc, e⟩ := bootH_tcbs h
      have := P.w0.apart
      show t.val + 2 ^ 12 ≤ kb.val ∨ kb.val + 223488 ≤ t.val
      rw [bw_two12]; omega
    · show (bwv RTb).val + 2 ^ 12 ≤ kb.val ∨ kb.val + 223488 ≤ (bwv RTb).val
      rw [vRT]; omega
  omega a ha := by
    obtain ⟨hal, hr⟩ := omega1_pos P ha
    have hA := P.w0.apart
    have h128 := P.w0.nc128
    have := P.kbR
    have := P.ibR
    refine ⟨hal, fun t ht => ?_, fun c hc => ?_⟩
    · rcases w1T P ht with h | rfl
      · obtain ⟨c', hc', e⟩ := bootH_tcbs h
        rw [bw_two12]
        rcases hr with hr | hr | hr
        · obtain ⟨-, hr⟩ := omega_pos P.w0 hr
          rcases hr with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩ <;> omega
        all_goals omega
      · rw [vRT, bw_two12]
        rcases hr with hr | hr | hr
        · obtain ⟨-, hr⟩ := omega_pos P.w0 hr
          rcases hr with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩ <;> omega
        all_goals omega
    · have hc' : c.val < nc := hc
      show a.val < kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ a.val
      rcases hr with hr | hr | hr
      · obtain ⟨-, hr⟩ := omega_pos P.w0 hr
        rcases hr with ⟨h1, h2⟩ | ⟨c'', hc'', h1, h2⟩ <;> omega
      all_goals omega

  inqLt t ht := by rw [m1_inq P ht]; simp

/-- **`BoundInv` at `w1`.** -/
theorem w1_bound (P : BootLay1 kb ib nc) : BoundInv bst (H1).tcbs (H1).scs S1 where
  q t ht h := by rw [m1_inq P ht] at h; simp at h
  r t ht h := by rw [m1_inq P ht] at h; simp at h
  act h := sc1_ne0 P h
  idle := sc1_ne0 P (w1_idleT P (bootH_tcbs (idle1_mem P)))
  resume h := absurd (h.symm.trans (act1 P)).symm rt_ne0
  idleNB := by
    rcases m1_st P (w1_idleT P (bootH_tcbs (idle1_mem P))) with ⟨-, e⟩ | ⟨e1, -⟩
    · rw [e]; exact bwNbr
    · have := idle1_mem P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
      rw [e1] at this; obtain ⟨c, hc', e⟩ := bootH_tcbs this; rw [vRT] at e; have := P.ibR; omega
  sact t ht _ _ := sc1_mem P ht

/-- **`ReplyInv` at `w1`** (no reply object; no thread blocked on a reply or receiving). -/
theorem w1_reply (P : BootLay1 kb ib nc) : ReplyInv bst (H1).tcbs (H1).replies (H1).scs S1 where
  reply t ht h := by
    rcases m1_st P ht with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
    · exact absurd h bwN5
    · exact absurd h b1N5
  recv t ht h := by
    rcases m1_st P ht with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
    · exact absurd h bwN3
    · exact absurd h b1N3
  next _ hr := (noRp1 P hr).elim
  prev _ hr := (noRp1 P hr).elim
  back _ hr := (noRp1 P hr).elim
  screp c hc h := absurd (m1_scReply P hc) h
  idle c hc _ := m1_scReply P hc
  head _ hr := (noRp1 P hr).elim

/-- The debug links (`init_core_state`: core 0's list `idle₀ → root`). -/
theorem m1_dn (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ (H1).tcbs) : Tz (H1).tcbs (bL.mem S1 (dnA y)) := by
  rcases w1T P hy with h | rfl
  · obtain ⟨c, hc, e⟩ := bootH_tcbs h
    by_cases h0 : c = 0
    · subst h0
      have hw := P.w0.ibw
      have h0' := P.w0.ib4k
      have hdn : (wa y 3576#u64).val = ib.val + 3576 := by
        rw [wa_lit (n := 3576) (by simp) (by omega)]; omega
      rw [show bL.mem S1 (dnA y) = bwv RTb from (w1S_m (a := dnA y) (by show (wa y 3576#u64).val % 8 = 0; omega)).trans
        (w1M_dn0 P hdn)]
      exact Or.inr w1_rtT
    · rw [show bL.mem S1 (dnA y) = bL.mem S0 (dnA y) from
        w1_tI P h (K := 3576#u64) (by simp) (fun e' => by omega), m_dn P.w0 h]
      exact Or.inl rfl
  · rw [show bL.mem S1 (dnA (bwv RTb)) = 0#u64 from (w1_tR P (K := 3576#u64) (by simp)).trans (by simp [rtW])]
    exact Or.inl rfl

theorem m1_dp (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ (H1).tcbs) : Tz (H1).tcbs (bL.mem S1 (dpA y)) := by
  rcases w1T P hy with h | rfl
  · rw [show bL.mem S1 (dpA y) = bL.mem S0 (dpA y) from
      w1_tI P h (K := 3584#u64) (by simp) (fun _ => by simp), m_dp P.w0 h]
    exact Or.inl rfl
  · rw [show bL.mem S1 (dpA (bwv RTb)) = ib from (w1_tR P (K := 3584#u64) (by simp)).trans (by simp [rtW])]
    exact Or.inr (w1_idleT P ⟨0, P.w0.nc0, by omega⟩)

/-- **`ScExtra` at `w1`.** -/
theorem w1_scx (P : BootLay1 kb ib nc) : ScExtra bst (H1).tcbs (bootCs nc) (H1).scs (H1).ntfns S1 where
  bound t ht _ := by
    rcases m1_sc P ht with ⟨h, e⟩ | ⟨rfl, e⟩
    · obtain ⟨c, hc, et, h'⟩ := sc_of (r := r) (now := now) (mt := mt) P.w0 h
      rw [e, h']
      have hS := idS_mem P.w0 hc
      refine ⟨(w1_idleS P hS).1, (w1_sI P hS (K := layout.sc.TCB) (by simp [layout.sc.TCB])).trans
        ((scTcb_v P.w0 hc).trans (eqT P.w0 hc et).symm), ?_⟩
      rw [show bL.mem S1 (scCoreA (bwv (ib.val + c * 8192 + 4096))) = bwv c from
        (w1_sI P hS (K := layout.sc.CORE) (by simp [layout.sc.CORE])).trans (scCore_v P.w0 hc)]
      exact cs_mem P.w0 hc
    · rw [e]
      refine ⟨w1_rsc, ?_, ?_⟩
      · rcases m1_scTcb P (w1_rsc (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e'⟩
        · obtain ⟨c, hc', e2, -⟩ := memS P.w0 h; rw [vSC] at e2; have := P.ibR; omega
        · exact e'
      · rcases m1_scCore P (w1_rsc (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e'⟩
        · obtain ⟨c, hc', e2, -⟩ := memS P.w0 h; rw [vSC] at e2; have := P.ibR; omega
        · rw [e']; exact zero_cs P.w0
  cur := by rw [csc1 P, csc_v P.w0]; exact (w1_idleS P (idS_mem P.w0 (zero_cv P.w0))).1
  core c hc := scCore1_mem P hc
  bnd t ht h := absurd (m1_bound P ht) h
  nsc _ hn := (noNt1 P hn).elim
  tm := {
    npl := fun c hc => w1_nodePlaced P hc
    lt := fun y hy => by rw [m1_tl P hy]; exact Or.inl rfl
    rt := fun y hy => by rw [m1_tr P hy]; exact Or.inl rfl
    pt := fun y hy => by rw [m1_tp P hy]; exact Or.inl rfl
    root := fun c hc => by rw [nz1 P hc timer_root_val (by omega) (NZ.ge (by omega)) (by omega)]; exact Or.inl rfl
    min := fun c hc => by rw [nz1 P hc timer_min_val (by omega) (NZ.ge (by omega)) (by omega)]; exact Or.inl rfl
    core := fun y hy h => absurd (m1_td P hy) h
    dn := fun y hy => m1_dn P hy
    dp := fun y hy => m1_dp P hy
    dh := fun c hc => by
      rw [show bL.mem S1 (bL.nodeAt S1 c layout.node.DEBUG_TCBS) = bwv (ib.val + c.val * 8192) from
        (w1_node P hc (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS])).trans
          (node_t P.w0 hc debug_val (Or.inr (Or.inr rfl)))]
      exact Or.inr (w1_idleT P ⟨c.val, hc, idT_v P.w0 hc⟩) }
  ntb _ hn := (noNt1 P hn).elim
  rb := {
    tree := fun c hc => ⟨.leaf, {
        rep := TRB.Rep.leaf _ _ (nz1 P hc timer_root_val (by omega) (NZ.ge (by omega)) (by omega))
        nodup := List.nodup_nil
        inT := fun _ h => (List.not_mem_nil h).elim
        armed := fun _ h => (List.not_mem_nil h).elim
        core := fun _ h => (List.not_mem_nil h).elim
        sorted := List.Pairwise.nil
        bal := ⟨0, TRB.Bal.leaf⟩
        black := rfl
        min := nz1 P hc timer_min_val (by omega) (NZ.ge (by omega)) (by omega) }⟩
    armed := fun y hy h => absurd (m1_td P hy) h
    idle := fun y hy _ => ⟨m1_tl P hy, m1_tr P hy, m1_tp P hy⟩ }
  scn c hc h := absurd (m1_scNtfn P hc) h
  yt := ⟨fun c hc _ => scTcb1_mem P hc, fun t ht h => absurd (m1_yield P ht) h,
    fun c hc h => absurd (m1_scYf P hc) h⟩
  bs := {
    tb := fun t ht h => absurd (m1_bound P ht) h
    nt := fun _ hn => (noNt1 P hn).elim
    sn := fun c hc _ h => absurd (m1_scNtfn P hc) h }
  tsc p hp _ _ := by
    rcases m1_scTcb P hp with ⟨h, e⟩ | ⟨rfl, e⟩
    · rw [e]
      obtain ⟨c, hc, ep, h'⟩ := scTcb_of (r := r) (now := now) (mt := mt) P.w0 h
      rw [h']
      have hT := idT_mem P.w0 hc
      rcases m1_sc P (w1_idleT P (bootH_tcbs hT)) with ⟨-, e2⟩ | ⟨e3, -⟩
      · rw [e2]
        obtain ⟨c', hc', e', h''⟩ := sc_of (r := r) (now := now) (mt := mt) P.w0 hT
        rw [h'']
        apply UScalar.eq_of_val_eq
        rw [idT_v P.w0 hc] at e'
        rw [idS_v P.w0 hc', ep]
        omega
      · have := congrArg UScalar.val e3; rw [idT_v P.w0 hc, vRT] at this; have := P.ibR; omega
    · rw [e]
      rcases m1_sc P (w1_rtT (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e2⟩
      · obtain ⟨c, hc', e3⟩ := bootH_tcbs h; rw [vRT] at e3; have := P.ibR; omega
      · exact e2
  aff t ht h := by
    rcases m1_sc P ht with ⟨h1, e⟩ | ⟨rfl, e⟩
    · rcases m1_aff P ht with ⟨-, e2⟩ | ⟨e3, -⟩
      · rw [e2, e]
        obtain ⟨c, hc, -, h'⟩ := sc_of (r := r) (now := now) (mt := mt) P.w0 h1
        have hS := idS_mem P.w0 hc
        rw [h', show bL.mem S1 (scCoreA (bwv (ib.val + c * 8192 + 4096))) =
          bL.mem S0 (scCoreA (bwv (ib.val + c * 8192 + 4096))) from w1_sI P hS (K := layout.sc.CORE)
            (by simp [layout.sc.CORE]), ← h']
        exact boot_scAff P.w0 t h1 (sc_ne0 P.w0 h1)
      · subst e3; obtain ⟨c, hc', e3⟩ := bootH_tcbs h1; rw [vRT] at e3; have := P.ibR; omega
    · rcases m1_aff P ht with ⟨h1, -⟩ | ⟨-, e2⟩
      · obtain ⟨c, hc', e3⟩ := bootH_tcbs h1; rw [vRT] at e3; have := P.ibR; omega
      · rw [e2, e]
        rcases m1_scCore P (w1_rsc (kb := kb) (ib := ib) (nc := nc)) with ⟨h, -⟩ | ⟨-, e'⟩
        · obtain ⟨c, hc', e4, -⟩ := memS P.w0 h; rw [vSC] at e4; have := P.ibR; omega
        · exact e'

/-- The globals' words are tile words. -/
theorem ks_omΩ1 (P : BootLay1 kb ib nc) : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 →
    wa (LawfulStore.ksb (st := bst) S1) o ∈ (H1).omega :=
  fun o ho h8 => om_old P (ks_omΩ (r := r) (now := now) (mt := mt) P.w0 o ho h8)

theorem frame_ks1 (P : BootLay1 kb ib nc) {b : U64} (hb : b ∈ (H1).frame) :
    b.val + 8 ≤ kb.val ∨ kb.val + 223488 ≤ b.val := by
  rcases frame1_pos P hb with h | ⟨h1, h2⟩
  · exact frame_ks P.w0 h
  · have := P.kbR; omega

/-- **`SgOK` at `w1`.** -/
theorem w1_sgok (P : BootLay1 kb ib nc) : SgOK bst (H1).omega (H1).frame S1 where
  sub _ hb := Heap.frame_omega hb
  ks _ hb := frame_ks1 P hb
  ksΩ := ks_omΩ1 P

/-- The refill rings are well formed (`MIN_REFILLS` = 2 slots, at sizes 8 and 7). -/
theorem w1_wf (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (H1).scs) : RefillsWF bst S1 p ((H1).scBits p) := by
  have hb := P.w0.ib4k
  have hw := P.w0.ibw
  rcases w1Sc P hp with ⟨h, hz⟩ | ⟨rfl, hz⟩
  · obtain ⟨c, hc, e, -⟩ := memS P.w0 h
    rw [hz]
    refine ⟨⟨by omega, by rw [bw_two8]; omega, by rw [bw_two8]; omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [m1_rmax P hp]; unfold sporadic.MIN_REFILLS; decide
    · rw [m1_rmax P hp]; decide
    · rw [m1_rhead P hp, m1_rmax P hp]; decide
    · rw [m1_rtail P hp, m1_rmax P hp]; decide
  · rw [hz]
    refine ⟨⟨by omega, by rw [bw_two7, vSC] <;> norm_num, by rw [bw_two7, vSC] <;> norm_num⟩, ?_, ?_, ?_, ?_⟩
    · rw [m1_rmax P hp]; unfold sporadic.MIN_REFILLS; decide
    · rw [m1_rmax P hp]; decide
    · rw [m1_rhead P hp, m1_rmax P hp]; decide
    · rw [m1_rtail P hp, m1_rmax P hp]; decide

/-- **`SCsOK` at `w1`** (every SC active and well formed). -/
theorem w1_scsok (P : BootLay1 kb ib nc) :
    SCsOK bst (H1).tcbs (H1).omega (H1).frame (H1).scs (H1).scBits (H1).scs S1 where
  sub _ hb := Heap.frame_omega hb
  ks _ hb := frame_ks1 P hb
  ksΩ := ks_omΩ1 P
  disj t ht _ hne b hb := by
    have hc0 := zero_cv P.w0
    have hcs : bL.cscW S1 = bwv (ib.val + (0#u64 : U64).val * 8192 + 4096) := (csc1 P).trans (csc_v P.w0)
    have hS0 := (w1_idleS P (idS_mem P.w0 hc0))
    have v0 := idS_v P.w0 hc0
    rw [hcs] at hne ⊢
    rw [Heap.scBits_eq hS0.2]
    unfold Outside
    rw [v0, bw_two8]
    obtain ⟨h1, h2⟩ := hb
    rcases m1_sc P ht with ⟨h, e⟩ | ⟨rfl, e⟩
    · obtain ⟨c, hc, -, h'⟩ := sc_of (r := r) (now := now) (mt := mt) P.w0 h
      rw [e, h'] at hne h1 h2
      rw [Heap.scBits_eq (w1_idleS P (idS_mem P.w0 hc)).2, bw_two8] at h2
      have v1 := idS_v P.w0 hc
      have hn0 : c ≠ (0#u64 : U64).val := by
        rintro rfl
        exact hne rfl
      rw [v1] at h1 h2
      omega
    · rw [e] at h1 h2
      rw [Heap.scBits_eq w1H_sc, bw_two7, vSC] at h2
      rw [vSC] at h1
      have := P.ibR
      have := w0c
      omega
  all c hc := ⟨fun _ => w1_wf P hc,
    scw1_frame P hc (K := layout.sc.REFILL_MAX) (k := 72) (by simp [layout.sc.REFILL_MAX]) (by omega) (by omega),
    fun b hb hin => sc1_frame P hc hb hin.1 hin.2⟩
  act c hc := ⟨fun _ => by rw [m1_rmax P hc]; decide, fun _ => hc⟩
  spor c hc _ := hc
  spSg c hc := scw1_frame P hc (K := layout.sc.SPORADIC) (k := 64) (by simp [layout.sc.SPORADIC]) (by omega) (by omega)
  rep c hc _ := hc
  repSg c hc := scw1_frame P hc (K := layout.sc.REPLY) (k := 32) (by simp [layout.sc.REPLY]) (by omega) (by omega)
  scKs c hc := by
    have := P.kbR
    rcases w1Sc P hc with ⟨h, hb⟩ | ⟨rfl, hb⟩
    · obtain ⟨c', hc', e, -⟩ := memS P.w0 h
      have := P.w0.apart
      rw [hb, bw_two8]
      show c.val + 256 ≤ kb.val ∨ kb.val + 223488 ≤ c.val
      omega
    · show (bwv SCb).val + 2 ^ (H1).scBits (bwv SCb) ≤ kb.val ∨ kb.val + 223488 ≤ (bwv SCb).val
      rw [hb, bw_two7, vSC]; omega

/-- **`BXI` at the post-`create_root_task` witness `w1`** (module docstring). -/
theorem w1_bxi (P : BootLay1 kb ib nc) :
    BXI bst (H1).tcbs (bootCs nc) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs S1 :=
  ⟨⟨_, _, w1_sqi P⟩, w1_bound P,
    ⟨ObjsOK.of_heap (w1H_ok P) (w1H_zero P) _, w1_reply P, w1_scx P⟩, w1_sgok P, w1_scsok P⟩

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
