/-
P1 (aarch64, A64-Boot gen 2): **`BXI` at the idle-only boot witness `w0`** (`BootWit`; Architect ruling 05:13Z,
item 2). `BXI` is `EntryInvA.bxi`, the large piece of the S1a interface. The x86_64 counterpart is jboot's
`P3/JBootBlk.lean` (`w0_sqi`, `w0_bound`, `w0_objs`, `w0_reply`, `w0_scx`, `w0_scsok`, `w0_sgok`), there at one core
and a concrete image; here every lemma is at `nc` cores (`0 < nc ≤ 128`) of the parametric state `bootS`.

Sets: TCBs `T = H.tcbs` (the `nc` idle TCBs), cores **`bootCs nc`** (`c < nc`), `Ω = H.omega` (the idle SCs' words,
the globals' and ASID table's tiles), `Sg = H.frame` (the idle SCs' words), no reply, no notification, SCs
`Scs = H.scs` (the idle SCs, size exponent 8), active SCs `Ac = H.scs` (every idle SC has `REFILL_MAX` = 2).

* **`boot_sqi`** (`SchedQueuesInv`: every ready, release and endpoint queue empty, each node's bitmap zero, the
  current and idle thread core 0's idle TCB, action resume), **`boot_bound`** (`BoundInv`: the idle threads hold
  their SCs, the idle state 7 is not blocked);
* **`boot_reply`** (`ReplyInv`), **`boot_scx`** (`ScExtra`: each idle SC bound to its thread on its core, each node's
  timer tree empty, each core's debug list its idle thread, `ScAff`), `XInv` with `ObjsOK.of_heap`;
* **`boot_sgok`** (`SgOK`), **`boot_scsok`** (`SCsOK`: the refill rings well formed, `MIN_REFILLS` = 2 slots of the
  256-byte SC's 10);
* **`boot_bxi`**: `BXI bst H.tcbs (bootCs nc) H.omega H H.frame H.replies H.scs H.ntfns H.scBits H.scs (bootS …)`.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootWit
import Fl4ProofsA64.P1.QueueBudget2
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

/-- **The boot cores** `c < nc`. -/
def bootCs (nc : Nat) : Set U64 := {c | c.val < nc}

variable {kb ib r now mt : U64} {nc : Nat}

/-! ## Addresses and sets -/

theorem w0c : (0#u64 : U64).val = 0 := by simp

theorem zero_cv (P : BootLay kb ib nc) : (0#u64 : U64).val < nc := by rw [w0c]; exact P.nc0

theorem zero_cs (P : BootLay kb ib nc) : (0#u64 : U64) ∈ bootCs nc := zero_cv P

theorem cs_mem (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) : bwv c ∈ bootCs nc := by
  show (bwv c).val < nc
  rw [bwv_val (by have := P.nc128; omega)]; exact hc

theorem idT_v (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) : (bwv (ib.val + c * 8192)).val = ib.val + c * 8192 :=
  bwv_val (by have := P.ibw; omega)

theorem idS_v (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) :
    (bwv (ib.val + c * 8192 + 4096)).val = ib.val + c * 8192 + 4096 :=
  bwv_val (by have := P.ibw; omega)

theorem idT_mem (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) : bwv (ib.val + c * 8192) ∈ (bootH kb ib nc).tcbs :=
  bootH_tcb ⟨c, hc, idT_v P hc⟩

theorem idS_some (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) :
    bootH kb ib nc (bwv (ib.val + c * 8192 + 4096)) = some (.sc 8) := by
  have hv := idS_v P hc
  have h1 : ¬ IdleT ib nc (bwv (ib.val + c * 8192 + 4096)) := fun ⟨c', _, e⟩ => by omega
  have h2 : IdleS ib nc (bwv (ib.val + c * 8192 + 4096)) := ⟨c, hc, hv⟩
  simp only [bootH, h1, h2, ↓reduceIte]

theorem idS_mem (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) :
    bwv (ib.val + c * 8192 + 4096) ∈ (bootH kb ib nc).scs := ⟨8, idS_some P hc⟩

theorem eqT (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) {t : U64} (e : t.val = ib.val + c * 8192) :
    t = bwv (ib.val + c * 8192) := UScalar.eq_of_val_eq (by rw [e, idT_v P hc])

theorem zero_nT (P : BootLay kb ib nc) : (0#u64 : U64) ∉ (bootH kb ib nc).tcbs := fun h => by
  obtain ⟨c, -, e⟩ := bootH_tcbs h
  have := P.ib0
  rw [w0c] at e; omega

theorem memS (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) :
    ∃ c, c < nc ∧ p.val = ib.val + c * 8192 + 4096 ∧ bootH kb ib nc p = some (.sc 8) := by
  obtain ⟨z, hz⟩ := hp
  rcases bootH_pos P hz with ⟨-, e, -⟩ | ⟨c, hc, ⟨-, e⟩ | ⟨e1, e⟩⟩
  · cases e
  · cases e
  · cases e
    exact ⟨c, hc, e1, hz⟩

theorem scBits_v (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) :
    (bootH kb ib nc).scBits p = 8 := by
  obtain ⟨-, -, -, h⟩ := memS P hp
  exact Heap.scBits_eq h

theorem bootH_kind (P : BootLay kb ib nc) {p : U64} {k : HKind} (h : bootH kb ib nc p = some k) :
    k = .tcb ∨ k = .sc 8 ∨ k = .other 6 := by
  rcases bootH_pos P h with ⟨-, e, -⟩ | ⟨c, hc, ⟨-, e⟩ | ⟨-, e⟩⟩
  · exact Or.inr (Or.inr e)
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

theorem noRp (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).replies) : False := by
  rcases bootH_kind P (show bootH kb ib nc p = some .reply from hp) with e | e | e <;> cases e

theorem noNt (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).ntfns) : False := by
  rcases bootH_kind P (show bootH kb ib nc p = some .ntfn from hp) with e | e | e <;> cases e

theorem noK (P : BootLay kb ib nc) {p : U64} {k : HKind} (hp : bootH kb ib nc p = some k)
    (h : k = .ep ∨ k = .ntfn) : False := by
  rcases bootH_kind P hp with e | e | e <;> rcases h with h | h <;> rw [h] at e <;> cases e

/-- Null is no boot-heap object. -/
theorem bootH_zero (P : BootLay kb ib nc) : bootH kb ib nc 0#u64 = none := by
  rcases h : bootH kb ib nc 0#u64 with _ | k
  · rfl
  · exfalso
    have := P.kb0
    have := P.ib0
    rcases bootH_pos P h with ⟨-, -, -, h1, -⟩ | ⟨c, hc, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> rw [w0c] at * <;> omega

/-- Where an `Ω` word lies: a tile of the globals or the ASID table, or an idle SC. -/
theorem omega_pos (P : BootLay kb ib nc) {a : U64} (ha : a ∈ (bootH kb ib nc).omega) : a.val % 8 = 0 ∧
    ((kb.val ≤ a.val ∧ (a.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ a.val ∧ a.val < kb.val + 773376))) ∨
     ∃ c, c < nc ∧ ib.val + c * 8192 + 4096 ≤ a.val ∧ a.val < ib.val + c * 8192 + 4352) := by
  obtain ⟨hal, p, k, hp, hk, h1, h2⟩ := ha
  refine ⟨hal, ?_⟩
  rcases bootH_pos P hp with ⟨-, rfl, -, b1, c1⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
  · simp only [HKind.bits, bw_two6] at h2; left; omega
  · rcases hk with e' | ⟨z, e'⟩ | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · simp only [HKind.bits, bw_two8] at h2; right; exact ⟨c, hc, by omega, by omega⟩

/-- A frame word is a word of an idle SC. -/
theorem frame_pos (P : BootLay kb ib nc) {b : U64} (hb : b ∈ (bootH kb ib nc).frame) :
    ∃ c, c < nc ∧ ib.val + c * 8192 + 4096 ≤ b.val ∧ b.val < ib.val + c * 8192 + 4352 := by
  obtain ⟨-, p, k, hp, hk, h1, h2⟩ := hb
  rcases bootH_pos P hp with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · rcases hk with e' | ⟨z, e'⟩ | ⟨e', -⟩ <;> cases e'
  · simp only [HKind.bits, bw_two8] at h2; exact ⟨c, hc, by omega, by omega⟩

theorem sc_frame (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) {b : U64} (hb : Aligned b)
    (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 256) : b ∈ (bootH kb ib nc).frame := by
  obtain ⟨c, hc, e, hz⟩ := memS P hp
  exact ⟨hb, p, .sc 8, hz, Or.inr (Or.inl ⟨8, rfl⟩), h1, by simp only [HKind.bits, bw_two8]; exact h2⟩

theorem scw_frame (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) {K : U64} {k : Nat}
    (hk : K.val = k) (hK : k < 256) (h8 : k % 8 = 0) : wa p K ∈ (bootH kb ib nc).frame := by
  obtain ⟨c, hc, e, -⟩ := memS P hp
  have hw := P.ibw
  have hb := P.ib4k
  have hv : (wa p K).val = p.val + k := wa_lit hk (by omega)
  exact sc_frame P hp (show (wa p K).val % 8 = 0 by rw [hv]; omega) (by omega) (by omega)

/-! ## Reading the words -/

/-- A word of an idle TCB. -/
theorem tw (P : BootLay kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4096) : ∃ c, c < nc ∧ t.val = ib.val + c * 8192 ∧
      bL.mem (bootS kb ib nc r now mt) (wa t K) = tcbW ib c k := by
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  exact ⟨c, hc, e, (bootS_mem P _).trans ((tcbM (K := K) P hc e (by omega)).trans (by rw [hk]))⟩

theorem tz (P : BootLay kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4096) (hz : TZ k) : bL.mem (bootS kb ib nc r now mt) (wa t K) = 0#u64 := by
  obtain ⟨c, -, -, h⟩ := tw (r := r) (now := now) (mt := mt) P ht hk hK
  rw [h]; exact tcbW_zero hz

/-- A word of an idle SC. -/
theorem sw (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 256) : ∃ c, c < nc ∧ p.val = ib.val + c * 8192 + 4096 ∧
      bL.mem (bootS kb ib nc r now mt) (wa p K) = scW ib c now mt k := by
  obtain ⟨c, hc, e, -⟩ := memS P hp
  exact ⟨c, hc, e, (bootS_mem P _).trans ((scM (K := K) P hc e (by omega)).trans (by rw [hk]))⟩

theorem sz (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 256) (hz : SZ k) : bL.mem (bootS kb ib nc r now mt) (wa p K) = 0#u64 := by
  obtain ⟨c, -, -, h⟩ := sw (r := r) (now := now) (mt := mt) P hp hk hK
  rw [h]; exact scW_zero hz

/-- A word of a node of `bootCs nc`. -/
theorem nw (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4288) :
    bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) c K) = nodeW ib c.val now k :=
  (bootS_mem P _).trans ((nodeM (o := K) P hc (by omega)).trans (by rw [hk]))

theorem nz (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k)
    (hK : k < 4288) (hz : NZ k) :
    bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) c K) = 0#u64 :=
  (nw P hc hk hK).trans (nodeW_zero hz)

theorem NZ.ge {o : Nat} (h : 89 ≤ o) : NZ o := by unfold NZ; omega

/-- A node's thread words (`CUR_THREAD`, `IDLE_THREAD`, `DEBUG_TCBS`). -/
theorem node_t (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k)
    (h : k = 0 ∨ k = 8 ∨ k = 88) :
    bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) c K) = bwv (ib.val + c.val * 8192) := by
  rw [nw P hc hk (by omega)]
  unfold nodeW
  rw [if_pos h]

/-- A node's SC words (`CUR_SC`, `IDLE_SC`). -/
theorem node_s (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) {K : U64} {k : Nat} (hk : K.val = k)
    (h : k = 24 ∨ k = 32) :
    bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) c K) =
      bwv (ib.val + c.val * 8192 + 4096) := by
  rw [nw P hc hk (by omega)]
  unfold nodeW
  rw [if_neg (by omega), if_pos h]

/-! ### The idle TCBs' words -/

section tcbw
variable (P : BootLay kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs)
include P ht

theorem m_st : bL.mem (bootS kb ib nc r now mt) (stA t) = 7#u64 := by
  rw [stA_eq]
  obtain ⟨c, -, -, h⟩ := tw (r := r) (now := now) (mt := mt) P ht (K := 3328#u64) (k := 3328) (by simp) (by omega)
  rw [h]; simp [tcbW]

theorem m_prio : bL.mem (bootS kb ib nc r now mt) (prioA t) = 0#u64 :=
  tz P ht (K := 3448#u64) (k := 3448) (by simp) (by omega) (by unfold TZ; decide)
theorem m_inq : bL.mem (bootS kb ib nc r now mt) (inqA t) = 0#u64 :=
  tz P ht (K := 3592#u64) (k := 3592) (by simp) (by omega) (by unfold TZ; decide)
theorem m_bound : bL.mem (bootS kb ib nc r now mt) (boundA t) = 0#u64 :=
  tz P ht (K := 3368#u64) (k := 3368) (by simp) (by omega) (by unfold TZ; decide)
theorem m_yield : bL.mem (bootS kb ib nc r now mt) (yieldA t) = 0#u64 :=
  tz P ht (K := 3472#u64) (k := 3472) (by simp) (by omega) (by unfold TZ; decide)
theorem m_td : bL.mem (bootS kb ib nc r now mt) (tdA t) = 0#u64 :=
  tz P ht (K := 3528#u64) (k := 3528) (by simp) (by omega) (by unfold TZ; decide)
theorem m_tl : bL.mem (bootS kb ib nc r now mt) (tlA t) = 0#u64 :=
  tz P ht (K := 3544#u64) (k := 3544) (by simp) (by omega) (by unfold TZ; decide)
theorem m_tr : bL.mem (bootS kb ib nc r now mt) (trA t) = 0#u64 :=
  tz P ht (K := 3552#u64) (k := 3552) (by simp) (by omega) (by unfold TZ; decide)
theorem m_tp : bL.mem (bootS kb ib nc r now mt) (tpA t) = 0#u64 :=
  tz P ht (K := 3560#u64) (k := 3560) (by simp) (by omega) (by unfold TZ; decide)
theorem m_dn : bL.mem (bootS kb ib nc r now mt) (dnA t) = 0#u64 :=
  tz P ht (K := 3576#u64) (k := 3576) (by simp) (by omega) (by unfold TZ; decide)
theorem m_dp : bL.mem (bootS kb ib nc r now mt) (dpA t) = 0#u64 :=
  tz P ht (K := 3584#u64) (k := 3584) (by simp) (by omega) (by unfold TZ; decide)

/-- An idle thread's `SC` word is its core's idle SC. -/
theorem sc_of : ∃ c, c < nc ∧ t.val = ib.val + c * 8192 ∧
    bL.mem (bootS kb ib nc r now mt) (scA t) = bwv (ib.val + c * 8192 + 4096) := by
  obtain ⟨c, hc, e, h⟩ := tw (r := r) (now := now) (mt := mt) P ht (K := 3464#u64) (k := 3464) (by simp) (by omega)
  exact ⟨c, hc, e, h.trans (by simp [tcbW])⟩

theorem aff_of : ∃ c, c < nc ∧ bL.mem (bootS kb ib nc r now mt) (affA t) = bwv c := by
  obtain ⟨c, hc, -, h⟩ := tw (r := r) (now := now) (mt := mt) P ht (K := 3520#u64) (k := 3520) (by simp) (by omega)
  exact ⟨c, hc, h.trans (by simp [tcbW])⟩

theorem sc_mem : bL.mem (bootS kb ib nc r now mt) (scA t) ∈ (bootH kb ib nc).scs := by
  obtain ⟨c, hc, -, h⟩ := sc_of (r := r) (now := now) (mt := mt) P ht
  rw [h]; exact idS_mem P hc

theorem sc_ne0 : bL.mem (bootS kb ib nc r now mt) (scA t) ≠ 0#u64 := by
  obtain ⟨c, hc, -, h⟩ := sc_of (r := r) (now := now) (mt := mt) P ht
  rw [h]
  intro e
  have := congrArg UScalar.val e
  rw [idS_v P hc, w0c] at this
  omega

end tcbw

/-! ### The idle SCs' words -/

section scw
variable (P : BootLay kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs)
include P hp

theorem rmax_v : bL.rmax (bootS kb ib nc r now mt) p = 2#u64 := by
  obtain ⟨c, -, -, h⟩ := sw (r := r) (now := now) (mt := mt) P hp (K := layout.sc.REFILL_MAX) (k := 72)
    (by simp [layout.sc.REFILL_MAX]) (by omega)
  exact h.trans (by simp [scW])

theorem rhead_v : bL.rhead (bootS kb ib nc r now mt) p = 0#u64 :=
  sz P hp (K := layout.sc.REFILL_HEAD) (k := 80) (by simp [layout.sc.REFILL_HEAD]) (by omega) (by unfold SZ; decide)

theorem rtail_v : bL.rtail (bootS kb ib nc r now mt) p = 1#u64 := by
  obtain ⟨c, -, -, h⟩ := sw (r := r) (now := now) (mt := mt) P hp (K := layout.sc.REFILL_TAIL) (k := 88)
    (by simp [layout.sc.REFILL_TAIL]) (by omega)
  exact h.trans (by simp [scW])

theorem m_scReply : bL.mem (bootS kb ib nc r now mt) (scReplyA p) = 0#u64 :=
  sz P hp (K := layout.sc.REPLY) (k := 32) (by simp [layout.sc.REPLY]) (by omega) (by unfold SZ; decide)
theorem m_scNtfn : bL.mem (bootS kb ib nc r now mt) (scNtfnA p) = 0#u64 :=
  sz P hp (K := layout.sc.NTFN) (k := 40) (by simp [layout.sc.NTFN]) (by omega) (by unfold SZ; decide)
theorem m_scYf : bL.mem (bootS kb ib nc r now mt) (scYieldFromA p) = 0#u64 :=
  sz P hp (K := layout.sc.YIELD_FROM) (k := 56) (by simp [layout.sc.YIELD_FROM]) (by omega) (by unfold SZ; decide)

/-- An idle SC's `TCB` word is its core's idle TCB. -/
theorem scTcb_of : ∃ c, c < nc ∧ p.val = ib.val + c * 8192 + 4096 ∧
    bL.mem (bootS kb ib nc r now mt) (scTcbA p) = bwv (ib.val + c * 8192) := by
  obtain ⟨c, hc, e, h⟩ := sw (r := r) (now := now) (mt := mt) P hp (K := layout.sc.TCB) (k := 24)
    (by simp [layout.sc.TCB]) (by omega)
  exact ⟨c, hc, e, h.trans (by simp [scW])⟩

theorem scCore_of : ∃ c, c < nc ∧ bL.mem (bootS kb ib nc r now mt) (scCoreA p) = bwv c := by
  obtain ⟨c, hc, -, h⟩ := sw (r := r) (now := now) (mt := mt) P hp (K := layout.sc.CORE) (k := 16)
    (by simp [layout.sc.CORE]) (by omega)
  exact ⟨c, hc, h.trans (by simp [scW])⟩

theorem scTcb_mem : bL.mem (bootS kb ib nc r now mt) (scTcbA p) ∈ (bootH kb ib nc).tcbs := by
  obtain ⟨c, hc, -, h⟩ := scTcb_of (r := r) (now := now) (mt := mt) P hp
  rw [h]; exact idT_mem P hc

/-- **The idle SCs' refill rings are well formed.** -/
theorem boot_wf : RefillsWF bst (bootS kb ib nc r now mt) p ((bootH kb ib nc).scBits p) := by
  obtain ⟨c, hc, e, -⟩ := memS P hp
  have hb := P.ib4k
  have hw := P.ibw
  rw [scBits_v P hp]
  refine ⟨⟨by omega, by rw [bw_two8]; omega, by rw [bw_two8]; omega⟩, ?_, ?_, ?_, ?_⟩
  · rw [rmax_v P hp]; unfold sporadic.MIN_REFILLS; decide
  · rw [rmax_v P hp]; decide
  · rw [rhead_v P hp, rmax_v P hp]; decide
  · rw [rtail_v P hp, rmax_v P hp]; decide

end scw

theorem scTcb_v (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) :
    bL.mem (bootS kb ib nc r now mt) (scTcbA (bwv (ib.val + c * 8192 + 4096))) = bwv (ib.val + c * 8192) :=
  (bootS_mem P _).trans ((scM (K := layout.sc.TCB) P hc (idS_v P hc) (by simp [layout.sc.TCB])).trans (by simp [scW, layout.sc.TCB]))

theorem scCore_v (P : BootLay kb ib nc) {c : Nat} (hc : c < nc) :
    bL.mem (bootS kb ib nc r now mt) (scCoreA (bwv (ib.val + c * 8192 + 4096))) = bwv c :=
  (bootS_mem P _).trans ((scM (K := layout.sc.CORE) P hc (idS_v P hc) (by simp [layout.sc.CORE])).trans (by simp [scW, layout.sc.CORE]))

/-! ### Core 0's node: the current and idle thread and SC, the action -/

theorem act_v (P : BootLay kb ib nc) : bL.actionW (bootS kb ib nc r now mt) = 0#u64 :=
  nz (c := 0#u64) P (zero_cs P) act_val (by omega) (by unfold NZ; decide)

theorem cur_mem (P : BootLay kb ib nc) : bL.curW (bootS kb ib nc r now mt) ∈ (bootH kb ib nc).tcbs := by
  show bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.CUR_THREAD) ∈ _
  rw [node_t P (zero_cs P) curth0 (Or.inl rfl)]
  exact idT_mem P (zero_cv P)

theorem idle_mem (P : BootLay kb ib nc) : bL.idleW (bootS kb ib nc r now mt) ∈ (bootH kb ib nc).tcbs := by
  show bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.IDLE_THREAD) ∈ _
  rw [node_t P (zero_cs P) idle8 (Or.inr (Or.inl rfl))]
  exact idT_mem P (zero_cv P)

theorem csc_v (P : BootLay kb ib nc) :
    bL.cscW (bootS kb ib nc r now mt) = bwv (ib.val + (0#u64 : U64).val * 8192 + 4096) :=
  node_s (c := 0#u64) (K := layout.node.CUR_SC) P (zero_cs P) (k := 24) (by simp [layout.node.CUR_SC]) (Or.inl rfl)

/-! ### The nodes' queues -/

theorem rq_nil (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) (p : U64) (hp : p.val < 256) :
    bL.rqQ (bootS kb ib nc r now mt) c p = ⟨0#u64, 0#u64⟩ := by
  unfold LawfulStore.rqQ
  rw [nz P hc (rqOff_val hp) (by omega) (NZ.ge (by omega)), nz P hc (rqTailOff_val hp) (by omega) (NZ.ge (by omega))]

theorem l1_zero (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) :
    bL.l1W (bootS kb ib nc r now mt) c = 0#u64 :=
  nz P hc l1Off_val (by omega) (NZ.ge (by omega))

theorem l2_zero (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) (g : Nat) (hg : g < 4) :
    bL.l2W (bootS kb ib nc r now mt) c g = 0#u64 :=
  nz P hc (l2Off_val hg) (by omega) (NZ.ge (by omega))

theorem rel_nil (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) :
    bL.relQ (bootS kb ib nc r now mt) c = ⟨0#u64, 0#u64⟩ := by
  unfold LawfulStore.relQ
  have h1 : (layout.node.RELEASE_HEAD).val = 64 := by simp [layout.node.RELEASE_HEAD]
  have h2 : (core.num.U64.wrapping_add layout.node.RELEASE_HEAD 8#u64).val = 72 := by
    unfold layout.node.RELEASE_HEAD; rfl
  rw [nz P hc h1 (by omega) (by unfold NZ; decide), nz P hc h2 (by omega) (by unfold NZ; decide)]

/-! ## Placement -/

theorem boot_tcbPlaced (P : BootLay kb ib nc) : TcbPlaced (bootH kb ib nc).tcbs := fun t ht => by
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  have := P.ib0
  have := P.ib4k
  have := P.ibw
  exact ⟨by omega, by rw [bw_two12]; omega, by rw [bw_two12]; omega⟩

theorem boot_nodePlaced (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) :
    NodePlaced bst (bootH kb ib nc).tcbs (bootS kb ib nc r now mt) c := by
  have hc' : c.val < nc := hc
  have := P.kb64
  have := P.kbw
  have := P.nc128
  have hA := P.apart
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · show (kb.val + 223488 + c.val * 4288) % 8 = 0
    omega
  · show kb.val + 223488 + c.val * 4288 + 4288 ≤ 2 ^ 64
    omega
  · obtain ⟨c', hc'', e⟩ := bootH_tcbs ht
    show t.val + 2 ^ 12 ≤ kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ t.val
    rw [bw_two12]; omega

/-! ## The thread states -/

theorem bwN4 : (7#u64) ≠ sched.TS_BLOCKED_ON_SEND := by unfold sched.TS_BLOCKED_ON_SEND; decide
theorem bwN3 : (7#u64) ≠ sched.TS_BLOCKED_ON_RECV := by unfold sched.TS_BLOCKED_ON_RECV; decide
theorem bwN6 : (7#u64) ≠ sched.TS_BLOCKED_ON_NTFN := by unfold sched.TS_BLOCKED_ON_NTFN; decide
theorem bwN5 : (7#u64) ≠ sched.TS_BLOCKED_ON_REPLY := by unfold sched.TS_BLOCKED_ON_REPLY; decide

theorem bwNbl : ¬ Blocked (7#u64) := by
  rintro (h | h | h)
  · exact bwN4 h
  · exact bwN3 h
  · exact bwN6 h

theorem bwNbr : ¬ BlockedR (7#u64) := by
  rintro (h | h)
  · exact bwNbl h
  · exact bwN5 h

/-! ## The invariants -/

/-- **`SchedQueuesInv` at `w0`** (every queue empty). -/
theorem boot_sqi (P : BootLay kb ib nc) :
    SchedQueuesInv bst (bootH kb ib nc).tcbs (bootCs nc) (bootH kb ib nc).omega (bootH kb ib nc)
      (bootS kb ib nc r now mt) (fun _ _ => []) (fun _ => []) where
  tcbs := boot_tcbPlaced P
  nodes c hc := boot_nodePlaced P hc
  cur := zero_cs P
  aff t ht := by
    obtain ⟨c, hc, h⟩ := aff_of (r := r) (now := now) (mt := mt) P ht
    rw [h]; exact cs_mem P hc
  prio t ht := by rw [m_prio P ht]; simp
  ready c hc := ⟨⟨fun p hp => by rw [rq_nil P hc p hp]; exact QueueRel.nil,
      fun _ _ _ _ _ x hx => (List.not_mem_nil hx).elim⟩,
    ⟨fun p hp => by
      rw [l2_zero P hc _ (by omega)]
      simp,
    fun i hi => by
      rw [l1_zero P hc]
      simp only [show (0#u64).bv.getLsbD i = false by simp, Bool.false_eq_true, false_iff, not_and, not_not]
      intro h; rw [l2_zero P hc i h]⟩⟩
  release c hc := by rw [rel_nil P hc]; exact QueueRel.nil
  inQ _ _ _ _ _ h := (List.not_mem_nil h).elim
  inR _ _ _ h := (List.not_mem_nil h).elim
  queued t ht := by rw [m_inq P ht]; simp
  released t ht := by rw [m_inq P ht]; simp
  excl _ _ h := (List.not_mem_nil h).elim
  action := Or.inl (act_v P)
  runQ _ _ _ _ _ h := (List.not_mem_nil h).elim
  runR _ _ _ h := (List.not_mem_nil h).elim
  actOK h := by rw [act_v P] at h; exact absurd h (zero_nT P)
  eps := ⟨∅, fun _ => [], fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim,
    fun t ht _ hb => by rw [m_st P ht] at hb; exact absurd hb bwNbl,
    fun t ht _ hs => by
      rw [m_st P ht] at hs
      rcases hs with h | h
      · exact absurd h bwN4
      · exact absurd h bwN3,
    fun t ht _ hs => by rw [m_st P ht] at hs; exact absurd hs bwN6,
    fun e => ⟨fun he => he.elim, fun h => by
      rcases h with h | h
      · exact (noK P h (Or.inl rfl)).elim
      · exact (noK P h (Or.inr rfl)).elim⟩,
    fun _ he => he.elim, fun _ he => he.elim, fun _ he => he.elim⟩
  curT := cur_mem P
  idleT := idle_mem P
  ksOut t ht := by
    obtain ⟨c, hc, e⟩ := bootH_tcbs ht
    have := P.apart
    show t.val + 2 ^ 12 ≤ kb.val ∨ kb.val + 223488 ≤ t.val
    rw [bw_two12]; omega
  omega a ha := by
    obtain ⟨hal, hr⟩ := omega_pos P ha
    have hA := P.apart
    have h128 := P.nc128
    refine ⟨hal, fun t ht => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', e⟩ := bootH_tcbs ht
      rw [bw_two12]
      rcases hr with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩ <;> omega
    · have hc' : c.val < nc := hc
      show a.val < kb.val + 223488 + c.val * 4288 ∨ kb.val + 223488 + c.val * 4288 + 4288 ≤ a.val
      rcases hr with ⟨h1, h2⟩ | ⟨c'', hc'', h1, h2⟩ <;> omega

  inqLt t ht := by rw [m_inq P ht]; simp

/-- **`BoundInv` at `w0`.** -/
theorem boot_bound (P : BootLay kb ib nc) :
    BoundInv bst (bootH kb ib nc).tcbs (bootH kb ib nc).scs (bootS kb ib nc r now mt) where
  q t ht h := by rw [m_inq P ht] at h; simp at h
  r t ht h := by rw [m_inq P ht] at h; simp at h
  act h := by rw [act_v P] at h; exact absurd h (zero_nT P)
  idle := sc_ne0 P (idle_mem P)
  resume _ := sc_ne0 P (cur_mem P)
  idleNB := by rw [m_st P (idle_mem P)]; exact bwNbr
  sact t ht _ _ := sc_mem P ht

/-- **`ReplyInv` at `w0`** (no reply object; the idle state is neither blocked on a reply nor receiving). -/
theorem boot_reply (P : BootLay kb ib nc) :
    ReplyInv bst (bootH kb ib nc).tcbs (bootH kb ib nc).replies (bootH kb ib nc).scs (bootS kb ib nc r now mt) where
  reply t ht h := by rw [m_st P ht] at h; exact absurd h bwN5
  recv t ht h := by rw [m_st P ht] at h; exact absurd h bwN3
  next _ hr := (noRp P hr).elim
  prev _ hr := (noRp P hr).elim
  back _ hr := (noRp P hr).elim
  screp c hc h := absurd (m_scReply P hc) h
  idle c hc _ := m_scReply P hc
  head _ hr := (noRp P hr).elim

/-- **`ScExtra` at `w0`** (each idle SC bound to its thread, on its core; empty timer trees; each core's debug list
its idle thread). -/
theorem boot_scx (P : BootLay kb ib nc) :
    ScExtra bst (bootH kb ib nc).tcbs (bootCs nc) (bootH kb ib nc).scs (bootH kb ib nc).ntfns
      (bootS kb ib nc r now mt) where
  bound t ht _ := by
    obtain ⟨c, hc, e, h⟩ := sc_of (r := r) (now := now) (mt := mt) P ht
    rw [h]
    exact ⟨idS_mem P hc, by rw [scTcb_v P hc]; exact (eqT P hc e).symm, by rw [scCore_v P hc]; exact cs_mem P hc⟩
  cur := by rw [csc_v P]; exact idS_mem P (zero_cv P)
  core c hc := by
    obtain ⟨c', hc', h⟩ := scCore_of (r := r) (now := now) (mt := mt) P hc
    rw [h]; exact cs_mem P hc'
  bnd t ht h := absurd (m_bound P ht) h
  nsc _ hn := (noNt P hn).elim
  tm := {
    npl := fun c hc => boot_nodePlaced P hc
    lt := fun y hy => by rw [m_tl P hy]; exact Or.inl rfl
    rt := fun y hy => by rw [m_tr P hy]; exact Or.inl rfl
    pt := fun y hy => by rw [m_tp P hy]; exact Or.inl rfl
    root := fun c hc => by rw [nz P hc timer_root_val (by omega) (NZ.ge (by omega))]; exact Or.inl rfl
    min := fun c hc => by rw [nz P hc timer_min_val (by omega) (NZ.ge (by omega))]; exact Or.inl rfl
    core := fun y hy h => absurd (m_td P hy) h
    dn := fun y hy => by rw [m_dn P hy]; exact Or.inl rfl
    dp := fun y hy => by rw [m_dp P hy]; exact Or.inl rfl
    dh := fun c hc => by
      rw [node_t P hc debug_val (Or.inr (Or.inr rfl))]
      exact Or.inr (idT_mem P hc) }
  ntb _ hn := (noNt P hn).elim
  rb := {
    tree := fun c hc => ⟨.leaf, {
        rep := TRB.Rep.leaf _ _ (nz P hc timer_root_val (by omega) (NZ.ge (by omega)))
        nodup := List.nodup_nil
        inT := fun _ h => (List.not_mem_nil h).elim
        armed := fun _ h => (List.not_mem_nil h).elim
        core := fun _ h => (List.not_mem_nil h).elim
        sorted := List.Pairwise.nil
        bal := ⟨0, TRB.Bal.leaf⟩
        black := rfl
        min := nz P hc timer_min_val (by omega) (NZ.ge (by omega)) }⟩
    armed := fun y hy h => absurd (m_td P hy) h
    idle := fun y hy _ => ⟨m_tl P hy, m_tr P hy, m_tp P hy⟩ }
  scn c hc h := absurd (m_scNtfn P hc) h
  yt := ⟨fun c hc _ => scTcb_mem P hc, fun t ht h => absurd (m_yield P ht) h, fun c hc h => absurd (m_scYf P hc) h⟩
  bs := {
    tb := fun t ht h => absurd (m_bound P ht) h
    nt := fun _ hn => (noNt P hn).elim
    sn := fun c hc _ h => absurd (m_scNtfn P hc) h }
  tsc p hp _ _ := by
    obtain ⟨c, hc, e, h⟩ := scTcb_of (r := r) (now := now) (mt := mt) P hp
    rw [h]
    obtain ⟨c', hc', e', h'⟩ := sc_of (r := r) (now := now) (mt := mt) P (idT_mem P hc)
    rw [h']
    apply UScalar.eq_of_val_eq
    rw [idT_v P hc] at e'
    rw [idS_v P hc', e]
    omega
  aff := boot_scAff P

/-- The globals' words are tile words. -/
theorem ks_omΩ (P : BootLay kb ib nc) : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 →
    wa (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) o ∈ (bootH kb ib nc).omega :=
  fun o ho h8 => ks_omega P ((ks64H_ok kb P.kb64 P.kbw).2.2.1 o ho h8)

theorem frame_ks (P : BootLay kb ib nc) {b : U64} (hb : b ∈ (bootH kb ib nc).frame) :
    b.val + 8 ≤ kb.val ∨ kb.val + 223488 ≤ b.val := by
  obtain ⟨c, hc, h1, h2⟩ := frame_pos P hb
  have := P.apart
  omega

/-- **`SgOK` at `w0`.** -/
theorem boot_sgok (P : BootLay kb ib nc) :
    SgOK bst (bootH kb ib nc).omega (bootH kb ib nc).frame (bootS kb ib nc r now mt) where
  sub _ hb := Heap.frame_omega hb
  ks _ hb := frame_ks P hb
  ksΩ := ks_omΩ P

/-- **`SCsOK` at `w0`** (every idle SC active and well formed; the current SC core 0's). -/
theorem boot_scsok (P : BootLay kb ib nc) :
    SCsOK bst (bootH kb ib nc).tcbs (bootH kb ib nc).omega (bootH kb ib nc).frame (bootH kb ib nc).scs
      (bootH kb ib nc).scBits (bootH kb ib nc).scs (bootS kb ib nc r now mt) where
  sub _ hb := Heap.frame_omega hb
  ks _ hb := frame_ks P hb
  ksΩ := ks_omΩ P
  disj t ht _ hne b hb := by
    obtain ⟨c, hc, -, h⟩ := sc_of (r := r) (now := now) (mt := mt) P ht
    have hc0 := zero_cv P
    rw [csc_v P] at hne ⊢
    rw [h] at hne hb
    rw [scBits_v P (idS_mem P hc)] at hb
    rw [scBits_v P (idS_mem P hc0)]
    have v1 := idS_v P hc
    have v0 := idS_v P hc0
    have hn0 : c ≠ (0#u64 : U64).val := by
      rintro rfl
      exact hne rfl
    obtain ⟨h1, h2⟩ := hb
    unfold Outside
    rw [v0, bw_two8]
    rw [v1, bw_two8] at h2
    rw [v1] at h1
    omega
  all c hc := ⟨fun _ => boot_wf P hc,
    scw_frame P hc (K := layout.sc.REFILL_MAX) (k := 72) (by simp [layout.sc.REFILL_MAX]) (by omega) (by omega),
    fun b hb hin => by
      rw [scBits_v P hc] at hin
      obtain ⟨h1, h2⟩ := hin
      rw [bw_two8] at h2
      exact sc_frame P hc hb h1 h2⟩
  act c hc := ⟨fun _ => by rw [rmax_v P hc]; decide, fun _ => hc⟩
  spor c hc _ := hc
  spSg c hc := scw_frame P hc (K := layout.sc.SPORADIC) (k := 64) (by simp [layout.sc.SPORADIC]) (by omega) (by omega)
  rep c hc _ := hc
  repSg c hc := scw_frame P hc (K := layout.sc.REPLY) (k := 32) (by simp [layout.sc.REPLY]) (by omega) (by omega)
  scKs c hc := by
    obtain ⟨c', hc', e, -⟩ := memS P hc
    have := P.apart
    rw [scBits_v P hc, bw_two8]
    show c.val + 256 ≤ kb.val ∨ kb.val + 223488 ≤ c.val
    omega

/-- **`BXI` at the idle-only boot witness `w0`** (module docstring). -/
theorem boot_bxi (P : BootLay kb ib nc) :
    BXI bst (bootH kb ib nc).tcbs (bootCs nc) (bootH kb ib nc).omega (bootH kb ib nc) (bootH kb ib nc).frame
      (bootH kb ib nc).replies (bootH kb ib nc).scs (bootH kb ib nc).ntfns (bootH kb ib nc).scBits
      (bootH kb ib nc).scs (bootS kb ib nc r now mt) :=
  ⟨⟨_, _, boot_sqi P⟩, boot_bound P,
    ⟨ObjsOK.of_heap (bootH_ok P) (bootH_zero P) _, boot_reply P, boot_scx P⟩, boot_sgok P, boot_scsok P⟩

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
