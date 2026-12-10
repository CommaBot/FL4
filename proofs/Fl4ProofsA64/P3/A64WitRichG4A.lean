/-
P3 (aarch64, A64 P7, line `rich`, E2): **`RichG4` (scheduler / IPC) at the rich world `w1r`.**

`richG4` proves every field of `RichG4` (`P3/A64WitRichRecA`) at the pre-`schedule` rich state: ghosts `richZA`, heap
`richH`, store `richS KB IB 1 …`, spec state `richSUA`, multi-core state `richMA`, `κ = w1SchedScCoreA IB`, `n = 1`.

Method: `w1_stage3` (`P3/Stage3BootA`) gives the `w1` record `J1`; each field is carried to `w1r` by two frame facts —
`richMem_old` (every word off the new slots, the Stage-2 block, the pool words, the root TCB's bound-VCPU word and the new
objects is `w1`'s) and `richK_cases` (a spec object off the new / replaced addresses is `w1`'s) — plus the one new thread
`tv` (`runningVM`, no SC, no queue links, zero registers), whose words are `tvW`.

Hypotheses: `sl ≥ MIN_BUDGET`, `specPtr r = armGlobalPtPtr`, `numNodes = 1`. No named premise. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Frames -/

section frame
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **A word off the root CNode, the Stage-2 block, the pool words and the root TCB's bound-VCPU word is `w1`'s.** -/
theorem richMem_old {b : U64} (hnc : nc ≤ 128)
    (h : b.val < RRn ∨ (RRn + 262144 ≤ b.val ∧ b.val < S2n ∧ b.val ≠ RTb + 3664 ∧ b.val ≠ PLn + 16 ∧
      b.val ≠ PLn + 24)) : bL.mem SR b = bL.mem S1 b := by
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), w1vFM_out (by omega),
    w1vM_keep (by omega) (by omega) (by omega)]

end frame

section kframe
variable {kb ib now mt sl : U64} {nc : Nat}

theorem richK_cases (p : Fl4SpecA64.ObjRef) :
    richKA kb ib nc now mt sl p = w1KA kb ib nc now mt sl p ∨ p = specPtr (bwv TVn) ∨ p = specPtr (bwv VRn) ∨
      p = specPtr (bwv VBn) ∨ p = specPtr (bwv RTb) ∨ p = specPtr (bwv RRb) ∨ (fl4Ptr p).val = S2n ∨
      (fl4Ptr p).val = HWn ∨ (fl4Ptr p).val = T2n ∨ (fl4Ptr p).val = UPn ∨ (fl4Ptr p).val = PLn ∨ p = specPtr (bwv FRn) := by
  by_cases h1 : p = specPtr (bwv TVn)
  · exact Or.inr (Or.inl h1)
  by_cases h2 : p = specPtr (bwv VRn)
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : p = specPtr (bwv VBn)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : p = specPtr (bwv RTb)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : p = specPtr (bwv RRb)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  by_cases g1 : (fl4Ptr p).val = S2n
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g1))))))
  by_cases g2 : (fl4Ptr p).val = HWn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g2)))))))
  by_cases g3 : (fl4Ptr p).val = T2n
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g3))))))))
  by_cases g4 : (fl4Ptr p).val = UPn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g4)))))))))
  by_cases g5 : (fl4Ptr p).val = PLn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g5))))))))))
  by_cases h6 : p = specPtr (bwv FRn)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))))))
  left
  unfold richKA w1vKA
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg g1, if_neg g2, if_neg g3, if_neg g4, if_neg g5]

set_option maxHeartbeats 1000000 in
/-- A spec SC of `w1r` is `w1`'s. -/
theorem richK_sc {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : richKA kb ib nc now mt sl p = some (.schedContext x n)) : w1KA kb ib nc now mt sl p = some (.schedContext x n) := by
  unfold richKA w1vKA at h
  split_ifs at h <;> first | exact h | (cases h)

set_option maxHeartbeats 1000000 in
/-- A spec TCB of `w1r` is `tv`, the bound root TCB, or `w1`'s. -/
theorem richK_tcb {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : richKA kb ib nc now mt sl p = some (.tcb x)) :
    (p = specPtr (bwv TVn) ∧ x = tcbVmA) ∨ (p = specPtr (bwv RTb) ∧ x = rootTcbBA) ∨
      w1KA kb ib nc now mt sl p = some (.tcb x) := by
  by_cases h1 : p = specPtr (bwv TVn)
  · subst h1; rw [richK_tv] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  by_cases h4 : p = specPtr (bwv RTb)
  · subst h4; rw [richK_rt] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  unfold richKA w1vKA at h
  split_ifs at h <;> first | (exact Or.inr (Or.inr h)) | (cases h)

end kframe

section g4
variable {r now mt sl : U64} {uw : U64 → U64}

theorem w1H_lt {q : U64} {k : HKind} (h : w1H KB IB 1 q = some k) : q.val < S2n := by
  have hp : 0 < 2 ^ k.bits := by positivity
  rcases w1H_pos lay1 h with ⟨-, hb⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨j, -, hj, -, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega

theorem rich_H_old {q : U64} (h : q.val < S2n) : richH KB IB 1 q = w1H KB IB 1 q := by
  unfold richH
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rich_H_cases {q : U64} {k : HKind} (h : richH KB IB 1 q = some k) :
    (q.val < S2n ∧ w1H KB IB 1 q = some k) ∨ k = .tcb ∨ k = .other 12 ∨ k = .other 21 ∨ k = .other 13 := by
  by_cases hq : q.val < S2n
  · exact Or.inl ⟨hq, by rwa [← rich_H_old hq]⟩
  · right
    unfold richH at h
    split_ifs at h <;> first | (cases h; simp) | (exact absurd (w1H_lt h) hq)

theorem rich_tcbs : (richH KB IB 1).tcbs = (w1H KB IB 1).tcbs ∪ {bwv TVn} := by
  ext q
  constructor
  · intro h
    by_cases hq : q.val < S2n
    · left; show w1H KB IB 1 q = some .tcb; rw [← rich_H_old hq]; exact h
    · right
      show q = bwv TVn
      have h' : richH KB IB 1 q = some .tcb := h
      unfold richH at h'
      split_ifs at h' with e1 <;>
        first | exact UScalar.eq_of_val_eq (e1.trans vTV.symm) | (cases h') | exact absurd (w1H_lt h') hq
  · rintro (h | h)
    · show richH KB IB 1 q = some .tcb
      rw [rich_H_old (w1H_lt h)]; exact h
    · have e : q = bwv TVn := h
      subst e
      show richH KB IB 1 (bwv TVn) = some .tcb
      unfold richH; rw [if_pos vTV]

theorem rich_scs : (richH KB IB 1).scs = (w1H KB IB 1).scs := by
  ext q
  constructor
  · rintro ⟨z, h⟩
    rcases rich_H_cases h with ⟨-, h'⟩ | e | e | e | e
    · exact ⟨z, h'⟩
    all_goals cases e
  · rintro ⟨z, h⟩
    exact ⟨z, by rw [rich_H_old (w1H_lt h)]; exact h⟩

theorem rich_scBits {c : U64} (hc : c ∈ (w1H KB IB 1).scs) :
    (richH KB IB 1).scBits c = (w1H KB IB 1).scBits c := by
  obtain ⟨z, hz⟩ := hc
  unfold Heap.scBits
  rw [rich_H_old (w1H_lt hz)]

theorem rich_C {c : U64} : c ∈ (richZA KB IB 1).C ↔ c ∈ (w1ZA KB IB 1).C := by
  show c ∈ (richH KB IB 1).scs ↔ c ∈ (w1H KB IB 1).scs
  rw [rich_scs]

theorem rich_T {t : U64} : t ∈ (richZA KB IB 1).T ↔ t ∈ (w1ZA KB IB 1).T ∨ t = bwv TVn := by
  show t ∈ (richH KB IB 1).tcbs ↔ t ∈ (w1H KB IB 1).tcbs ∨ t = bwv TVn
  rw [rich_tcbs]; rfl

theorem richK_small {p : Fl4SpecA64.ObjRef} (h : (fl4Ptr p).val < RRn) :
    richKA KB IB 1 now mt sl p = w1KA KB IB 1 now mt sl p := by
  have hv : ∀ q : U64, p = specPtr q → (fl4Ptr p).val = q.val := by
    rintro q rfl; rw [fl4Ptr_specPtr]
  rcases richK_cases (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) p with
    e | e | e | e | e | e | e | e | e | e | e | e
  · exact e
  all_goals first
    | (have := hv _ e; simp only [vTV, vVR, vVB, vRT', vRR, vFR] at this; omega)
    | omega

theorem richK_idleT {c : Nat} (hc : c < 1) :
    richKA KB IB 1 now mt sl (specPtr (idleTA IB c)) = w1KA KB IB 1 now mt sl (specPtr (idleTA IB c)) := by
  apply richK_small
  rw [fl4Ptr_specPtr, idleTA_val' layA hc]
  have := ibv
  omega

/-- A `w1` SC is below `RRn` or the root SC. -/
theorem w1_sc_val {c : U64} (hc : c ∈ (w1H KB IB 1).scs) : c.val < RRn ∨ c.val = SCb := by
  rcases w1H_scs lay1 hc with ⟨hb, -⟩ | ⟨e, -⟩
  · obtain ⟨j, hj, rfl⟩ := bootC_of layA hb
    left
    rw [idleSA_val' layA hj]
    have := ibv
    omega
  · exact Or.inr e

theorem richK_spec {q : U64} (h1 : q.val ≠ TVn) (h2 : q.val ≠ VRn) (h3 : q.val ≠ VBn) (h4 : q.val ≠ RTb)
    (h5 : q.val ≠ RRb) (g1 : q.val ≠ S2n) (g2 : q.val ≠ HWn) (g3 : q.val ≠ T2n) (g4 : q.val ≠ UPn)
    (g5 : q.val ≠ PLn) (h6 : q.val ≠ FRn) : richKA KB IB 1 now mt sl (specPtr q) = w1KA KB IB 1 now mt sl (specPtr q) := by
  rcases richK_cases (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) (specPtr q) with
    e | e | e | e | e | e | e | e | e | e | e | e
  · exact e
  · exact absurd (by simpa [vTV] using congrArg UScalar.val (specPtr_inj e)) h1
  · exact absurd (by simpa [vVR] using congrArg UScalar.val (specPtr_inj e)) h2
  · exact absurd (by simpa [vVB] using congrArg UScalar.val (specPtr_inj e)) h3
  · exact absurd (by simpa [vRT'] using congrArg UScalar.val (specPtr_inj e)) h4
  · exact absurd (by simpa [vRR] using congrArg UScalar.val (specPtr_inj e)) h5
  · exact absurd (by rwa [fl4Ptr_specPtr] at e) g1
  · exact absurd (by rwa [fl4Ptr_specPtr] at e) g2
  · exact absurd (by rwa [fl4Ptr_specPtr] at e) g3
  · exact absurd (by rwa [fl4Ptr_specPtr] at e) g4
  · exact absurd (by rwa [fl4Ptr_specPtr] at e) g5
  · exact absurd (by simpa [vFR] using congrArg UScalar.val (specPtr_inj e)) h6

theorem richK_scName {c : U64} (hc : c ∈ (w1H KB IB 1).scs) :
    richKA KB IB 1 now mt sl (scNameA (w1MA IB 1) c) = w1KA KB IB 1 now mt sl (scNameA (w1MA IB 1) c) := by
  have hv := w1_sc_val hc
  unfold scNameA
  split_ifs
  · exact richK_small (by rw [fl4Ptr_idleSc]; omega)
  · exact richK_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

theorem scNameA_richMA (c : U64) : scNameA (richMA IB 1) c = scNameA (w1MA IB 1) c := rfl

theorem rich_ipcTh {th : TypedHeapA} : IpcThA th ∅ ∅ ∅ :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
    fun _ h => absurd h (Set.notMem_empty _)⟩

theorem rich_utIpc {H : Heap} : UtIpcHeapA H ∅ ∅ ∅ :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
    fun _ h => absurd h (Set.notMem_empty _)⟩

theorem rich_ipcSorted {σ : Fl4SpecA64.State Unit} : IpcSortedA (specPtr '' ∅) (specPtr '' ∅) σ :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem rich_ipcHeapCov (hJ : IpcHeapCovA (w1H KB IB 1) ∅ ∅ ∅) : IpcHeapCovA (richH KB IB 1) ∅ ∅ ∅ := by
  refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_⟩
  · rcases rich_H_cases h with ⟨-, h'⟩ | e | e | e | e
    · exact hJ.ntfn p h'
    all_goals cases e
  · rcases rich_H_cases h with ⟨-, h'⟩ | e | e | e | e
    · exact hJ.ep p h'
    all_goals cases e
  · rcases rich_H_cases h with ⟨-, h'⟩ | e | e | e | e
    · exact hJ.reply p h'
    all_goals cases e

theorem tcbVmA_buf : tcbVmA.tcbIpcBuffer.toNat % 1024 = 0 := by
  simp [tcbVmA, Fl4SpecA64.defaultTcb]

theorem rootTcbBA_buf : rootTcbBA.tcbIpcBuffer.toNat % 1024 = 0 := by
  simp [rootTcbBA, rootTcbA, BitVec.toNat_ofNat]

theorem rich_bufAl {uw : U64 → U64}
    (hJ : UtBufAlA (w1ZA KB IB 1).T (w1SUA KB IB 1 now mt sl uw)) :
    UtBufAlA (richZA KB IB 1).T (richSUA KB IB 1 now mt sl uw) := by
  intro t ht y hy
  have hy' : richKA KB IB 1 now mt sl (specPtr t) = some (.tcb y) := hy
  have ht' : t ∈ (w1ZA KB IB 1).T ∨ t = bwv TVn := rich_T.1 ht
  rcases richK_tcb hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h
  · exact tcbVmA_buf
  · exact rootTcbBA_buf
  · rcases ht' with ht' | rfl
    · exact hJ t ht' y h
    · rw [richK_tv] at hy'; cases hy'; exact tcbVmA_buf

theorem bufW_val {b k : U64} (hb : b.val + 1024 < 2 ^ 64) (hk : k.val < 128) :
    (bufW b k).val = b.val + 8 * k.val := by
  simp [bufW, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

theorem tvAddr : TcbAddr (bwv TVn) :=
  ⟨by rw [vTV]; norm_num, by rw [vTV]; norm_num, by rw [vTV]; norm_num⟩

theorem rich_tcbPlaced (h : TcbPlaced (w1ZA KB IB 1).T) : TcbPlaced (richZA KB IB 1).T := fun t ht =>
  (rich_T.1 ht).elim (h t) (fun e => e ▸ tvAddr)

theorem w1Bf_rng {a : U64} (h : BufW w1BfA a) : IPb ≤ a.val ∧ a.val < IPb + 1024 := by
  obtain ⟨bp, hbp, k, hk, rfl⟩ := h
  have : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
  subst this
  rw [bufW_val (by rw [vIP]; norm_num) hk, vIP]
  omega

theorem w1Bf_off {a : U64} (h : BufW w1BfA a) : a.val < TVn := by
  have := w1Bf_rng h; omega

theorem rich_iplaced (hJ : IPlacedA ∅ (w1ZA KB IB 1).T ∅ ∅ w1BfA) :
    IPlacedA ∅ (richZA KB IB 1).T ∅ ∅ w1BfA := by
  have hp := rich_tcbPlaced hJ.n.tcb
  have hbt : ∀ a, BufW w1BfA a → ∀ t ∈ (richZA KB IB 1).T, a.val < t.val ∨ t.val + 4096 ≤ a.val := by
    intro a ha t ht
    rcases rich_T.1 ht with ht | rfl
    · exact hJ.e.bt a ha t ht
    · left; rw [vTV]; exact w1Bf_off ha
  exact
    { n := ⟨hp, fun n h => absurd h (Set.notMem_empty _), fun n h => absurd h (Set.notMem_empty _)⟩
      e := ⟨hp, fun e h => absurd h (Set.notMem_empty _), fun e h => absurd h (Set.notMem_empty _),
        fun e h => absurd h (Set.notMem_empty _), fun e h => absurd h (Set.notMem_empty _),
        fun e h => absurd h (Set.notMem_empty _), hJ.e.balign, hbt, fun a _ e h => absurd h (Set.notMem_empty _),
        fun a _ r h => absurd h (Set.notMem_empty _), hJ.e.binj⟩
      ne := fun n h => absurd h (Set.notMem_empty _)
      nr := fun n h => absurd h (Set.notMem_empty _)
      nb := fun n h => absurd h (Set.notMem_empty _) }

theorem rich_ipcPlace (hJ : IpcSchedPlacementA (w1ZA KB IB 1).th ∅ ∅ ∅ w1BfA) :
    IpcSchedPlacementA (richZA KB IB 1).th ∅ ∅ ∅ w1BfA := by
  refine ⟨fun n h => absurd h (Set.notMem_empty _), fun n h => absurd h (Set.notMem_empty _),
    fun n h => absurd h (Set.notMem_empty _), fun b hb => ?_⟩
  obtain ⟨p, len, hp, hlo, hhi⟩ := hJ.buffer b hb
  have hbv : b.val < TVn := w1Bf_off hb
  have hib : b.val < IPb + 1024 := by
    obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
    have : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    subst this
    rw [bufW_val (by rw [vIP]; norm_num) hk, vIP]
    omega
  have h1 : p ≠ bwv TVn := fun e => by rw [e, vTV] at hlo; omega
  have h2 : ¬(p = bwv VRn ∨ p = bwv VBn) := by
    rintro (e | e)
    · rw [e, vVR] at hlo; omega
    · rw [e, vVB] at hlo; omega
  by_cases h3 : p = bwv FRn
  · refine ⟨p, 2 ^ 21, ?_, hlo, ?_⟩
    · show richThA KB IB 1 p = _
      unfold richThA w1vThA; rw [if_neg h1, if_neg h2, if_pos h3]
    · rw [h3, vFR] at hlo ⊢; omega
  · refine ⟨p, len, ?_, hlo, hhi⟩
    show richThA KB IB 1 p = _
    unfold richThA w1vThA; rw [if_neg h1, if_neg h2, if_neg h3]; exact hp

section tvfacts
variable {r now mt sl : U64} {uw : U64 → U64}

local notation "mR" => bL.mem (richS KB IB 1 r now mt sl uw)

theorem tvMem {b : U64} {o : Nat} (ho : o < 4096) (hb : b.val = TVn + o) : mR b = tvW o := by
  refine richMem_val (fun _ => richFM_tv (by omega) ho hb) (fun hna => tvW_un ?_)
  have : ¬ b.val % 8 = 0 := hna
  omega

theorem tvMemW {K : U64} (hK : K.val < 4096) : mR (wa (bwv TVn) K) = tvW K.val :=
  tvMem hK (by rw [tw_val tvAddr hK, vTV])

theorem tv_zero {K : U64} (hK : K.val < 4096) (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3672) (h3 : K.val ≠ 3440)
    (h4 : K.val ≠ 3448) : mR (wa (bwv TVn) K) = 0#u64 := by
  rw [tvMemW hK]; unfold tvW
  rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem tv_regs (i : U64) (hi : i.val < 37) : mR (Endp.regA (bwv TVn) i) = 0#u64 := by
  rw [tvMem (o := 256 + 8 * i.val) (by omega) (by rw [Endp.regA_val tvAddr hi, vTV]; omega)]
  unfold tvW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem tv_TcbRelE : TcbRelE ∅ mR (bwv TVn) tcbVmA := by
  have hst : mR (stA (bwv TVn)) = 8#u64 := by
    rw [stA_eq, tvMemW (by decide)]; rfl
  have hprio : mR (prioA (bwv TVn)) = 255#u64 := by
    rw [prioA_eq', tvMemW (by decide)]; rfl
  have hfault : mR (tFaultA (bwv TVn)) = 0#u64 := tv_zero (K := 3376#u64) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; rfl
  · intro e h; simp [tcbVmA, Fl4SpecA64.epBlocked] at h
  · intro e d h; simp [tcbVmA] at h
  · intro e r d h; simp [tcbVmA] at h
  · intro r h; simp [tcbVmA] at h
  · intro r
    rw [tv_regs _ (regIdxA_lt r)]
    simp only [tcbVmA]
    first | rfl | simp
  · rw [hprio]; rfl
  · rw [hfault]; simp [tcbVmA, Fl4SpecA64.defaultTcb]
  · rw [hfault]; simp [tcbVmA, Fl4SpecA64.defaultTcb]
  · have : mR (tBoundA (bwv TVn)) = 0#u64 := tv_zero (K := 3368#u64) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [this]; simp [tcbVmA, Fl4SpecA64.defaultTcb, optRef]
  · simp [FaultRel, FaultRel', tcbVmA, Fl4SpecA64.defaultTcb, hfault]

theorem tv_TcbRel1 : TcbRel1 mR (bwv TVn) tcbVmA := by
  have hst : mR (stA (bwv TVn)) = 8#u64 := by
    rw [stA_eq, tvMemW (by decide)]; rfl
  have hprio : mR (prioA (bwv TVn)) = 255#u64 := by
    rw [prioA_eq', tvMemW (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hst]; rfl
  · intro n h; simp [tcbVmA] at h
  · have : mR (badgeRegA (bwv TVn)) = 0#u64 := by
      rw [badgeRegA_eq]
      exact tv_zero (K := 256#u64) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [this]; simp [badgeOf, tcbVmA]
  · rw [hprio]; rfl

theorem sb_val {t : U64} (hP : TcbAddr t) : (sbWordA t).val = t.val + 64 := by
  unfold sbWordA
  have e1 : (layout.tcb.SLOT_BUFFER : U64).val = 2 := by simp [layout.tcb.SLOT_BUFFER]
  have e2 : (layout.cte.SIZE : U64).val = 32 := by simp [layout.cte.SIZE]
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
  have := hP.fits
  rw [wa_valP, core.num.U64.wrapping_mul_val_eq, e1, e2, hsz]
  omega

theorem sb8_val {t : U64} (hP : TcbAddr t) : (wa (sbWordA t) 8#u64).val = t.val + 72 := by
  rw [wa_valP, sb_val hP]
  have := hP.fits
  have h8 : (8#u64 : U64).val = 8 := rfl
  rw [h8]; omega

end tvfacts

theorem w1_tcb_pos {t : U64} (h : t ∈ (w1H KB IB 1).tcbs) : t.val + 4096 ≤ RRn ∨ t.val = RTb := by
  have h' : w1H KB IB 1 t = some .tcb := h
  rcases w1H_pos lay1 h' with ⟨-, hb⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨j, -, -, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · left; simp [HKind.bits] at hb; omega
  · cases e
  · right; exact e
  · cases e
  · cases e
  · cases e

theorem tf_old {t a : U64} (ht : t ∈ (w1H KB IB 1).tcbs) (h : Endp.TF t a ∨ Endp.TL t a) :
    a.val < RRn ∨ (RRn + 262144 ≤ a.val ∧ a.val < S2n ∧ a.val ≠ RTb + 3664 ∧ a.val ≠ PLn + 16 ∧
      a.val ≠ PLn + 24) := by
  have hb : t.val ≤ a.val ∧ a.val < t.val + 4096 ∧ a.val ≠ t.val + 3664 := by
    rcases h with h | h <;> (simp only [Endp.TF, Endp.TL, Endp.TOffN] at h; omega)
  rcases w1_tcb_pos ht with h1 | h1 <;> omega

theorem rich_bufOld {b : U64} (h : BufW w1BfA b) :
    b.val < RRn ∨ (RRn + 262144 ≤ b.val ∧ b.val < S2n ∧ b.val ≠ RTb + 3664 ∧ b.val ≠ PLn + 16 ∧
      b.val ≠ PLn + 24) := by
  have := w1Bf_rng h; omega

section epfacts
variable {r now mt sl : U64} {uw : U64 → U64}

theorem rich_agree : Agree (bL.mem (w1S KB IB 1 r now mt sl uw)) (bL.mem (richS KB IB 1 r now mt sl uw))
    (EFoot (w1H KB IB 1).tcbs ∅ ∅ w1BfA) := by
  intro a _ h
  refine richMem_old (by norm_num) ?_
  rcases h with ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨t, ht, h⟩ | h
  · exact absurd he (Set.notMem_empty _)
  · exact absurd he (Set.notMem_empty _)
  · exact tf_old ht h
  · exact rich_bufOld h

theorem rich_TcbRelE_old {t : U64} {x : Fl4SpecA64.Tcb} (hP : TcbPlaced (w1H KB IB 1).tcbs)
    (ht : t ∈ (w1H KB IB 1).tcbs) (h : TcbRelE ∅ (bL.mem (w1S KB IB 1 r now mt sl uw)) t x) :
    TcbRelE ∅ (bL.mem (richS KB IB 1 r now mt sl uw)) t x :=
  h.frame (hP t ht) (fun a ha hf => rich_agree a ha (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl hf⟩))))

end epfacts

theorem rich_tcbbound {t a : U64} (ht : t ∈ (w1H KB IB 1).tcbs)
    (hb : t.val ≤ a.val ∧ a.val < t.val + 4096 ∧ a.val ≠ t.val + 3664) :
    a.val < RRn ∨ (RRn + 262144 ≤ a.val ∧ a.val < S2n ∧ a.val ≠ RTb + 3664 ∧ a.val ≠ PLn + 16 ∧
      a.val ≠ PLn + 24) := by
  rcases w1_tcb_pos ht with h1 | h1 <;> omega

section oldfacts
variable {r now mt sl : U64} {uw : U64 → U64}

theorem rich_oldAt {t a : U64} {o : Nat} (ht : t ∈ (w1H KB IB 1).tcbs) (ho : o < 4096) (hn : o ≠ 3664)
    (ha : a.val = t.val + o) :
    bL.mem (richS KB IB 1 r now mt sl uw) a = bL.mem (w1S KB IB 1 r now mt sl uw) a :=
  richMem_old (by norm_num) (rich_tcbbound ht ⟨by omega, by omega, by omega⟩)

theorem rich_oldF {t K : U64} (hP : TcbAddr t) (ht : t ∈ (w1H KB IB 1).tcbs) (hK : K.val < 4096)
    (hn : K.val ≠ 3664) :
    bL.mem (richS KB IB 1 r now mt sl uw) (wa t K) = bL.mem (w1S KB IB 1 r now mt sl uw) (wa t K) :=
  rich_oldAt ht hK hn (tw_val hP hK)

theorem rich_sbwords {t : U64} (hP : TcbAddr t) (ht : t ∈ (w1H KB IB 1).tcbs) :
    bL.mem (richS KB IB 1 r now mt sl uw) (sbWordA t) = bL.mem (w1S KB IB 1 r now mt sl uw) (sbWordA t) ∧
    bL.mem (richS KB IB 1 r now mt sl uw) (wa (sbWordA t) 8#u64) =
      bL.mem (w1S KB IB 1 r now mt sl uw) (wa (sbWordA t) 8#u64) :=
  ⟨rich_oldAt (o := 64) ht (by norm_num) (by norm_num) (sb_val hP),
   rich_oldAt (o := 72) ht (by norm_num) (by norm_num) (sb8_val hP)⟩

end oldfacts

theorem rich_tcb_old {now mt sl : U64} {t : U64} {x : Fl4SpecA64.Tcb} (ht : t ∈ (w1H KB IB 1).tcbs)
    (hx : w1KA KB IB 1 now mt sl (specPtr t) = some (.tcb x)) :
    ∃ y, richKA KB IB 1 now mt sl (specPtr t) = some (.tcb y) ∧ (y = x ∨ (y = rootTcbBA ∧ x = rootTcbA)) := by
  rcases w1_tcb_pos ht with h | h
  · refine ⟨x, ?_, Or.inl rfl⟩
    rw [richK_small (by rw [fl4Ptr_specPtr]; omega)]; exact hx
  · have e : t = bwv RTb := UScalar.eq_of_val_eq (h.trans vRT'.symm)
    subst e
    rw [w1KA_rt] at hx; cases hx
    exact ⟨_, richK_rt, Or.inr ⟨rfl, rfl⟩⟩

theorem tcbRelE_root {R : Set U64} {m : U64 → U64} {t : U64} (h : TcbRelE R m t rootTcbA) :
    TcbRelE R m t rootTcbBA :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩

theorem tcbRel1_root {m : U64 → U64} {t : U64} (h : TcbRel1 m t rootTcbA) : TcbRel1 m t rootTcbBA :=
  ⟨h.1, h.2, h.3, h.4⟩

end g4

end

end Fl4ProofsA64.P3.Wit
