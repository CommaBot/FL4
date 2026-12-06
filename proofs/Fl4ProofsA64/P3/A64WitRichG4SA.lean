/-
P3 (aarch64, A64 P7, line `rich`, E2-sched): **the scheduler-class fields of `RichG4` at the rich world `w1r`.**

One standalone lemma `rich_<field>` per field (`sq`, `sr`, `schedValid`, `sinv`, `sidle`, `idleAll`, `mcp`, `yieldRel`,
`domOK`, `ipiZero`, `symL`, `blkQ`), each with exactly the type `RichG4`'s field has at `richS` / `richSUA` / `richMA`
(`P3/A64WitRichG4A`: `richG4` assembles them). Method: the `w1` record `J1` (`w1_stage3`) plus the frames `richMem_old` /
`richK_cases`, and direct facts for the new thread `tv` and the bound root TCB. No premise; new module.
-/
import Fl4ProofsA64.P3.A64WitRichG4A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g4s
variable {r now mt sl : U64} {uw : U64 → U64}

local notation "SR" => richS KB IB 1 r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "σR" => richSUA KB IB 1 now mt sl uw

set_option hygiene false in
/-- The `w1` record `J1` (as in `richG4`). -/
local macro "getJ1" : tactic => `(tactic| have J1 := w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1
    canon1.2.2 hsc1 hsk1 (fun (_ : Unit) _ => True) (a := ()) r now mt sl uw trivial (le_of_eq h1.symm) (le_of_eq h1)
    hsl hr (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) trivial trivial)

/-! ## Shared reads -/

/-- Every word below `RRn` (the kernel-state block, the idle area) is `w1`'s. -/
theorem s_mem_ks {b : U64} (h : b.val < RRn) : bL.mem SR b = bL.mem S1 b := richMem_old (by norm_num) (Or.inl h)

/-- A node word (core `< 128`, offset `< 4288`) is `w1`'s. -/
theorem s_node {c o : U64} (hc : c.val < 128) (ho : o.val < 4288) :
    bL.mem SR (LawfulStore.nodeAt (st := bst) SR c o) = bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 c o) := by
  have e : LawfulStore.nodeAt (st := bst) SR c o = LawfulStore.nodeAt (st := bst) S1 c o := rfl
  rw [e]
  apply s_mem_ks
  have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
  have hf : (LawfulStore.ksb (st := bst) S1).val + ksSizeA ≤ 2 ^ 64 := by
    rw [hk]; unfold ksSizeA; norm_num
  rw [nodeAt_valSc hf hc ho, hk]
  omega

/-- The current core's node word. -/
theorem s_nodeA {o : U64} (ho : o.val < 4288) :
    bL.mem SR (LawfulStore.nodeAt (st := bst) SR (LawfulStore.cpu (st := bst) SR) o) =
      bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 (LawfulStore.cpu (st := bst) S1) o) :=
  s_node (c := 0#u64) (by decide) ho

/-- A `w1` TCB is an idle TCB (below `RRn`) or the root TCB. -/
theorem s_tcb_lt {t : U64} (ht : t ∈ (w1H KB IB 1).tcbs) : t.val + 4096 ≤ RRn ∨ t.val = RTb := by
  rcases w1H_tcbs lay1 ht with ⟨c, hc, e⟩ | e
  · left
    rw [ibv] at e
    omega
  · exact Or.inr e

/-- A TCB word (offset `< 4096`, not the bound-VCPU word) of a `w1` TCB is `w1`'s. -/
theorem s_tcbW {t K : U64} (ht : t ∈ (w1H KB IB 1).tcbs) (hK : K.val < 4096) (hne : K.val ≠ 3664) :
    bL.mem SR (wa t K) = bL.mem S1 (wa t K) := by
  have hv : (wa t K).val = t.val + K.val := by
    rw [wa_valP]
    rcases s_tcb_lt ht with h | h <;> omega
  refine richMem_old (by norm_num) ?_
  rcases s_tcb_lt ht with h | h
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- A `w1` TCB at `w1`'s spec heap is a TCB at `w1r`'s (the root TCB becomes the bound one). -/
theorem s_up {t : U64} (ht : t ∈ (w1H KB IB 1).tcbs) {x0 : Fl4SpecA64.Tcb}
    (h : w1KA KB IB 1 now mt sl (specPtr t) = some (.tcb x0)) :
    ∃ x, richKA KB IB 1 now mt sl (specPtr t) = some (.tcb x) ∧ (x = x0 ∨ (x = rootTcbBA ∧ x0 = rootTcbA)) := by
  rcases s_tcb_lt ht with hl | hl
  · exact ⟨x0, by rw [richK_small (by rw [fl4Ptr_specPtr]; omega)]; exact h, Or.inl rfl⟩
  · have e : t = bwv RTb := UScalar.eq_of_val_eq (hl.trans vRT'.symm)
    subst e
    rw [w1KA_rt] at h
    have : x0 = rootTcbA := by cases h; rfl
    subst this
    exact ⟨rootTcbBA, richK_rt, Or.inr ⟨rfl, rfl⟩⟩

/-- A `w1r` TCB at a `w1` TCB's address was a `w1` TCB (the converse of `s_up`). -/
theorem s_tcb_old {t : U64} (ht : t ∈ (w1H KB IB 1).tcbs) {x : Fl4SpecA64.Tcb}
    (hx : richKA KB IB 1 now mt sl (specPtr t) = some (.tcb x)) :
    ∃ x0, w1KA KB IB 1 now mt sl (specPtr t) = some (.tcb x0) ∧ (x = x0 ∨ (x = rootTcbBA ∧ x0 = rootTcbA)) := by
  rcases richK_tcb hx with ⟨e, -⟩ | ⟨e, rfl⟩ | h
  · have h1 := w1H_lt (show w1H KB IB 1 t = some .tcb from ht)
    rw [specPtr_inj e, vTV] at h1
    omega
  · have e' := specPtr_inj e
    subst e'
    exact ⟨rootTcbA, w1KA_rt, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨x, h, Or.inl rfl⟩

/-- A `w1` SC is an SC at `w1r` (its name is `scNameA` of a related SC). -/
theorem s_scUp {σ1 : Fl4SpecA64.State Unit} (hcov : ScCovA (w1ZA KB IB 1).C (w1MA IB 1) σ1)
    (hk : σ1.kheap = w1KA KB IB 1 now mt sl) {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {n : Nat}
    (h : σ1.kheap p = some (.schedContext y n)) :
    richKA KB IB 1 now mt sl p = some (.schedContext y n) := by
  obtain ⟨c, hc, rfl⟩ := hcov p y n h
  rw [richK_scName (show c ∈ (w1H KB IB 1).scs from hc)]
  rw [hk] at h
  exact h

/-- An SC word (offset `< 512`) of a `w1` SC is `w1`'s. -/
theorem s_scW {c K : U64} (hc : c ∈ (w1H KB IB 1).scs) (hK : K.val < 512) :
    bL.mem SR (wa c K) = bL.mem S1 (wa c K) := by
  have hr : c.val + 512 ≤ RRn ∨ c.val = SCb := by
    rcases w1H_scs lay1 hc with ⟨hb, -⟩ | ⟨e, -⟩
    · obtain ⟨j, hj, rfl⟩ := bootC_of layA hb
      left
      rw [idleSA_val' layA hj]
      have := ibv
      omega
    · exact Or.inr e
  have hv : (wa c K).val = c.val + K.val := by
    rw [wa_valP]
    rcases hr with h | h <;> omega
  refine richMem_old (by norm_num) ?_
  rcases hr with h | h
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## Fields -/

theorem rich_ipiZero (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : Sched.SilentScheduleIpiA (st := bst) SR := by
  getJ1
  obtain ⟨a, b⟩ := J1.ipiZero
  exact ⟨by rw [s_nodeA (by simp [layout.node.IPI_PENDING])]; exact a,
    by rw [s_nodeA (by simp [layout.node.IPI_PENDING_HI])]; exact b⟩

theorem rich_idleAll (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    IdleAllA bst (IB : U64).val ((IB : U64).val + 1 * 8192) (richZA KB IB 1).Cs (richMA IB 1) SR := by
  getJ1
  have hc : ∀ c ∈ (richZA KB IB 1).Cs, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  exact ⟨fun c h => by rw [s_node (hc c h) (by simp [layout.node.IDLE_THREAD])]; exact J1.idleAll.tcb c h,
    fun c h => by rw [s_node (hc c h) (by simp [layout.node.IDLE_SC])]; exact J1.idleAll.sc c h, J1.idleAll.spec⟩

theorem rich_domOK (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : Sched.NdOKA (st := bst) SR σR := by
  getJ1
  refine J1.domOK.keep (DomKeepA.ofKey rfl) ⟨rfl, rfl, fun b _ lo hi => ?_⟩ ?_ ?_ ?_
  · have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
    exact s_mem_ks (by omega)
  · show (KB : U64).val + ksSizeA ≤ 2 ^ 64
    rw [kbv]; unfold ksSizeA; norm_num
  · show (KB : U64).val % 8 = 0
    rw [kbv]
  · show (0#u64 : U64).val < 128
    decide

theorem rich_schedValid (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : SchedValidA σR := by
  getJ1
  have hq : ∀ d p, (σR).readyQueues d p = [] := fun _ _ => rfl
  have hrl : (σR).releaseQueue = [] := rfl
  refine ⟨fun d p t h => (by rw [hq] at h; cases h), fun ha => (by cases ha), ?_, fun t h => (by rw [hrl] at h; cases h)⟩
  intro t x sc hk hb hsc
  have hcov := J1.scCov
  rcases richK_tcb hk with ⟨-, rfl⟩ | ⟨e, rfl⟩ | h
  · simp [tcbVmA, BlockedTsA] at hb
  · subst e
    obtain ⟨y, k, hy, ha⟩ := J1.schedValid.blk _ rootTcbA sc w1KA_rt hb hsc
    exact ⟨y, k, s_scUp hcov rfl hy, ha⟩
  · obtain ⟨y, k, hy, ha⟩ := J1.schedValid.blk _ x sc h hb hsc
    exact ⟨y, k, s_scUp hcov rfl hy, ha⟩

theorem rich_mcp (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : McpRelA (richZA KB IB 1).T (richMA IB 1) (bL.mem SR) σR := by
  getJ1
  intro t ht
  rcases rich_T.1 ht with ht | rfl
  · obtain ⟨x0, h0, e1, e2⟩ := J1.mcp t ht
    obtain ⟨x, hx, hxx⟩ := s_up ht h0
    have w1 : bL.mem SR (mcpA t) = bL.mem S1 (mcpA t) := s_tcbW ht (K := 3440#u64) (by decide) (by decide)
    have w2 : bL.mem SR (flagsA t) = bL.mem S1 (flagsA t) := s_tcbW ht (K := 3456#u64) (by decide) (by decide)
    rcases hxx with rfl | ⟨rfl, rfl⟩ <;>
      exact ⟨_, hx, by rw [w1]; exact e1, fun hn => (e2 hn).keep w2 rfl⟩
  · refine ⟨tcbVmA, richK_tv, ?_, fun _ => ?_⟩
    · show (bL.mem SR (wa (bwv TVn) 3440#u64)).val = _
      rw [tvMemW (by decide)]
      rfl
    · show Fl4SpecA64.wordToTcbFlags (bL.mem SR (wa (bwv TVn) 3456#u64)).bv = _
      rw [tv_zero (K := 3456#u64) (by decide) (by decide) (by decide) (by decide) (by decide)]
      first | rfl | decide | simp [Fl4SpecA64.wordToTcbFlags, tcbVmA, Fl4SpecA64.defaultTcb]

theorem rich_yieldRel (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    YieldRelA (richZA KB IB 1).T (richZA KB IB 1).C (richMA IB 1) (bL.mem SR) σR := by
  getJ1
  have hcov := J1.scCov
  have wy : ∀ {t}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (yieldA t) = bL.mem S1 (yieldA t) := fun ht =>
    s_tcbW ht (K := 3472#u64) (by decide) (by decide)
  refine ⟨fun t ht => ?_, fun t ht h0 => ?_, fun c hc y n hk p hp => ?_⟩
  · rcases rich_T.1 ht with ht | rfl
    · obtain ⟨x0, h0, e⟩ := J1.yieldRel.tcb t ht
      obtain ⟨x, hx, hxx⟩ := s_up ht h0
      rcases hxx with rfl | ⟨rfl, rfl⟩ <;> exact ⟨_, hx, by rw [wy ht]; exact e⟩
    · refine ⟨tcbVmA, richK_tv, ?_⟩
      show _ = optScA _ (bL.mem SR (wa (bwv TVn) 3472#u64))
      rw [tv_zero (K := 3472#u64) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [optScA, tcbVmA, Fl4SpecA64.defaultTcb]
  · rcases rich_T.1 ht with ht | rfl
    · rw [wy ht] at h0 ⊢
      obtain ⟨hC, y, n, hy, e⟩ := J1.yieldRel.toSc t ht h0
      exact ⟨rich_C.2 hC, y, n, s_scUp hcov rfl hy, e⟩
    · exfalso
      apply h0
      rw [show yieldA (bwv TVn) = wa (bwv TVn) 3472#u64 from rfl]
      exact tv_zero (K := 3472#u64) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hc' : c ∈ (w1H KB IB 1).scs := rich_C.1 hc
    have hk' : (w1SUA KB IB 1 now mt sl uw).kheap (scNameA (w1MA IB 1) c) = some (.schedContext y n) := by
      have h2 : richKA KB IB 1 now mt sl (scNameA (w1MA IB 1) c) = some (.schedContext y n) := hk
      rw [richK_scName hc'] at h2
      exact h2
    obtain ⟨t, ht, e1, e2⟩ := J1.yieldRel.frm c hc' y n hk' p hp
    exact ⟨t, rich_T.2 (Or.inl ht), e1, by rw [wy ht]; exact e2⟩

theorem rich_blkQ (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : BlkQueuedA (richZA KB IB 1).T ∅ ∅ (bL.mem SR) σR := by
  getJ1
  refine ⟨fun t ht x hx e hb => ?_, fun t ht x hx p hb => ?_⟩
  · rcases rich_T.1 ht with ht | rfl
    · obtain ⟨x0, h0, hxx⟩ := s_tcb_old ht hx
      rcases hxx with rfl | ⟨rfl, rfl⟩ <;> exact absurd (J1.blkQ.ep t ht _ h0 e hb).1 (Set.notMem_empty _)
    · have h2 : richKA KB IB 1 now mt sl (specPtr (bwv TVn)) = some (.tcb x) := hx
      rw [richK_tv] at h2
      cases h2
      simp [tcbVmA, Fl4SpecA64.epBlocked] at hb
  · rcases rich_T.1 ht with ht | rfl
    · obtain ⟨x0, h0, hxx⟩ := s_tcb_old ht hx
      rcases hxx with rfl | ⟨rfl, rfl⟩ <;> exact absurd (J1.blkQ.ntfn t ht _ h0 p hb).1 (Set.notMem_empty _)
    · have h2 : richKA KB IB 1 now mt sl (specPtr (bwv TVn)) = some (.tcb x) := hx
      rw [richK_tv] at h2
      cases h2
      simp [tcbVmA] at hb

theorem rich_symL (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : SymL bst (richH KB IB 1) (richZA KB IB 1).Cs SR := by
  getJ1
  have hX := J1.sys.ent.bxi.2.2.1
  have hz : DbgTz bst (w1H KB IB 1).tcbs (w1ZA KB IB 1).Cs S1 := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hy := hX.2.2.yt
  obtain ⟨D, Yd⟩ := J1.symL
  have hc : ∀ c ∈ (richZA KB IB 1).Cs, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  have wdn : ∀ {t}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (dnA t) = bL.mem S1 (dnA t) := fun ht =>
    s_tcbW ht (K := 3576#u64) (by decide) (by decide)
  have wdp : ∀ {t}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (dpA t) = bL.mem S1 (dpA t) := fun ht =>
    s_tcbW ht (K := 3584#u64) (by decide) (by decide)
  have wy : ∀ {t}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (yieldA t) = bL.mem S1 (yieldA t) := fun ht =>
    s_tcbW ht (K := 3472#u64) (by decide) (by decide)
  have wa' : ∀ {t}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (affA t) = bL.mem S1 (affA t) := fun ht =>
    s_tcbW ht (K := 3520#u64) (by decide) (by decide)
  have tz : ∀ {K : U64}, K.val < 4096 → K.val ≠ 3328 → K.val ≠ 3672 → K.val ≠ 3440 → K.val ≠ 3448 →
      bL.mem SR (wa (bwv TVn) K) = 0#u64 := fun hK a b c d => tv_zero hK a b c d
  refine ⟨⟨fun y hy' h0 => ?_, fun y hy' h0 => ?_, fun c hc' h0 => ?_, fun y hy' h0 => ?_⟩, ⟨fun c hc' h0 => ?_, fun t ht h0 => ?_⟩⟩
  · rcases rich_T.1 hy' with ht | rfl
    · rw [wdn ht] at h0 ⊢
      have hm : _ ∈ (w1H KB IB 1).tcbs := (hz.dn y ht).ne0 h0
      rw [wdp hm]; exact D.dn y ht h0
    · exact absurd (tz (K := 3576#u64) (by decide) (by decide) (by decide) (by decide) (by decide)) h0
  · rcases rich_T.1 hy' with ht | rfl
    · rw [wdp ht] at h0 ⊢
      have hm : _ ∈ (w1H KB IB 1).tcbs := (hz.dp y ht).ne0 h0
      rw [wdn hm]; exact D.dp y ht h0
    · exact absurd (tz (K := 3584#u64) (by decide) (by decide) (by decide) (by decide) (by decide)) h0
  · have hh := hc c hc'
    rw [s_node hh (by simp [layout.node.DEBUG_TCBS])] at h0 ⊢
    have hm : _ ∈ (w1H KB IB 1).tcbs := (hz.dh c hc').ne0 h0
    rw [wdp hm, wa' hm]; exact D.hd c hc' h0
  · rcases rich_T.1 hy' with ht | rfl
    · rw [wdn ht] at h0 ⊢
      have hm : _ ∈ (w1H KB IB 1).tcbs := (hz.dn y ht).ne0 h0
      rw [wa' hm, wa' ht]; exact D.aff y ht h0
    · exact absurd (tz (K := 3576#u64) (by decide) (by decide) (by decide) (by decide) (by decide)) h0
  · have hc1 : c ∈ (w1H KB IB 1).scs := rich_C.1 hc'
    have e1 : bL.mem SR (scYieldFromA c) = bL.mem S1 (scYieldFromA c) :=
      s_scW hc1 (K := layout.sc.YIELD_FROM) (by simp [layout.sc.YIELD_FROM])
    rw [e1] at h0 ⊢
    have hm : _ ∈ (w1H KB IB 1).tcbs := hy.2.2 c hc1 h0
    rw [wy hm]; exact Yd.fy c hc1 h0
  · rcases rich_T.1 ht with ht | rfl
    · rw [wy ht] at h0 ⊢
      have hm : _ ∈ (w1H KB IB 1).scs := hy.2.1 t ht h0
      have e2 : bL.mem SR (scYieldFromA (bL.mem S1 (yieldA t))) = bL.mem S1 (scYieldFromA (bL.mem S1 (yieldA t))) :=
        s_scW hm (K := layout.sc.YIELD_FROM) (by simp [layout.sc.YIELD_FROM])
      rw [e2]; exact Yd.yf t ht h0
    · exact absurd (tz (K := 3472#u64) (by decide) (by decide) (by decide) (by decide) (by decide)) h0

end g4s

end

end Fl4ProofsA64.P3.Wit
