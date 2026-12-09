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

/-! ## Spec-side helpers: heap lookups and caps -/

theorem s_ka_other {p : Fl4SpecA64.ObjRef} (hT : p ≠ specPtr (bwv TVn)) (hR : p ≠ specPtr (bwv RTb))
    (hRR : p ≠ specPtr (bwv RRb)) :
    richKA KB IB 1 now mt sl p = w1KA KB IB 1 now mt sl p ∨
      ((∀ z cn, richKA KB IB 1 now mt sl p ≠ some (.cnode z cn)) ∧
        (∀ t, richKA KB IB 1 now mt sl p ≠ some (.tcb t))) := by
  have R : ∀ q : Fl4SpecA64.ObjRef, ∀ o : Fl4SpecA64.KernelObject, (∀ z cn, o ≠ .cnode z cn) → (∀ t, o ≠ .tcb t) →
      p = q → False ∨ True := fun _ _ _ _ _ => Or.inr trivial
  have RR : ∀ o : Fl4SpecA64.KernelObject, (∀ z cn, o ≠ .cnode z cn) → (∀ t, o ≠ .tcb t) →
      ((∀ z cn, some o ≠ some (.cnode z cn)) ∧ (∀ t, some o ≠ some (.tcb t))) :=
    fun o h1 h2 => ⟨fun z cn e => h1 z cn (Option.some.inj e), fun t e => h2 t (Option.some.inj e)⟩
  unfold richKA
  rw [if_neg hT]
  by_cases a2 : p = specPtr (bwv VRn)
  · right; rw [if_pos a2]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg a2]
  by_cases a3 : p = specPtr (bwv VBn)
  · right; rw [if_pos a3]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg a3, if_neg hR, if_neg hRR]
  by_cases a4 : p = specPtr (bwv FRn)
  · right; rw [if_pos a4]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg a4]
  unfold w1vKA
  by_cases bS2n : (fl4Ptr p).val = S2n
  · right; rw [if_pos bS2n]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg bS2n]
  by_cases bHWn : (fl4Ptr p).val = HWn
  · right; rw [if_pos bHWn]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg bHWn]
  by_cases bT2n : (fl4Ptr p).val = T2n
  · right; rw [if_pos bT2n]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg bT2n]
  by_cases bUPn : (fl4Ptr p).val = UPn
  · right; rw [if_pos bUPn]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg bUPn]
  by_cases bPLn : (fl4Ptr p).val = PLn
  · right; rw [if_pos bPLn]; exact RR _ (fun z cn e => by cases e) (fun t e => by cases e)
  rw [if_neg bPLn]
  exact Or.inl rfl

theorem specCapAt_tcb {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap p = some (.tcb x)) (idx : Fl4SpecA64.CnodeIndex) :
    specCapAtA σ (p, idx) = Fl4SpecA64.tcbCnodeMap x idx := by
  simp only [specCapAtA, h]

theorem specCapAt_cnode {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {z : Nat}
    {cn : Fl4SpecA64.CnodeContents} (h : σ.kheap p = some (.cnode z cn)) (w : Fl4SpecA64.wellFormedCnodeN z cn)
    (idx : Fl4SpecA64.CnodeIndex) : specCapAtA σ (p, idx) = cn idx := by
  simp only [specCapAtA, h, if_pos w]

theorem specCapAt_none {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    (a1 : ∀ z cn, σ.kheap p ≠ some (.cnode z cn)) (a2 : ∀ t, σ.kheap p ≠ some (.tcb t))
    (idx : Fl4SpecA64.CnodeIndex) : specCapAtA σ (p, idx) = none := by
  unfold specCapAtA
  cases hk : σ.kheap p with
  | none => rfl
  | some o =>
    cases o <;> first | rfl | exact absurd hk (a1 _ _) | exact absurd hk (a2 _)

theorem specCapAt_eq {σ σ' : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} (h : σ'.kheap p = σ.kheap p)
    (idx : Fl4SpecA64.CnodeIndex) : specCapAtA σ' (p, idx) = specCapAtA σ (p, idx) := by
  simp only [specCapAtA, h]

theorem tcbVm_caps {idx : Fl4SpecA64.CnodeIndex} {a : Fl4SpecA64.Cap}
    (h : Fl4SpecA64.tcbCnodeMap tcbVmA idx = some a) : a = .nullCap := by
  unfold Fl4SpecA64.tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> first | (cases h; rfl) | cases h

theorem richCsA_wf (nc : Nat) : Fl4SpecA64.wellFormedCnodeN 13 (richCsA nc) := by
  unfold Fl4SpecA64.wellFormedCnodeN Fl4SpecA64.dom richCsA
  ext x; by_cases h : x.length = 13 <;> simp [h]

theorem rcap_casesS (nc i : Nat) : rcapOf nc i = capOf nc i ∨ (∃ k, rcapOf nc i = newC k) ∨
    (∃ k, rcapOf nc i = vcC k) ∨ rcapOf nc i = devC ∨ rcapOf nc i = tvC := by
  unfold rcapOf
  split_ifs
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl rfl

theorem nullV : NoIdleCapV (richMA IB 1) 1 .nullCap :=
  ⟨fun c _ => by simp, fun b => by simp, fun p a v h => by simp at h⟩

theorem newV (k : Nat) : NoIdleCapV (richMA IB 1) 1 (absCapA (newC k)) := by
  unfold newC
  split_ifs <;> refine ⟨fun c _ => ?_, fun b => ?_, ?_⟩ <;> first
    | (intro p asid' va' h; simp [absCapA, mapDataA, absFrameE] at h; (try (obtain ⟨-, -, rfl⟩ := h; simp)); (try subst_vars); (try simp); (try omega))
    | simp [absCapA, absFrameE]

theorem vcV (k : Nat) : NoIdleCapV (richMA IB 1) 1 (absCapA (vcC k)) := by
  refine ⟨fun c _ => ?_, fun b => ?_, ?_⟩ <;> first
    | (intro p asid' va' h; simp [vcC, absCapA] at h)
    | simp [vcC, absCapA]

theorem devV : NoIdleCapV (richMA IB 1) 1 (absCapA devC) := by
  refine ⟨fun c _ => ?_, fun b => ?_, ?_⟩ <;> first
    | (intro p asid' va' h; simp [devC, absCapA] at h)
    | simp [devC, absCapA]

theorem tvV : NoIdleCapV (richMA IB 1) 1 (absCapA tvC) := by
  refine ⟨fun c hc h => ?_, fun b => ?_, ?_⟩
  · have h2 : specPtr (bwv TVn) = specPtr (idleTA IB c) := by
      have := h; simp [tvC, absCapA] at this; exact this
    have h3 := congrArg UScalar.val (specPtr_inj h2)
    rw [vTV, idleTA_val' layA hc] at h3
    have := ibv
    omega
  · simp [tvC, absCapA]
  · intro p asid' va' h; simp [tvC, absCapA] at h

theorem s_f6 {now mt sl : U64} {uw : U64 → U64}
    (J : NoIdleCapA (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1) 1) :
    NoIdleCapA (richSUA KB IB 1 now mt sl uw) (richMA IB 1) 1 := by
  refine NoIdleCapA.of_new (σ := w1SUA KB IB 1 now mt sl uw) (m := richMA IB 1) J ?_
  rintro ⟨p, idx⟩ a e
  by_cases hT : p = specPtr (bwv TVn)
  · subst hT
    right
    have k : (richSUA KB IB 1 now mt sl uw).kheap (specPtr (bwv TVn)) = some (.tcb tcbVmA) := richK_tv
    rw [specCapAt_tcb k] at e
    rw [tcbVm_caps e]
    exact nullV
  by_cases hR : p = specPtr (bwv RTb)
  · subst hR
    left
    have kR : (richSUA KB IB 1 now mt sl uw).kheap (specPtr (bwv RTb)) = some (.tcb rootTcbBA) := richK_rt
    have k1 : (w1SUA KB IB 1 now mt sl uw).kheap (specPtr (bwv RTb)) = some (.tcb rootTcbA) := w1KA_rt
    rw [specCapAt_tcb kR] at e
    rw [specCapAt_tcb k1]
    exact e
  by_cases hRR : p = specPtr (bwv RRb)
  · subst hRR
    have kR : (richSUA KB IB 1 now mt sl uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA 1)) := richK_rr
    have k1 : (w1SUA KB IB 1 now mt sl uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) := w1KA_rr
    rw [specCapAt_cnode kR (richCsA_wf 1)] at e
    have hl : idx.length = 13 := by
      unfold richCsA at e
      by_contra hh
      rw [if_neg hh] at e
      cases e
    unfold richCsA at e
    rw [if_pos hl] at e
    have ea : a = absCapA (rcapOf 1 (blvA idx)) := (Option.some.inj e).symm
    rcases rcap_casesS 1 (blvA idx) with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h
    · left
      rw [specCapAt_cnode k1 (rootCsA_wf 1)]
      unfold rootCsA
      rw [if_pos hl, ea, h]
    · right; rw [ea, h]; exact newV k
    · right; rw [ea, h]; exact vcV k
    · right; rw [ea, h]; exact devV
    · right; rw [ea, h]; exact tvV
  · rcases s_ka_other hT hR hRR with h | ⟨a1, a2⟩
    · left
      have h2 := specCapAt_eq (σ := w1SUA KB IB 1 now mt sl uw) (σ' := richSUA KB IB 1 now mt sl uw) h idx
      rw [h2] at e
      exact e
    · exfalso
      rw [specCapAt_none (σ := richSUA KB IB 1 now mt sl uw) a1 a2] at e
      cases e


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

theorem rich_sidle (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : SIdleA σR (richMA IB 1) 1 := by
  getJ1
  have J := J1.sidle
  have e0 : ∀ c, c < 1 → (σR).kheap ((richMA IB 1).idleThreadOf c) =
      (w1SUA KB IB 1 now mt sl uw).kheap ((w1MA IB 1).idleThreadOf c) := fun c hc => richK_idleT hc
  refine ⟨fun c hc => ?_, fun y k h => J.f4 y k (richK_sc h), fun p y k h e => J.f5 p y k (richK_sc h) e,
    s_f6 J.f6, fun y k h => J.f7 y k (richK_sc h),
    fun c hc => (idleVtSameA (σ := w1SUA KB IB 1 now mt sl uw) (σ' := σR) (e0 c hc) (J.idleSlot c hc) (J.idleBound c hc)).1,
    fun c hc => (idleVtSameA (σ := w1SUA KB IB 1 now mt sl uw) (σ' := σR) (e0 c hc) (J.idleSlot c hc) (J.idleBound c hc)).2⟩
  obtain ⟨x, hx, hs⟩ := J.f3 c hc
  exact ⟨x, by rw [e0 c hc]; exact hx, hs⟩

theorem rich_sinv (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : SInvXA σR (richMA IB 1) 1 := by
  getJ1
  have I := J1.sinv
  have hcov := J1.scCov
  have e0 : (σR).kheap (σR).idleThread =
      (w1SUA KB IB 1 now mt sl uw).kheap (w1SUA KB IB 1 now mt sl uw).idleThread := richK_idleT (c := 0) (by decide)
  have hq : ∀ d p, (σR).readyQueues d p = [] := fun _ _ => rfl
  have hrl : (σR).releaseQueue = [] := rfl
  have mc : (richMA IB 1).WF 1 := by
    refine ⟨I.mc.curCore_lt, I.mc.idleThread_inj, I.mc.idleSc_inj, fun t c h => ?_⟩
    by_cases ht : t = specPtr (bwv TVn)
    · rw [show (richMA IB 1).tcbAffinity t = if t = specPtr (bwv TVn) then some 0 else (w1MA IB 1).tcbAffinity t from rfl,
        if_pos ht] at h
      cases h
      decide
    · rw [show (richMA IB 1).tcbAffinity t = if t = specPtr (bwv TVn) then some 0 else (w1MA IB 1).tcbAffinity t from rfl,
        if_neg ht] at h
      exact I.mc.affinity_lt t c h
  have kirq : ∀ irq : Fl4SpecA64.Irq, (σR).kheap ((σR).interruptIrqNode irq) =
      (w1SUA KB IB 1 now mt sl uw).kheap ((w1SUA KB IB 1 now mt sl uw).interruptIrqNode irq) := fun irq => by
    apply richK_small
    show (fl4Ptr (irqNodeOfA KB irq)).val < RRn
    rw [irqNodeOfA_val layA layK, kbv]
    have := irq.isLt
    have h8 : irq.toNat < 8192 := by
      exact this
    omega
  have hI : SpecIrqA σR := by
    refine ⟨?_, fun irq hi o b a e => I.irqN.slot irq hi o b a (by rw [← kirq irq]; exact e), ?_⟩
    · have := I.irqN.node
      unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 Fl4SpecA64.capTableAt at this ⊢
      simp only [kirq]
      exact this
    · intro p o b a e ec
      by_cases hT : p = specPtr (bwv TVn)
      · subst hT
        have k : (σR).kheap (specPtr (bwv TVn)) = some (.tcb tcbVmA) := richK_tv
        rw [k] at e
        cases e
        have := tcbVm_caps (a := a) ec
        subst this
        rintro ⟨irq, -, n, g, hh⟩
        cases hh
      by_cases hR : p = specPtr (bwv RTb)
      · subst hR
        have k : (σR).kheap (specPtr (bwv RTb)) = some (.tcb rootTcbBA) := richK_rt
        rw [k] at e
        cases e
        exact I.irqN.ref (specPtr (bwv RTb)) (.tcb rootTcbA) b a w1KA_rt ec
      by_cases hRR : p = specPtr (bwv RRb)
      · subst hRR
        have k : (σR).kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA 1)) := richK_rr
        rw [k] at e
        cases e
        have ec' : richCsA 1 b = some a := ec
        have hl : b.length = 13 := by
          unfold richCsA at ec'
          by_contra hh
          rw [if_neg hh] at ec'
          cases ec'
        unfold richCsA at ec'
        rw [if_pos hl] at ec'
        have ea : a = absCapA (rcapOf 1 (blvA b)) := (Option.some.inj ec').symm
        rcases rcap_casesS 1 (blvA b) with h | ⟨k', h⟩ | ⟨k', h⟩ | h | h
        · refine I.irqN.ref (specPtr (bwv RRb)) (.cnode 13 (rootCsA 1)) b a w1KA_rr ?_
          show rootCsA 1 b = some a
          unfold rootCsA
          rw [if_pos hl, ea, h]
        · rw [ea, h]
          rintro ⟨irq, -, n, g, hh⟩
          unfold newC at hh
          split_ifs at hh <;> simp [absCapA] at hh
        · rw [ea, h]
          rintro ⟨irq, -, n, g, hh⟩
          simp [vcC, absCapA] at hh
        · rw [ea, h]
          rintro ⟨irq, -, n, g, hh⟩
          simp [devC, absCapA] at hh
        · rw [ea, h]
          rintro ⟨irq, -, n, g, hh⟩
          simp [tvC, absCapA] at hh
      · rcases s_ka_other hT hR hRR with h | ⟨a1, a2⟩
        · exact I.irqN.ref p o b a (show (w1SUA KB IB 1 now mt sl uw).kheap p = some o by
            have : richKA KB IB 1 now mt sl p = some o := e
            rw [h] at this; exact this) ec
        · exfalso
          cases o <;> first | exact absurd e (a1 _ _) | exact absurd e (a2 _) | (simp [Fl4SpecA64.capOf] at ec)
  refine ⟨mc, I.view, ?_, ?_, fun t x h hs => ?_, ?_, ?_, fun _ d p => ?_, fun d p c _ => ?_,
    fun d p t h => ?_, fun t h => ?_, fun p y k h a => I.rpos p y k (richK_sc h) a, hI,
    fun t x _ _ h => ?_, fun t h => ?_, fun hne y k hy a => I.curScReady hne y k (richK_sc hy) a,
    fun t x h hf => ?_⟩
  · obtain ⟨x, hx, -⟩ := I.idleTcb
    exact ⟨x, by rw [show (σR).curThread = (σR).idleThread from rfl, e0]; exact hx⟩
  · obtain ⟨x, hx, hs⟩ := I.idleTcb
    exact ⟨x, by rw [e0]; exact hx, hs⟩
  · rcases richK_tcb h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h
    · simp [tcbVmA] at hs
    · simp [rootTcbBA, rootTcbA] at hs
    · exact I.onlyIdle t x h hs
  · obtain ⟨x, y, k, e1, e2, e3, e4⟩ := I.idleSc
    exact ⟨x, y, k, by rw [e0]; exact e1, e2, s_scUp hcov rfl e3, e4⟩
  · obtain ⟨y, k, e⟩ := I.curSc
    exact ⟨y, k, s_scUp hcov rfl e⟩
  · rw [hq]; simp
  · rw [hq]; simp
  · rw [hq] at h; cases h
  · rw [hrl] at h; cases h
  · rw [hrl] at h; cases h
  · rw [hrl] at h; cases h
  · rcases richK_tcb h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h
    · exact (hf rfl).elim
    · exact I.faultSt (specPtr (bwv RTb)) rootTcbA w1KA_rt hf
    · exact I.faultSt t x h hf

/-! ## `sq`: the scheduler queues invariant -/

theorem w1H_endS {q : U64} {k : HKind} (h : w1H KB IB 1 q = some k) : q.val + 2 ^ k.bits ≤ S2n := by
  rcases w1H_pos lay1 h with ⟨-, hb⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    simp only [HKind.bits] at * <;> omega

theorem w1_tcb_end {t : U64} (ht : t ∈ (w1H KB IB 1).tcbs) : t.val + 4096 ≤ S2n := by
  have := w1H_endS (show w1H KB IB 1 t = some .tcb from ht)
  simp only [HKind.bits] at this
  omega

theorem w1H_epnt {q : U64} {k : HKind} (h : w1H KB IB 1 q = some k) (hk : k = .ep ∨ k = .ntfn) :
    q.val + 16 ≤ RRb := by
  rcases w1H_pos lay1 h with ⟨-, hb⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases hk with hk | hk <;> cases hk <;> first | (simp only [HKind.bits] at hb; omega) | skip

theorem richH_pos {q : U64} {k : HKind} (h : richH KB IB 1 q = some k) :
    (q.val < S2n ∧ w1H KB IB 1 q = some k) ∨
      (S2n ≤ q.val ∧ ((q.val = TVn ∧ k = .tcb) ∨ q.val + 2 ^ k.bits ≤ TVn ∨ TVn + 4096 ≤ q.val)) := by
  by_cases hq : q.val < S2n
  · exact Or.inl ⟨hq, by rwa [← rich_H_old hq]⟩
  · right
    refine ⟨by omega, ?_⟩
    unfold richH at h
    split_ifs at h with e1 e2 e3 e4 e5
    · cases h; exact Or.inl ⟨e1, rfl⟩
    · cases h; exact Or.inr (by simp only [HKind.bits]; omega)
    · cases h; exact Or.inr (by simp only [HKind.bits]; omega)
    · cases h; exact Or.inr (by simp only [HKind.bits]; omega)
    · cases h; exact Or.inr (by simp only [HKind.bits]; omega)
    · exact absurd (w1H_lt h) hq

theorem rich_omega_cases {a : U64} (h : a ∈ (richH KB IB 1).omega) :
    a ∈ (w1H KB IB 1).omega ∨ (S2n ≤ a.val ∧ (a.val < TVn ∨ TVn + 4096 ≤ a.val)) := by
  obtain ⟨hal, p, k, hp, hk, hin⟩ := h
  rcases richH_pos hp with ⟨-, hw⟩ | ⟨hs, e | e | e⟩
  · exact Or.inl ⟨hal, p, k, hw, hk, hin⟩
  · obtain ⟨-, rfl⟩ := e
    rcases hk with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · obtain ⟨h1, h2⟩ := hin
    exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := hin
    exact Or.inr ⟨by omega, by omega⟩

theorem w1_omega_lt {a : U64} (h : a ∈ (w1H KB IB 1).omega) : a.val < S2n := by
  obtain ⟨-, p, k, hp, -, hin⟩ := h
  have := w1H_endS hp
  obtain ⟨h1, h2⟩ := hin
  omega

theorem richH_epnt {q : U64} :
    (richH KB IB 1 q = some .ep ∨ richH KB IB 1 q = some .ntfn) ↔
      (w1H KB IB 1 q = some .ep ∨ w1H KB IB 1 q = some .ntfn) := by
  constructor
  · rintro (h | h) <;> rcases rich_H_cases h with ⟨hq, hw⟩ | hk | hk | hk | hk <;>
      first | (cases hk; done) | (first | exact Or.inl hw | exact Or.inr hw)
  · rintro (h | h)
    · exact Or.inl (by rw [rich_H_old (w1H_lt h)]; exact h)
    · exact Or.inr (by rw [rich_H_old (w1H_lt h)]; exact h)

theorem qrel_nil {m m' : U64 → U64} {T T' : Set U64} {l : tcbqueue.Link} {q q' : tcbqueue.Queue} {xs : List U64}
    (hxs : xs = []) (h : QueueRel m T l q xs) (hq : q' = q) : QueueRel m' T' l q' xs := by
  subst hxs
  refine ⟨h.nodup, fun y hy => ?_, ?_, ?_, ?_⟩
  · cases hy
  · rw [hq]; exact h.head
  · rw [hq]; exact h.last
  · exact h.seg.congr (fun x hx => by cases hx)

theorem and0 (x : U64) : (0#u64 &&& x) = 0#u64 := by
  apply eq_of_bv
  have h0 : (0#u64 : U64).bv = 0#64 := rfl
  simp only [UScalar.bv_and, h0]
  simp

theorem rich_sq (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    SchedQueuesInv bst (richH KB IB 1).tcbs (richZA KB IB 1).Cs (richH KB IB 1).omega (richH KB IB 1) SR
      (richZA KB IB 1).Q (richZA KB IB 1).R := by
  getJ1
  show SchedQueuesInv bst (richH KB IB 1).tcbs (w1ZA KB IB 1).Cs (richH KB IB 1).omega (richH KB IB 1) SR
      (w1ZA KB IB 1).Q (w1ZA KB IB 1).R
  have q := J1.sq
  have hQ : ∀ c p, (w1ZA KB IB 1).Q c p = [] := fun _ _ => rfl
  have hR : ∀ c, (w1ZA KB IB 1).R c = [] := fun _ => rfl
  have hnil : ∀ c p (t : U64), t ∉ (w1ZA KB IB 1).Q c p := fun c p t h => by
    have h' : t ∈ ([] : List U64) := h
    cases h'
  have hnilR : ∀ c (t : U64), t ∉ (w1ZA KB IB 1).R c := fun c t h => by
    have h' : t ∈ ([] : List U64) := h
    cases h'
  have hksb : LawfulStore.ksb (st := bst) SR = LawfulStore.ksb (st := bst) S1 := rfl
  have hcpu : LawfulStore.cpu (st := bst) SR = LawfulStore.cpu (st := bst) S1 := rfl
  have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
  have hc0 : ∀ c ∈ (w1ZA KB IB 1).Cs, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  have hcz : ∀ c ∈ (w1ZA KB IB 1).Cs, c.val = 0 := fun c hc => by
    have : c.val < 1 := hc
    omega
  have hnb : ∀ c ∈ (w1ZA KB IB 1).Cs, LawfulStore.nodeBase (st := bst) SR c + 4288 ≤ S2n := fun c hc => by
    have := hcz c hc
    simp only [LawfulStore.nodeBase]
    rw [hksb, hk, this]
    omega
  have hn : ∀ c ∈ (w1ZA KB IB 1).Cs, ∀ o : U64, o.val < 4288 →
      bL.mem SR (LawfulStore.nodeAt (st := bst) SR c o) = bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 c o) :=
    fun c hc o ho => s_node (hc0 c hc) ho
  have hold : ∀ {t : U64}, t ∈ (w1H KB IB 1).tcbs → t ∈ (richH KB IB 1).tcbs := fun {t} ht =>
    (rich_T (t := t)).2 (Or.inl ht)
  have hw : ∀ {t : U64}, t ∈ (w1H KB IB 1).tcbs → ∀ K : U64, K.val < 4096 → K.val ≠ 3664 →
      bL.mem SR (wa t K) = bL.mem S1 (wa t K) := fun {t} ht K h1 h2 => s_tcbW ht h1 h2
  have tvz : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → K.val ≠ 3672 → K.val ≠ 3440 → K.val ≠ 3448 →
      bL.mem SR (wa (bwv TVn) K) = 0#u64 := fun K a b c d e => tv_zero a b c d e
  have hm : ∀ {t : U64}, t ∈ (richH KB IB 1).tcbs → t ∈ (w1H KB IB 1).tcbs ∨ t = bwv TVn := fun {t} ht =>
    (rich_T (t := t)).1 ht
  have hstTv : bL.mem SR (stA (bwv TVn)) = 8#u64 := by rw [stA_eq, tvMemW (by decide)]; rfl
  have hprTv : bL.mem SR (prioA (bwv TVn)) = 255#u64 := by rw [prioA_eq', tvMemW (by decide)]; rfl
  have hafTv : bL.mem SR (affA (bwv TVn)) = 0#u64 :=
    tvz 3520#u64 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinTv : bL.mem SR (inqA (bwv TVn)) = 0#u64 :=
    tvz 3592#u64 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ∀ c ∈ (w1ZA KB IB 1).Cs, ViewsEq bst S1 SR c := fun c hc => by
    refine ⟨fun p hp => ?_, ?_, fun g hg => ?_⟩
    · simp only [LawfulStore.rqQ]
      rw [hn c hc _ (by rw [rqOff_val hp]; omega), hn c hc _ (by rw [rqTailOff_val hp]; omega)]
    · exact hn c hc _ (by rw [l1Off_val]; omega)
    · exact hn c hc _ (by rw [l2Off_val hg]; omega)
  have hRel : ∀ c ∈ (w1ZA KB IB 1).Cs, LawfulStore.relQ (st := bst) SR c = LawfulStore.relQ (st := bst) S1 c :=
    fun c hc => by
      simp only [LawfulStore.relQ]
      rw [hn c hc _ (by rw [relh_val]; omega), hn c hc _ (by rw [relt_val]; omega)]
  have hact : LawfulStore.actionW (st := bst) SR = LawfulStore.actionW (st := bst) S1 := by
    unfold LawfulStore.actionW
    exact s_nodeA (by simp [layout.node.SCHED_ACTION])
  refine
    { tcbs := rich_tcbPlaced q.tcbs
      nodes := fun c hc => ?_
      cur := ?_
      aff := fun t ht => ?_
      prio := fun t ht => ?_
      ready := fun c hc => ?_
      release := fun c hc => ?_
      inQ := fun c hc p hp t ht => absurd ht (hnil c p t)
      inR := fun c hc t ht => absurd ht (hnilR c t)
      queued := fun t ht => ?_
      released := fun t ht => ?_
      inqLt := fun t ht => ?_
      excl := fun t ht hm' => absurd hm' (hnil _ _ _)
      action := ?_
      runQ := fun c hc p hp t ht => absurd ht (hnil c p t)
      runR := fun c hc t ht => absurd ht (hnilR c t)
      actOK := fun ha => ?_
      eps := ?_
      curT := ?_
      idleT := ?_
      ksOut := fun t ht => ?_
      omega := fun a ha => ?_ }
  · have N := (q.nodes c hc).ksb hksb
    refine ⟨N.align, N.fits, fun t ht => ?_⟩
    rcases hm ht with ht | rfl
    · exact N.disj t ht
    · right
      have := hnb c hc
      rw [vTV]
      omega
  · rw [hcpu]; exact q.cur
  · rcases hm ht with ht | rfl
    · have e : bL.mem SR (affA t) = bL.mem S1 (affA t) := hw ht 3520#u64 (by decide) (by decide)
      rw [e]; exact q.aff t ht
    · rw [hafTv]
      show (0#u64 : U64).val < 1
      decide
  · rcases hm ht with ht | rfl
    · have e : bL.mem SR (prioA t) = bL.mem S1 (prioA t) := hw ht 3448#u64 (by decide) (by decide)
      rw [e]; exact q.prio t ht
    · rw [hprTv]; decide
  · exact ⟨⟨fun p hp => qrel_nil (hQ c p) ((q.ready c hc).1.rel p hp) ((hv c hc).1 p hp),
      (q.ready c hc).1.disj⟩, (q.ready c hc).2.views (hv c hc)⟩
  · exact qrel_nil (hR c) (q.release c hc) (hRel c hc)
  · refine ⟨fun hne => ?_, fun hm' => absurd hm' (hnil _ _ _)⟩
    exfalso
    rcases hm ht with ht | rfl
    · have e : bL.mem SR (inqA t) = bL.mem S1 (inqA t) := hw ht 3592#u64 (by decide) (by decide)
      rw [e] at hne
      exact hnil _ _ _ ((q.queued t ht).1 hne)
    · apply hne; rw [hinTv]; exact and0 _
  · refine ⟨fun hne => ?_, fun hm' => absurd hm' (hnilR _ _)⟩
    exfalso
    rcases hm ht with ht | rfl
    · have e : bL.mem SR (inqA t) = bL.mem S1 (inqA t) := hw ht 3592#u64 (by decide) (by decide)
      rw [e] at hne
      exact hnilR _ _ ((q.released t ht).1 hne)
    · apply hne; rw [hinTv]; exact and0 _
  · rw [hact]
    rcases q.action with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hold h))
  · rw [hact] at ha ⊢
    refine ⟨?_, fun c hc hm' => hnilR c _ hm'⟩
    rcases hm ha with ha' | e
    · have h0 := (q.actOK ha').1
      have e : bL.mem SR (stA (LawfulStore.actionW (st := bst) S1)) =
          bL.mem S1 (stA (LawfulStore.actionW (st := bst) S1)) := by
        rw [stA_eq]
        exact hw ha' 3328#u64 (by decide) (by decide)
      rw [e]; exact h0
    · rw [e, hstTv]
      exact Or.inr (Or.inr (by unfold sched.TS_RUNNING_VM; rfl))
  · obtain ⟨E, EQ, e1, e2, e3, e4, e5, t1, t2, t3, t4, t5, t6⟩ := q.eps
    have hE : ∀ e ∈ E, False := fun e he => by
      rcases (t3 e).1 he with h | h
      · exact noK1 lay1 h (Or.inl rfl)
      · exact noK1 lay1 h (Or.inr rfl)
    have hnb8 : ¬ Blocked (8#u64) := by
      unfold Blocked sched.TS_BLOCKED_ON_SEND sched.TS_BLOCKED_ON_RECV sched.TS_BLOCKED_ON_NTFN
      decide
    have hbl : ∀ t ∈ (richH KB IB 1).tcbs, Blocked (bL.mem SR (stA t)) →
        t ∈ (w1H KB IB 1).tcbs ∧ Blocked (bL.mem S1 (stA t)) := by
      intro t ht hb
      rcases hm ht with ht | rfl
      · refine ⟨ht, ?_⟩
        have e : bL.mem SR (stA t) = bL.mem S1 (stA t) := by
          rw [stA_eq]; exact hw ht 3328#u64 (by decide) (by decide)
        rwa [e] at hb
      · rw [hstTv] at hb; exact absurd hb hnb8
    refine ⟨E, EQ, fun e he => (hE e he).elim, fun e he => (hE e he).elim,
      fun e he => (hE e he).elim, fun e he => (hE e he).elim, fun t ht hX hb => ?_,
      fun t ht hX hs => ?_, fun t ht hX hs => ?_, fun e => (t3 e).trans richH_epnt.symm,
      fun e he => (hE e he).elim, fun e he => (hE e he).elim, fun e he => (hE e he).elim⟩
    · obtain ⟨ht', hb'⟩ := hbl t ht hb
      exact (hE _ (e5 t ht' hX hb').1).elim
    · have hb : Blocked (bL.mem SR (stA t)) := by
        rcases hs with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      obtain ⟨ht', hb'⟩ := hbl t ht hb
      exact (hE _ (e5 t ht' hX hb').1).elim
    · have hb : Blocked (bL.mem SR (stA t)) := Or.inr (Or.inr hs)
      obtain ⟨ht', hb'⟩ := hbl t ht hb
      exact (hE _ (e5 t ht' hX hb').1).elim
  · have e := s_nodeA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (o := layout.node.CUR_THREAD)
      (by simp [layout.node.CUR_THREAD])
    rw [e]; exact hold q.curT
  · have e := s_nodeA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (o := layout.node.IDLE_THREAD)
      (by simp [layout.node.IDLE_THREAD])
    rw [e]; exact hold q.idleT
  · rcases hm ht with ht | rfl
    · rw [hksb]; exact q.ksOut t ht
    · right; rw [hksb, hk, vTV]; omega
  · have hal : Aligned a := ha.1
    rcases rich_omega_cases ha with h | ⟨hs, hb⟩
    · have o := (q.omega a h).ksb hksb
      refine ⟨o.1, fun t ht => ?_, o.2.2⟩
      rcases hm ht with ht | rfl
      · exact o.2.1 t ht
      · left; rw [vTV]; have := w1_omega_lt h; omega
    · refine ⟨hal, fun t ht => ?_, fun c hc => Or.inr (by have := hnb c hc; omega)⟩
      rcases hm ht with ht | rfl
      · right; have := w1_tcb_end ht; omega
      · rw [vTV]; exact hb
  · rcases hm ht with ht | rfl
    · have e : bL.mem SR (inqA t) = bL.mem S1 (inqA t) := hw ht 3592#u64 (by decide) (by decide)
      rw [e]; exact q.inqLt t ht
    · rw [hinTv]; decide


/-! ## `sr`: the scheduler relation with the SC relation -/

set_option maxHeartbeats 1600000 in
theorem richK_ntfn {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Notification}
    (h : richKA KB IB 1 now mt sl p = some (.notification x)) :
    w1KA KB IB 1 now mt sl p = some (.notification x) := by
  unfold richKA w1vKA at h
  split_ifs at h <;> first | exact h | (cases h)

theorem richTh_cases {p : U64} {k : ObjKindA} (h : richThA KB IB 1 p = some k) :
    p = bwv TVn ∨ p = bwv VRn ∨ p = bwv VBn ∨ w1vThA KB IB 1 p = some k := by
  unfold richThA at h
  split_ifs at h with e1 e2
  · exact Or.inl e1
  · rcases e2 with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr h))

theorem richMA_aff_tv : (richMA IB 1).tcbAffinity (specPtr (bwv TVn)) = some 0 := by
  unfold richMA; dsimp only; rw [if_pos rfl]

theorem richMA_aff_old {p : Fl4SpecA64.ObjRef} (h : p ≠ specPtr (bwv TVn)) :
    (richMA IB 1).tcbAffinity p = (w1MA IB 1).tcbAffinity p := by
  unfold richMA; dsimp only; rw [if_neg h]

theorem w1_ne_tv {t : U64} (ht : t ∈ (w1H KB IB 1).tcbs) : specPtr t ≠ specPtr (bwv TVn) := fun e => by
  have h := w1_tcb_end ht
  rw [specPtr_inj e, vTV] at h
  omega

/-- An SC word (offset `< 512`, as an address) of a `w1` SC is `w1`'s. -/
theorem s_scA {c a : U64} (hc : c ∈ (w1H KB IB 1).scs) (h1 : c.val ≤ a.val) (h2 : a.val < c.val + 512) :
    bL.mem SR a = bL.mem S1 a := by
  have hr : c.val + 512 ≤ RRn ∨ c.val = SCb := by
    rcases w1H_scs lay1 hc with ⟨hb, -⟩ | ⟨e, -⟩
    · obtain ⟨j, hj, rfl⟩ := bootC_of layA hb
      left
      rw [idleSA_val' layA hj]
      have := ibv
      omega
    · exact Or.inr e
  refine richMem_old (by norm_num) ?_
  rcases hr with h | h
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem rich_sr (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hth : ∀ t, (richZA KB IB 1).th t = some .tcb ↔ t ∈ (richZA KB IB 1).T)
    (hpl : PlaceA (richZA KB IB 1).th (LawfulStore.ksb (st := bst) SR)) :
    SchedSRA bst (richZA KB IB 1) (richMA IB 1) (w1SchedScCoreA IB) SR σR := by
  getJ1
  have R := J1.sr
  have hcov := J1.scCov
  have hcpu : LawfulStore.cpu (st := bst) SR = LawfulStore.cpu (st := bst) S1 := rfl
  have hksb : LawfulStore.ksb (st := bst) SR = LawfulStore.ksb (st := bst) S1 := rfl
  have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
  have hkw : ∀ K : U64, K.val < 4096 →
      bL.mem SR (wa (LawfulStore.ksb (st := bst) S1) K) = bL.mem S1 (wa (LawfulStore.ksb (st := bst) S1) K) := by
    intro K hK
    apply s_mem_ks
    have : (wa (LawfulStore.ksb (st := bst) S1) K).val = (LawfulStore.ksb (st := bst) S1).val + K.val := by
      rw [wa_valP]
      rw [hk]; omega
    rw [this, hk]
    omega
  have hn0 : ∀ o : U64, o.val < 4288 →
      bL.mem SR (LawfulStore.nodeAt (st := bst) SR (LawfulStore.cpu (st := bst) SR) o) =
        bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 (LawfulStore.cpu (st := bst) S1) o) := fun o ho => s_nodeA ho
  have hc128 : ∀ c ∈ (w1ZA KB IB 1).Cs, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  have hrk : (σR).readyQueues = (w1SUA KB IB 1 now mt sl uw).readyQueues := rfl
  have hq : ∀ d p, (σR).readyQueues d p = [] := fun _ _ => rfl
  have hrl : (σR).releaseQueue = [] := rfl
  have hsck : ∀ c ∈ (w1H KB IB 1).scs, (σR).kheap (scNameA (w1MA IB 1) c) =
      (w1SUA KB IB 1 now mt sl uw).kheap (scNameA (w1MA IB 1) c) := fun c hc => richK_scName hc
  have wsc : ∀ {t : U64}, t ∈ (w1H KB IB 1).tcbs → bL.mem SR (scA t) = bL.mem S1 (scA t) := fun ht =>
    s_tcbW ht (K := 3464#u64) (by decide) (by decide)
  have tvsc : bL.mem SR (scA (bwv TVn)) = 0#u64 :=
    tv_zero (K := 3464#u64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have tvdom : bL.mem SR (domA (bwv TVn)) = 0#u64 :=
    tv_zero (K := 3432#u64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have tvaff : bL.mem SR (affA (bwv TVn)) = 0#u64 :=
    tv_zero (K := 3520#u64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have tvprio : bL.mem SR (prioA (bwv TVn)) = 255#u64 := by
    rw [prioA_eq', tvMemW (by decide)]; rfl
  have sch : SchedRelNoStA (L := bL) (richZA KB IB 1).T (richZA KB IB 1).C (richZA KB IB 1).Cs
      (richZA KB IB 1).curOf (richZA KB IB 1).curScOf SR σR (richMA IB 1) := by
    have h := R.sch
    refine
      { core := h.core
        cpuCs := h.cpuCs
        curOfW := fun c hc => ?_
        curScOfW := fun c hc => ?_
        cur := h.cur
        csc := h.csc
        idle := ?_
        idleOf := fun c hc => ?_
        idleScOf := fun c hc => ?_
        act := ?_
        time := ?_
        aff := fun t ht => ?_
        affT := fun p c hp => ?_
        tcb := fun t ht => ?_
        sc := fun c hc => ?_
        scOff := fun c hc => h.scOff c (rich_C.1 hc) }
    · rw [s_node (hc128 c hc) (by simp [layout.node.CUR_THREAD])]; exact h.curOfW c hc
    · rw [s_node (hc128 c hc) (by simp [layout.node.CUR_SC])]; exact h.curScOfW c hc
    · have e := hn0 layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD])
      have := h.idle
      unfold LawfulStore.idleW at this ⊢
      rw [e]; exact this
    · rw [s_node (hc128 c hc) (by simp [layout.node.IDLE_THREAD])]; exact h.idleOf c hc
    · rw [s_node (hc128 c hc) (by simp [layout.node.IDLE_SC])]; exact h.idleScOf c hc
    · have hact : LawfulStore.actionW (st := bst) SR = LawfulStore.actionW (st := bst) S1 := by
        unfold LawfulStore.actionW
        exact s_nodeA (by simp [layout.node.SCHED_ACTION])
      rw [hact]; exact h.act
    · have e : bL.curTime SR = bL.curTime S1 :=
        s_nodeA (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
      rw [e]; exact h.time
    · rcases rich_T.1 ht with ht | rfl
      · rw [richMA_aff_old (w1_ne_tv ht)]
        have e : bL.mem SR (affA t) = bL.mem S1 (affA t) := s_tcbW ht (K := 3520#u64) (by decide) (by decide)
        rw [e]; exact h.aff t ht
      · rw [richMA_aff_tv, tvaff]; rfl
    · by_cases e : p = specPtr (bwv TVn)
      · exact ⟨bwv TVn, rich_T.2 (Or.inr rfl), e.symm⟩
      · rw [richMA_aff_old e] at hp
        obtain ⟨t, ht, e2⟩ := h.affT p c hp
        exact ⟨t, rich_T.2 (Or.inl ht), e2⟩
    · rcases rich_T.1 ht with ht | rfl
      · obtain ⟨x0, h0, e⟩ := h.tcb t ht
        obtain ⟨x, hx, hxx⟩ := s_up ht h0
        rcases hxx with rfl | ⟨rfl, rfl⟩ <;> exact ⟨_, hx, by rw [wsc ht]; exact e⟩
      · refine ⟨tcbVmA, richK_tv, ?_⟩
        show _ = optScA _ (bL.mem SR (scA (bwv TVn)))
        rw [tvsc]
        simp [optScA, tcbVmA, Fl4SpecA64.defaultTcb]
    · have hc' := rich_C.1 hc
      obtain ⟨y, n, e, f⟩ := h.sc c hc'
      refine ⟨y, n, ?_, ?_⟩
      · exact s_scUp hcov rfl e
      · rw [s_scW hc' (K := 24#u64) (by decide)]; exact f
  have hsz : ∀ c, c ∈ (richZA KB IB 1).C → ∀ x n, (σR).kheap (scNameA (richMA IB 1) c) = some (.schedContext x n) →
      ∀ a, ScObjA c n a → c.val ≤ a.val ∧ a.val < c.val + 512 := by
    intro c hc x n hx a ob
    have hc' := rich_C.1 hc
    have hx' : (w1SUA KB IB 1 now mt sl uw).kheap (scNameA (w1MA IB 1) c) = some (.schedContext x n) := by
      rw [← hsck c hc']; exact hx
    have sz := (J1.scSize c hc' x n hx').1
    have ⟨z, hz⟩ := hc'
    have hbz : (w1H KB IB 1).scBits c = z := by unfold Heap.scBits; rw [hz]
    have hz8 : z ≤ 8 := by
      rcases scLoc hc' with l | l <;> omega
    have : 2 ^ (n + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ 8 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    unfold ScObjA at ob
    exact ⟨ob.1, by omega⟩
  have scr : ScStateRelA bst (richZA KB IB 1).C (richMA IB 1) SR σR := by
    refine ⟨fun c hc => ?_⟩
    have hc' := rich_C.1 hc
    obtain ⟨x, n, hkx, hx⟩ := R.scr.sc c hc'
    have hkR := s_scUp hcov rfl hkx
    refine ⟨x, n, hkR, hx.agree fun a ha hin => ?_⟩
    have o := hsz c hc x n hkR a (hx.in_obj hin)
    exact s_scA hc' o.1 o.2
  have rest : SchedRestA (L := bL) (richZA KB IB 1) SR σR (richMA IB 1) := by
    have T := R.rest
    refine
      { rq := fun p hp => T.rq p hp
        rqDom := fun d p hd => hq d p
        rel := T.rel
        consumed := ?_
        repr := ?_
        curDom := ⟨T.curDom.1, ?_⟩
        domTime := ?_
        prio := fun t ht => ?_
        scMem := fun t ht h0 => ?_
        refillMax := fun c hc => ?_ }
    · rw [hn0 _ (by simp [layout.node.CONSUMED])]; exact T.consumed
    · rw [hn0 _ (by simp [layout.node.REPROGRAM])]; exact T.repr
    · rw [hksb, hkw 8#u64 (by decide)]; exact T.curDom.2
    · rw [hksb, hkw 16#u64 (by decide)]; exact T.domTime
    · rcases rich_T.1 ht with ht | rfl
      · obtain ⟨x, hx, d, dm, p⟩ := T.prio t ht
        obtain ⟨x', hx', hxx⟩ := s_up ht hx
        have ed : bL.mem SR (domA t) = bL.mem S1 (domA t) := s_tcbW ht (K := 3432#u64) (by decide) (by decide)
        have ep : bL.mem SR (prioA t) = bL.mem S1 (prioA t) := s_tcbW ht (K := 3448#u64) (by decide) (by decide)
        refine ⟨x', hx', ?_, ed.trans dm, ?_⟩
        · rcases hxx with rfl | ⟨rfl, rfl⟩ <;> exact d
        · rw [ep, p]
          rcases hxx with rfl | ⟨rfl, rfl⟩ <;> rfl
      · refine ⟨tcbVmA, richK_tv, ?_, tvdom, ?_⟩
        · simp [tcbVmA, Fl4SpecA64.defaultTcb]
        · rw [tvprio]; first | rfl | simp [tcbVmA]
    · rcases rich_T.1 ht with ht | rfl
      · rw [wsc ht] at h0 ⊢
        exact rich_C.2 (T.scMem t ht h0)
      · rw [tvsc] at h0; exact absurd rfl h0
    · have hc' := rich_C.1 hc
      obtain ⟨y, n, e, f⟩ := T.refillMax c hc'
      refine ⟨y, n, s_scUp hcov rfl e, ?_⟩
      rw [s_scW hc' (K := 72#u64) (by decide)]; exact f
  have scp : ScPlacedA (richZA KB IB 1).th (LawfulStore.ksb (st := bst) SR) (richZA KB IB 1).C (richMA IB 1) σR := by
    have P := R.scp
    refine ⟨fun c hc c' hc' e => P.inj c (rich_C.1 hc) c' (rich_C.1 hc') e,
      fun c hc c' hc' hne x n x' n' h1' h2' => P.disj c (rich_C.1 hc) c' (rich_C.1 hc') hne x n x' n'
        (by rw [← hsck c (rich_C.1 hc)]; exact h1') (by rw [← hsck c' (rich_C.1 hc')]; exact h2'),
      fun c hc x n hx a ha => ?_⟩
    have hc' := rich_C.1 hc
    have hx' : (w1SUA KB IB 1 now mt sl uw).kheap (scNameA (w1MA IB 1) c) = some (.schedContext x n) := by
      rw [← hsck c hc']; exact hx
    have o := P.out c hc' x n hx' a ha
    have bd := hsz c hc x n hx a ha
    have hv := w1_sc_val hc'
    refine ⟨fun p k hp => ?_, by rw [hksb]; exact o.2⟩
    rcases richTh_cases hp with e | e | e | h
    · exact Or.inl (by rw [e, vTV]; omega)
    · exact Or.inl (by rw [e, vVR]; omega)
    · exact Or.inl (by rw [e, vVB]; omega)
    · by_cases e : p = bwv FRn
      · exact Or.inl (by rw [e, vFR]; omega)
      · exact o.1 p k (by unfold w1vThA at h; rw [if_neg e] at h; exact h)
  have ecur : LawfulStore.curW (st := bst) SR = LawfulStore.curW (st := bst) S1 := by
    unfold LawfulStore.curW
    exact s_nodeA (o := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD])
  have curT : LawfulStore.curW (st := bst) SR ∈ (richZA KB IB 1).T := by
    rw [ecur]; exact rich_T.2 (Or.inl R.curT)
  have core : SchedCoreA bst (richZA KB IB 1).T (richZA KB IB 1).Cs SR (richZA KB IB 1).Q (richZA KB IB 1).R :=
    (rich_sq h1 hsl hr).toCoreA
  have curOn : bL.mem SR (affA (LawfulStore.curW (st := bst) SR)) = LawfulStore.cpu (st := bst) SR := by
    rw [ecur, hcpu]
    have e : bL.mem SR (affA (LawfulStore.curW (st := bst) S1)) = bL.mem S1 (affA (LawfulStore.curW (st := bst) S1)) :=
      s_tcbW R.curT (K := 3520#u64) (by decide) (by decide)
    rw [e]; exact R.curOn
  have run : RunQA σR := ⟨fun d p t ht => by (rw [hq d p] at ht; cases ht),
    fun t ht => by (rw [hrl] at ht; cases ht)⟩
  have actOn : ∀ u, (σR).schedulerAction = .switchThread (specPtr u) →
      u ∈ (richZA KB IB 1).T ∧ bL.mem SR (affA u) = LawfulStore.cpu (st := bst) SR := fun u hu => by
    obtain ⟨hT, hA⟩ := R.actOn u hu
    have e : bL.mem SR (affA u) = bL.mem S1 (affA u) := s_tcbW hT (K := 3520#u64) (by decide) (by decide)
    exact ⟨rich_T.2 (Or.inl hT), by rw [e, hcpu]; exact hA⟩
  have cscC : bL.mem SR (LawfulStore.nodeAt (st := bst) SR (LawfulStore.cpu (st := bst) SR) layout.node.CUR_SC) ∈
      (richZA KB IB 1).C := by
    rw [s_nodeA (o := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])]
    exact rich_C.2 R.cscC
  have scK' : ∀ p y k, (σR).kheap p = some (.schedContext y k) →
      (w1SUA KB IB 1 now mt sl uw).kheap p = some (.schedContext y k) := fun p y k hy =>
    richK_sc (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) hy
  have tv0 : ∀ x, (σR).kheap (specPtr (bwv TVn)) = some (.tcb x) → x = tcbVmA := fun x hx => by
    have e1 : richKA KB IB 1 now mt sl (specPtr (bwv TVn)) = some (.tcb x) := hx
    rw [richK_tv] at e1
    exact (Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj e1)).symm
  have tb : ∀ u x, u ≠ specPtr (bwv TVn) → (σR).kheap u = some (.tcb x) →
      ∃ x0, (w1SUA KB IB 1 now mt sl uw).kheap u = some (.tcb x0) ∧ (x = x0 ∨ (x = rootTcbBA ∧ x0 = rootTcbA)) := by
    intro u x hne hx
    rcases richK_tcb (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) hx with
      ⟨e, -⟩ | ⟨e, rfl⟩ | h
    · exact absurd e hne
    · subst e; exact ⟨rootTcbA, w1KA_rt, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨x, h, Or.inl rfl⟩
  have tvsc0 : tcbVmA.tcbSchedContext = none := by simp [tcbVmA, Fl4SpecA64.defaultTcb]
  have inv : ScInvA (richMA IB 1) σR := by
    have I := R.inv
    refine
      { refills := fun p y k hy => I.refills p y k (scK' p y k hy)
        rr := fun p y k hy => I.rr p y k (scK' p y k hy)
        ntfnIdle := fun p x hx => I.ntfnIdle p x (richK_ntfn hx)
        ntfnIdleOf := fun p x hx => I.ntfnIdleOf p x (richK_ntfn hx)
        relSc := fun u hu => by rw [hrl] at hu; cases hu
        sorted := by rw [hrl]; exact List.Pairwise.nil
        back := fun u x p hx hs => ?_
        tcbScNotIdle := fun u x p hx hs => ?_ }
    · by_cases e : u = specPtr (bwv TVn)
      · subst e; rw [tv0 x hx, tvsc0] at hs; cases hs
      · obtain ⟨x0, h0, c⟩ := tb u x e hx
        have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
        obtain ⟨y, k, e', f⟩ := I.back u x0 p h0 hs0
        exact ⟨y, k, s_scUp hcov rfl e', f⟩
    · by_cases e : u = specPtr (bwv TVn)
      · subst e; rw [tv0 x hx, tvsc0] at hs; cases hs
      · obtain ⟨x0, h0, c⟩ := tb u x e hx
        have hs0 : x0.tcbSchedContext = some p := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hs
        exact I.tcbScNotIdle u x0 p h0 hs0
  have rd : RdA σR := by
    intro u x hx hc x' scp' y k h1' h2' h3' h4' h5'
    by_cases e : u = specPtr (bwv TVn)
    · subst e; rw [tv0 x' h1', tvsc0] at h2'; cases h2'
    · obtain ⟨x0, h0, c⟩ := tb u x e hx
      have hc0 : inClassRSc x0.tcbState x0.tcbFault := by rcases c with rfl | ⟨rfl, rfl⟩ <;> exact hc
      obtain ⟨x1, g0, c'⟩ := tb u x' e h1'
      have hs0 : x1.tcbSchedContext = some scp' := by rcases c' with rfl | ⟨rfl, rfl⟩ <;> exact h2'
      exact R.rd u x0 h0 hc0 x1 scp' y k g0 hs0 (scK' _ _ _ h3') h4' (by
        change u ∉ ([] : List _)
        exact List.not_mem_nil)
  refine ⟨⟨sch, rest, scr, scp, hth, hpl, R.csN, by rw [hksb]; exact R.ksFit, curT, core, curOn, run, actOn, cscC,
    inv, fun c hc => ?_, fun c hc => ?_⟩, rd⟩
  · unfold scCoreA
    rw [s_scW (rich_C.1 hc) (K := layout.sc.CORE) (by simp [layout.sc.CORE])]
    exact R.scCore c (rich_C.1 hc)
  · rw [s_node (hc128 c hc) (by simp [layout.node.CUR_SC])]
    exact rich_C.2 (R.cscAll c hc)


theorem richG4 {A : Type} {AR : A → HwRootA → Prop} {a : A} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {J5 J7 : JSlotA BS} (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hth : ∀ t, (richZA KB IB 1).th t = some .tcb ↔ t ∈ (richZA KB IB 1).T)
    (hpl : PlaceA (richZA KB IB 1).th (LawfulStore.ksb (st := bst) (richS KB IB 1 r now mt sl uw))) :
    RichG4 bst AR (richZA KB IB 1) (richH KB IB 1) OS U Ac Pp Tb Lv (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅
      w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 J5 J7 (richS KB IB 1 r now mt sl uw) a
      (richSUA KB IB 1 now mt sl uw) (richMA IB 1) := by
  have J1 := w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1 canon1.2.2 hsc1 hsk1
    (fun (_ : Unit) _ => True) (a := ()) r now mt sl uw trivial (le_of_eq h1.symm) (le_of_eq h1) hsl hr
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) trivial trivial
  refine
    { sq := ?sq, sr := ?sr, scCov := ?scCov, scSize := ?scSize, ep := ?ep, ntfn := ?ntfn, reply := ?reply,
      bufCover := ?bufCover, bufNative := ?bufNative, iplaced := ?iplaced, ipcPlace := ?ipcPlace,
      idleNoFault := ?idleNoFault, mcp := ?mcp, yieldRel := ?yieldRel, sinv := ?sinv, blkQ := ?blkQ,
      schedValid := ?schedValid, domOK := ?domOK, ipiZero := ?ipiZero, symL := ?symL, sidle := ?sidle,
      idleAll := ?idleAll, activeReplyScs := ?activeReplyScs, ipcSorted := ?ipcSorted, ipcTh := ?ipcTh,
      utIpc := ?utIpc, ipcHeapCov := ?ipcHeapCov, scCpu := ?scCpu, scNZ := ?scNZ, bufAl := ?bufAl }
  case iplaced => exact rich_iplaced J1.iplaced
  case ipcPlace => exact rich_ipcPlace J1.ipcPlace
  case bufAl => exact rich_bufAl J1.bufAl
  case ipcTh => exact rich_ipcTh
  case utIpc => exact rich_utIpc
  case ipcSorted => exact rich_ipcSorted
  case ipcHeapCov => exact rich_ipcHeapCov J1.ipcHeapCov
  case scCpu => exact fun c hc => J1.scCpu c (rich_C.1 hc)
  case scNZ => exact fun c hc => J1.scNZ c (rich_C.1 hc)
  case scCov =>
    intro p x n h
    obtain ⟨c, hc, e⟩ := J1.scCov p x n (richK_sc h)
    exact ⟨c, rich_C.2 hc, e⟩
  case scSize =>
    intro c hc x n hk
    have hc' : c ∈ (w1H KB IB 1).scs := rich_C.1 hc
    have hk' : (w1SUA KB IB 1 now mt sl uw).kheap (scNameA (w1MA IB 1) c) = some (.schedContext x n) := by
      have h2 : richKA KB IB 1 now mt sl (scNameA (w1MA IB 1) c) = some (.schedContext x n) := hk
      rw [richK_scName hc'] at h2
      exact h2
    obtain ⟨h1, h2⟩ := J1.scSize c hc' x n hk'
    exact ⟨by rw [rich_scBits hc']; exact h1, fun hni => by rw [rich_scBits hc']; exact h2 hni⟩
  case idleNoFault =>
    intro c hc
    have hc1 : c < 1 := h1 ▸ hc
    obtain ⟨x, hx, hf⟩ := J1.idleNoFault c hc
    refine ⟨x, ?_, hf⟩
    change richKA KB IB 1 now mt sl (specPtr (idleTA IB c)) = some (.tcb x)
    rw [richK_idleT hc1]; exact hx
  case activeReplyScs =>
    intro p y k hk hne
    exact J1.activeReplyScs p y k (richK_sc hk) hne
  case ep =>
    have hE := J1.ep
    have hP := J1.iplaced.n.tcb
    refine ⟨fun e h => absurd h (Set.notMem_empty _), fun r h => absurd h (Set.notMem_empty _),
      fun t ht => ?_, fun bp hb k hk => ?_⟩
    · rcases rich_T.1 ht with ht | rfl
      · obtain ⟨x, hx, hrel⟩ := hE.tcb t ht
        obtain ⟨y, hy, hyx⟩ := rich_tcb_old ht hx
        refine ⟨y, hy, ?_⟩
        have hrel' := rich_TcbRelE_old hP ht hrel
        rcases hyx with rfl | ⟨rfl, rfl⟩
        · exact hrel'
        · exact tcbRelE_root hrel'
      · exact ⟨tcbVmA, richK_tv, tv_TcbRelE⟩
    · have h0 := hE.buf bp hb k hk
      have e := richMem_old (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt) (sl := sl)
        (uw := uw) (b := bufW bp.1 k) (by norm_num) (rich_bufOld ⟨bp, hb, k, hk, rfl⟩)
      refine ⟨?_, h0.2⟩
      show (bL.mem (richS KB IB 1 r now mt sl uw) (bufW bp.1 k)).bv = _
      rw [e]; exact h0.1
  case ntfn =>
    have hN := J1.ntfn
    have hP := J1.iplaced.n.tcb
    refine ⟨fun n h => absurd h (Set.notMem_empty _), fun t ht => ?_⟩
    rcases rich_T.1 ht with ht | rfl
    · obtain ⟨x, hx, hrel⟩ := hN.tcb t ht
      obtain ⟨y, hy, hyx⟩ := rich_tcb_old ht hx
      refine ⟨y, hy, ?_⟩
      have hf : TFieldsEq (bL.mem (w1S KB IB 1 r now mt sl uw)) (bL.mem (richS KB IB 1 r now mt sl uw)) t := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [stA_eq]; exact rich_oldF (hP t ht) ht (by decide) (by decide)
        · rw [tBlockA_eq]; exact rich_oldF (hP t ht) ht (by decide) (by decide)
        · rw [badgeRegA_eq]; exact rich_oldF (hP t ht) ht (by decide) (by decide)
        · rw [prioA_eq']; exact rich_oldF (hP t ht) ht (by decide) (by decide)
      have hrel' := hrel.frame hf
      rcases hyx with rfl | ⟨rfl, rfl⟩
      · exact hrel'
      · exact tcbRel1_root hrel'
    · exact ⟨tcbVmA, richK_tv, tv_TcbRel1⟩
  case reply =>
    have hR := J1.reply
    refine ⟨fun sc hsc => ?_, fun _ _ _ _ r hr _ => by simp at hr, fun r h => absurd h (Set.notMem_empty _),
      fun r h => absurd h (Set.notMem_empty _)⟩
    have hc' : sc ∈ (w1H KB IB 1).scs := rich_C.1 hsc
    obtain ⟨⟨x, n, hx, hs⟩, -, -, -⟩ := hR.stackRel sc hc'
    refine ⟨⟨x, n, ?_, hs⟩, fun r h => by simp at h, List.nodup_nil, fun i hi => by simp at hi⟩
    have h2 : richKA KB IB 1 now mt sl (scNameA (w1MA IB 1) sc) = w1KA KB IB 1 now mt sl (scNameA (w1MA IB 1) sc) :=
      richK_scName hc'
    exact h2.trans hx
  case bufNative =>
    have hP := J1.iplaced.n.tcb
    intro t ht
    rcases rich_T.1 ht with ht | rfl
    · have hn := J1.bufNative t ht
      have hw := rich_sbwords (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
        (hP t ht) ht
      rw [bufSlot_eqA] at hn ⊢
      unfold capAtA at hn ⊢
      rw [hw.1, hw.2]
      exact hn
    · rw [bufSlot_eqA]
      unfold capAtA
      have h0 : bL.mem (richS KB IB 1 r now mt sl uw) (sbWordA (bwv TVn)) = 0#u64 := by
        rw [tvMem (o := 64) (by norm_num) (by rw [sb_val tvAddr, vTV])]
        unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have h8 : bL.mem (richS KB IB 1 r now mt sl uw) (wa (sbWordA (bwv TVn)) 8#u64) = 0#u64 := by
        rw [tvMem (o := 72) (by norm_num) (by rw [sb8_val tvAddr, vTV])]
        unfold tvW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      show match Fl4ProofsA64.P1.CapRt.decodeF (bL.mem (richS KB IB 1 r now mt sl uw) (sbWordA (bwv TVn))).bv
          (bL.mem (richS KB IB 1 r now mt sl uw) (wa (sbWordA (bwv TVn)) 8#u64)).bv with
        | .Frame _ _ _ _ _ ept _ _ => ept = false
        | _ => True
      rw [h0, h8]
      have : Fl4ProofsA64.P1.CapRt.decodeF (0#u64).bv (0#u64).bv = .Null :=
        Fl4ProofsA64.P1.CapRt.rt_Null (by unfold Fl4ProofsA64.P1.CapRt.EncWf; trivial)
      rw [this]; trivial
  case bufCover =>
    have hP := J1.iplaced.n.tcb
    intro t ht x' b sb w hx' hb hl
    rcases rich_T.1 ht with ht | rfl
    · obtain ⟨x, hx, -⟩ := J1.ntfn.tcb t ht
      obtain ⟨y, hy, hyx⟩ := rich_tcb_old ht hx
      have hy' : richKA KB IB 1 now mt sl (specPtr t) = some (.tcb x') := hx'
      rw [hy'] at hy; cases hy
      have hf : x'.tcbIpcframe = x.tcbIpcframe ∧ x'.tcbIpcBuffer = x.tcbIpcBuffer := by
        rcases hyx with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hb0 : ipcBufOfA b x = some sb := by
        rw [← hb]; unfold ipcBufOfA; rw [hf.1, hf.2]
      have hw := rich_sbwords (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
        (hP t ht) ht
      have hi : bL.mem (richS KB IB 1 r now mt sl uw) (ibWordA t) =
          bL.mem (w1S KB IB 1 r now mt sl uw) (ibWordA t) :=
        rich_oldF (hP t ht) ht (by decide) (by decide)
      have hk : capA bst (richS KB IB 1 r now mt sl uw) (sbWordA t) =
          capA bst (w1S KB IB 1 r now mt sl uw) (sbWordA t) := by
        show capAtA (bL.mem _) _ = capAtA (bL.mem _) _
        unfold capAtA; rw [hw.1, hw.2]
      have hlk : msg.lookup_ipc_buffer bst (richS KB IB 1 r now mt sl uw) b t =
          msg.lookup_ipc_buffer bst (w1S KB IB 1 r now mt sl uw) b t := by
        have hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by
          simp [obj.Tcb.slot, lift, sbWordA]
        unfold msg.lookup_ipc_buffer
        rw [ipc_buffer_word, ipc_buffer_word, hi, hsl]
        simp only [bind_ok]
        rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, Fl4ProofsA64.P1.W7.R.ST.capA_eq, hk]
      rw [hlk] at hl
      exact J1.bufCover t ht x b sb w hx hb0 hl
    · exfalso
      have hy' : richKA KB IB 1 now mt sl (specPtr (bwv TVn)) = some (.tcb x') := hx'
      rw [richK_tv] at hy'; cases hy'
      simp [ipcBufOfA, tcbVmA, Fl4SpecA64.defaultTcb] at hb
  case sq => exact rich_sq h1 hsl hr
  case sr => exact rich_sr h1 hsl hr hth hpl
  case mcp => exact rich_mcp h1 hsl hr
  case yieldRel => exact rich_yieldRel h1 hsl hr
  case sinv => exact rich_sinv h1 hsl hr
  case blkQ => exact rich_blkQ h1 hsl hr
  case schedValid => exact rich_schedValid h1 hsl hr
  case domOK => exact rich_domOK h1 hsl hr
  case ipiZero => exact rich_ipiZero h1 hsl hr
  case symL => exact rich_symL h1 hsl hr
  case sidle => exact rich_sidle h1 hsl hr
  case idleAll => exact rich_idleAll h1 hsl hr


end g4s

end

end Fl4ProofsA64.P3.Wit
