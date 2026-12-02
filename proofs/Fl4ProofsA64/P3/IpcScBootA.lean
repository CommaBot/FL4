/-
P3 (AArch64): the scheduler's boot-state witnesses for the IPC join.
The S3 branch adds the idle-SC refill list [(now, mt), (now, 0)] to both
boot states. The join expresses that change as a heap map until the Stage-3
merge supplies S3's definitions. The root SC at w1 keeps its own time slice.
-/
import Fl4ProofsA64.P3.ScBootA
import Fl4ProofsA64.P2.BootVt
import Fl4ProofsA64.P3.IpcScReplyA

open Aeneas Aeneas.Std
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4SpecA64 Sched
noncomputable section

private def bootRefillObjA (now mt : U64) (root : Option ObjRef) (p : ObjRef) : KernelObject → KernelObject
  | .schedContext x n =>
      if root = some p then .schedContext x n
      else .schedContext { x with scRefills := [⟨now.bv, mt.bv⟩, ⟨now.bv, 0⟩] } n
  | obj => obj

private def bootRefillStateA (σ : State Unit) (now mt : U64) (root : Option ObjRef) : State Unit :=
  { σ with kheap := fun p => (σ.kheap p).map (bootRefillObjA now mt root p) }

/-- The w0 state with S3's two-refill idle SCs. -/
def w0SchedStateA (kb ib : U64) (nc : Nat) (now mt : U64) : State Unit :=
  bootRefillStateA (bootSA kb ib nc now) now mt none

/-- The w1 state with S3's two-refill idle SCs and the root SC's own time slice. -/
def w1SchedStateA (kb ib : U64) (nc : Nat) (now mt sl : U64) : State Unit :=
  bootRefillStateA (w1SA kb ib nc now sl) now mt (some (specPtr (bwv SCb)))

private theorem bootRefillScInvA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    {now mt : U64} {root : Option ObjRef}
    (hk : (bootRefillStateA σ now mt root).kheap p = some (.schedContext x n)) :
    ∃ y, σ.kheap p = some (.schedContext y n) := by
  change Option.map _ (σ.kheap p) = _ at hk
  cases h : σ.kheap p with
  | none => rw [h] at hk; cases hk
  | some obj =>
    rw [h] at hk
    cases obj <;> simp only [Option.map_some, bootRefillObjA] at hk
    case schedContext y k =>
      by_cases he : root = some p <;> simp only [he, ↓reduceIte] at hk <;> cases hk
      all_goals exact ⟨_, rfl⟩
    all_goals cases hk

private theorem bootHeapScNameA {kb ib : U64} {nc : Nat} (hL : BootLayA ib nc)
    {p : ObjRef} {x : SchedContext} {n : Nat} (hk : bootKA kb ib nc p = some (.schedContext x n)) :
    ∃ c ∈ bootCA ib nc, p = scNameA (bootMA ib nc) c := by
  unfold bootKA at hk
  split_ifs at hk with e _ hsc _
  · exact ⟨idleSA ib 0, ⟨0, hL.nc0, rfl⟩, e.trans (bootRen0 hL).symm⟩
  · cases hk
  · obtain ⟨c, hp, hc, e⟩ := hsc
    exact ⟨idleSA ib c, ⟨c, hc, rfl⟩, e.trans (bootRen hL hp hc).symm⟩
  · cases hk

/-- All spec SCs in the w0 heap are among the idle SCs in the scheduler ghosts. -/
theorem w0_scCovA {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) :
    ScCovA (bootZA kb ib nc).C (bootMA ib nc) (w0SchedStateA kb ib nc now mt) := by
  intro p x n hk
  obtain ⟨y, hy⟩ := bootRefillScInvA hk
  exact bootHeapScNameA hL hy

/-- All spec SCs in the w1 heap are named by the idle or root SC ghosts. -/
theorem w1_scCovA {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) :
    ScCovA (w1ZA kb ib nc).C (w1MA ib nc) (w1SchedStateA kb ib nc now mt sl) := by
  intro p x n hk
  obtain ⟨y, hy⟩ := bootRefillScInvA hk
  change w1KA kb ib nc now sl p = _ at hy
  unfold w1KA at hy
  split_ifs at hy with _ _ er _ _ _
  · cases hy
  · cases hy
  · have ep : p = specPtr (bwv SCb) := by
      rw [← specPtr_fl4Ptr p]
      exact congrArg specPtr (UScalar.eq_of_val_eq (er.trans vSC.symm))
    exact ⟨bwv SCb, w1_rsc, ep.trans (w1Ren_SC hL P).symm⟩
  · cases hy
  · cases hy
  · cases hy
  · obtain ⟨c, hc, ep⟩ := bootHeapScNameA hL hy
    have hc1 : c ∈ (bootH kb ib nc).scs := by rw [← bootCA_eq hL]; exact hc
    exact ⟨c, (w1_idleS P hc1).1, ep⟩

private def bootScValueA (t now budget : U64) : SchedContext :=
  { defaultSchedContext with
    scTcb := some (specPtr t)
    scRefills := [⟨now.bv, budget.bv⟩, ⟨now.bv, 0⟩]
    scRefillMax := 2 }

private def bootScWordA (t now budget : U64) (k : Nat) : U64 :=
  if k = 24 then t else if k = 72 then 2#u64 else if k = 88 then 1#u64
  else if k = 96 ∨ k = 112 then now else if k = 104 then budget else 0#u64

private theorem bootRefillTcbA {σ : State Unit} {now mt : U64} {root : Option ObjRef}
    {p : ObjRef} {x : Tcb} :
    (bootRefillStateA σ now mt root).kheap p = some (.tcb x) ↔ σ.kheap p = some (.tcb x) := by
  change Option.map _ (σ.kheap p) = _ ↔ _
  cases σ.kheap p with
  | none => simp
  | some obj =>
    cases obj <;> simp only [Option.map_some, bootRefillObjA]
    case schedContext y n =>
      by_cases he : root = some p <;> simp [he]

private theorem bootRefillNtfnA {σ : State Unit} {now mt : U64} {root : Option ObjRef}
    {p : ObjRef} {x : Notification} :
    (bootRefillStateA σ now mt root).kheap p = some (.notification x) ↔ σ.kheap p = some (.notification x) := by
  change Option.map _ (σ.kheap p) = _ ↔ _
  cases σ.kheap p with
  | none => simp
  | some obj =>
    cases obj <;> simp only [Option.map_some, bootRefillObjA]
    case schedContext y n =>
      by_cases he : root = some p <;> simp [he]

private def bootScReplaceA (now mt : U64) (root : Option ObjRef) (p : ObjRef) (x : SchedContext) : SchedContext :=
  if root = some p then x else { x with scRefills := [⟨now.bv, mt.bv⟩, ⟨now.bv, 0⟩] }

private theorem bootRefillScA {σ : State Unit} {now mt : U64} {root : Option ObjRef}
    {p : ObjRef} {x : SchedContext} {n : Nat} (h : σ.kheap p = some (.schedContext x n)) :
    (bootRefillStateA σ now mt root).kheap p = some (.schedContext (bootScReplaceA now mt root p x) n) := by
  change Option.map _ (σ.kheap p) = _
  rw [h]
  by_cases he : root = some p <;> simp only [Option.map_some, bootRefillObjA, bootScReplaceA, he, ↓reduceIte]

private theorem bootScReplace_periodA (now mt : U64) (root : Option ObjRef) (p : ObjRef) (x : SchedContext) :
    (bootScReplaceA now mt root p x).scPeriod = x.scPeriod := by
  unfold bootScReplaceA
  by_cases he : root = some p <;> simp only [he, ↓reduceIte]

private theorem bootScReplace_tcbA (now mt : U64) (root : Option ObjRef) (p : ObjRef) (x : SchedContext) :
    (bootScReplaceA now mt root p x).scTcb = x.scTcb := by
  unfold bootScReplaceA
  by_cases he : root = some p <;> simp only [he, ↓reduceIte]

private theorem bootScReplace_maxA (now mt : U64) (root : Option ObjRef) (p : ObjRef) (x : SchedContext) :
    (bootScReplaceA now mt root p x).scRefillMax = x.scRefillMax := by
  unfold bootScReplaceA
  by_cases he : root = some p <;> simp only [he, ↓reduceIte]

private theorem bootRefillInvA {σ : State Unit} {m : McState} {now mt : U64} {root : Option ObjRef}
    (H : ScInvA m σ) (hrel : σ.releaseQueue = [])
    (hp : ∀ p x n, σ.kheap p = some (.schedContext x n) → x.scPeriod = 0)
    (hi : ∀ p x n, σ.kheap p = some (.schedContext x n) → root ≠ some p → ¬ NotIdleScA m p) :
    ScInvA m (bootRefillStateA σ now mt root) where
  refills p y n h _ hne := by
    obtain ⟨x, hx⟩ := bootRefillScInvA h
    rw [bootRefillScA hx] at h
    cases h
    exact (hne ((bootScReplace_periodA now mt root p x).trans (hp p x n hx))).elim
  rr p y n h ha _ := by
    obtain ⟨x, hx⟩ := bootRefillScInvA h
    rw [bootRefillScA hx] at h
    cases h
    by_cases hr : root = some p
    · simp only [bootScReplaceA, hr, ↓reduceIte] at ha ⊢
      exact H.rr p x n hx ha (hp p x n hx)
    · refine ⟨?_, fun hni => (hi p x n hx hr hni).elim⟩
      simp [bootScReplaceA, hr]
  ntfnIdle p x h := H.ntfnIdle p x (bootRefillNtfnA.1 h)
  ntfnIdleOf p x h := H.ntfnIdleOf p x (bootRefillNtfnA.1 h)
  relSc u hu := by
    change u ∈ σ.releaseQueue at hu
    rw [hrel] at hu
    cases hu
  sorted := by
    change σ.releaseQueue.Pairwise _
    rw [hrel]
    exact List.Pairwise.nil
  back u x p hk hs := by
    obtain ⟨y, n, hy, ht⟩ := H.back u x p (bootRefillTcbA.1 hk) hs
    exact ⟨_, n, bootRefillScA hy, (bootScReplace_tcbA now mt root p y).trans ht⟩
  tcbScNotIdle u x p hk := H.tcbScNotIdle u x p (bootRefillTcbA.1 hk)

section BootRelation
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem bootRefillSchedA {Z : XSetsA} {s : S} {σ : State Unit} {m : McState}
    {now mt : U64} {root : Option ObjRef}
    (h : SchedRelNoStA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m) :
    SchedRelNoStA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s (bootRefillStateA σ now mt root) m where
  __ := h
  tcb t ht := by
    obtain ⟨x, hx, hs⟩ := h.tcb t ht
    exact ⟨x, bootRefillTcbA.2 hx, hs⟩
  sc c hc := by
    obtain ⟨x, n, hx, hs⟩ := h.sc c hc
    exact ⟨_, n, bootRefillScA hx, (bootScReplace_tcbA now mt root (scNameA m c) x).trans hs⟩

private theorem bootRefillRestA {Z : XSetsA} {s : S} {σ : State Unit} {m : McState}
    {now mt : U64} {root : Option ObjRef} (h : SchedRestA (L := L) Z s σ m) :
    SchedRestA (L := L) Z s (bootRefillStateA σ now mt root) m where
  __ := h
  prio t ht := by
    obtain ⟨x, hx, hs⟩ := h.prio t ht
    exact ⟨x, bootRefillTcbA.2 hx, hs⟩
  refillMax c hc := by
    obtain ⟨x, n, hx, hs⟩ := h.refillMax c hc
    exact ⟨_, n, bootRefillScA hx, (bootScReplace_maxA now mt root (scNameA m c) x).trans hs⟩

private theorem bootRefillPlaceA {C : Set U64} {th : TypedHeapA} {kb now mt : U64}
    {σ : State Unit} {m : McState} {root : Option ObjRef} (h : ScPlacedA th kb C m σ) :
    ScPlacedA th kb C m (bootRefillStateA σ now mt root) where
  inj := h.inj
  disj c hc d hd hne _ _ _ _ hx hy a ha :=
    let ⟨_, hx0⟩ := bootRefillScInvA hx
    let ⟨_, hy0⟩ := bootRefillScInvA hy
    h.disj c hc d hd hne _ _ _ _ hx0 hy0 a ha
  out c hc _ _ hx a ha :=
    let ⟨_, hx0⟩ := bootRefillScInvA hx
    h.out c hc _ _ hx0 a ha

end BootRelation

section BootScRelation
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem bootRefillAddrA (sc : U64) :
    rtA sc 0#u64 = scWA sc 96#u64 ∧ raA sc 0#u64 = scWA sc 104#u64 ∧
    rtA sc 1#u64 = scWA sc 112#u64 ∧ raA sc 1#u64 = scWA sc 120#u64 := by
  simp only [rtA, raA, scWA, layout.sc.REFILLS, layout.sc.REFILL_SIZE]
  <;> apply_rules [And.intro] <;> apply UScalar.eq_of_val_eq <;>
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      Nat.mod_add_mod]

private theorem bootRefillsA {s : S} {sc t now budget : U64}
    (words : ∀ K : U64, K.val < 128 → K.val ≠ 16 → L.mem s (scWA sc K) = bootScWordA t now budget K.val)
    (hm : L.rmax s sc = 2#u64) (hh : L.rhead s sc = 0#u64) (ht : L.rtail s sc = 1#u64) :
    (L.refills s sc).map toRefillA = (bootScValueA t now budget).scRefills := by
  have hsize : L.size s sc = 2 := by rw [LawfulStore.size, hm, hh, ht]; decide
  have ix0 : L.ix s sc 0 = 0#u64 := by rw [LawfulStore.ix, hm, hh]; rfl
  have ix1 : L.ix s sc 1 = 1#u64 := by rw [LawfulStore.ix, hm, hh]; rfl
  have a := bootRefillAddrA sc
  have h0 : L.refill s sc 0#u64 = ⟨now, budget⟩ := by
    unfold LawfulStore.refill
    rw [a.1, a.2.1, words 96#u64 (by decide) (by decide), words 104#u64 (by decide) (by decide)]
    rfl
  have h1 : L.refill s sc 1#u64 = ⟨now, 0#u64⟩ := by
    unfold LawfulStore.refill
    rw [a.2.2.1, a.2.2.2, words 112#u64 (by decide) (by decide), words 120#u64 (by decide) (by decide)]
    rfl
  rw [LawfulStore.refills, hsize]
  change [toRefillA (L.rf s sc 0), toRefillA (L.rf s sc 1)] = _
  rw [LawfulStore.rf, ix0, LawfulStore.rf, ix1, h0, h1]
  rfl

private theorem bootScValueRelA {s : S} {sc t now budget : U64} {n : Nat} {idle : Prop}
    (pl : Placed sc (n + minSchedContextBits)) (ht : t ≠ 0#u64)
    (words : ∀ K : U64, K.val < 128 → K.val ≠ 16 → L.mem s (scWA sc K) = bootScWordA t now budget K.val) :
    ScRelWA st idle s sc (bootScValueA t now budget) n := by
  have hm : L.rmax s sc = 2#u64 := by rw [LawfulStore.rmax, maxA_eqS, words 72#u64 (by decide) (by decide)]; rfl
  have hh : L.rhead s sc = 0#u64 := by rw [LawfulStore.rhead, headA_eqS, words 80#u64 (by decide) (by decide)]; rfl
  have hl : L.rtail s sc = 1#u64 := by rw [LawfulStore.rtail, tailA_eqS, words 88#u64 (by decide) (by decide)]; rfl
  have W : RefillsWF st s sc (n + minSchedContextBits) := by
    refine ⟨pl, ?_, ?_, ?_, ?_⟩
    · rw [hm]; unfold sporadic.MIN_REFILLS; decide
    · rw [hm]
      have b : 2 ^ 7 ≤ 2 ^ (n + minSchedContextBits) := Nat.pow_le_pow_right (by decide) (by unfold minSchedContextBits; omega)
      rw [absMax, if_neg (Nat.not_le_of_lt pl.lt64)]
      change 2 ≤ (2 ^ (n + minSchedContextBits) - 96) / 16
      omega
    · rw [hh, hm]; decide
    · rw [hl, hm]; decide
  have p : (bootScValueA t now budget).scPeriod = (L.rperiod s sc).bv := by
    rw [LawfulStore.rperiod, periodA_eqS, words 0#u64 (by decide) (by decide)]; rfl
  have c : (bootScValueA t now budget).scConsumed = (L.mem s (scWA sc 8#u64)).bv := by rw [words 8#u64 (by decide) (by decide)]; rfl
  have tb : (bootScValueA t now budget).scTcb = optRefS (L.mem s (scWA sc 24#u64)) := by
    rw [words 24#u64 (by decide) (by decide)]; change some (specPtr t) = optRefS t
    simp [optRefS, ht]
  have rp : (bootScValueA t now budget).scReplies.head? = optRefS (L.mem s (scWA sc 32#u64)) := by
    rw [words 32#u64 (by decide) (by decide)]; rfl
  have nt : (bootScValueA t now budget).scNtfn = optRefS (L.mem s (scWA sc 40#u64)) := by rw [words 40#u64 (by decide) (by decide)]; rfl
  have ba : (bootScValueA t now budget).scBadge = (L.mem s (scWA sc 48#u64)).bv := by rw [words 48#u64 (by decide) (by decide)]; rfl
  have yf : (bootScValueA t now budget).scYieldFrom = optRefS (L.mem s (scWA sc 56#u64)) := by
    rw [words 56#u64 (by decide) (by decide)]; rfl
  have sp : (bootScValueA t now budget).scSporadic = decide (L.mem s (scWA sc 64#u64) ≠ 0#u64) := by
    rw [words 64#u64 (by decide) (by decide)]; rfl
  have ma : (L.rmax s sc).val = (bootScValueA t now budget).scRefillMax := by rw [hm]; rfl
  have ha : (L.rmax s sc).val ≠ 0 := by rw [hm]; decide
  exact ⟨pl, p, c, tb, rp, nt, ba, yf, sp, fun _ => ha, fun _ => ha, ma,
    fun _ => ⟨W, p, c, tb, rp, nt, ba, yf, sp, ma, (bootRefillsA words hm hh hl).symm⟩⟩

end BootScRelation

section BootWitness
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

private theorem idleBootScPlacedA (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    Placed (idleSA ib c) (0 + minSchedContextBits) := by
  have ha := hL.al
  have hf := hL.fit
  refine ⟨by decide, ?_, ?_⟩ <;> rw [idleSA_val hL hc]
  · change _ % 128 = 0
    omega
  · change ib.val + 8192 * c + 4096 + 128 ≤ 2 ^ 64
    omega

private theorem idleBootWordsA (P : BootLay kb ib nc) (hL : BootLayA ib nc) {c : Nat} (hc : c < nc)
    (K : U64) (hK : K.val < 128) (hcore : K.val ≠ 16) :
    bL.mem (bootS kb ib nc r now mt) (scWA (idleSA ib c) K) =
      bootScWordA (idleTA ib c) now mt K.val := by
  change bootM kb ib nc r now mt (core.num.U64.wrapping_add (idleSA ib c) K) = _
  rw [scM P hc (idleSA_val' hL hc) (by omega)]
  by_cases h24 : K.val = 24
  · rw [scW, bootScWordA, if_neg hcore, if_pos h24, if_pos h24]
    apply UScalar.eq_of_val_eq
    rw [idleTA_val hL hc, bwv_val (by have := hL.fit; omega)]
    omega
  · simp only [scW, bootScWordA, if_neg hcore, if_neg h24]
    by_cases h96 : K.val = 96 <;> by_cases h112 : K.val = 112 <;>
      simp [h96, h112]

private theorem bootIdleHeapA (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    bootKA kb ib nc (scNameA (bootMA ib nc) (idleSA ib c)) =
      some (.schedContext (idleScObjA (specPtr (idleTA ib c))) 0) := by
  rcases Nat.eq_zero_or_pos c with rfl | hp
  · rw [show scNameA (bootMA ib nc) (idleSA ib 0) = idleScPtr from bootRen0 hL]
    exact bootKA_sc0 hL
  · rw [show scNameA (bootMA ib nc) (idleSA ib c) = specPtr (idleSA ib c) from bootRen hL hp hc]
    exact bootKA_sc hL hp hc

theorem w0_scStateRelA (P : BootLay kb ib nc) (hL : BootLayA ib nc) :
    ScStateRelA bst (bootZA kb ib nc).C (bootMA ib nc) (bootS kb ib nc r now mt) (w0SchedStateA kb ib nc now mt) := by
  constructor
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨bootScValueA (idleTA ib c) now mt, 0, ?_,
    bootScValueRelA (idleBootScPlacedA hL hc) (idleTA_ne0 hL hc) (idleBootWordsA P hL hc)⟩
  change Option.map _ (bootKA kb ib nc _) = _
  rw [bootIdleHeapA hL hc]
  rfl

theorem w1_scStateRelA (P : BootLay1 kb ib nc) (hL : BootLayA ib nc)
    (hnn : fl4A64Platform.numNodes ≤ nc) :
    ScStateRelA bst (w1ZA kb ib nc).C (w1MA ib nc) (w1S kb ib nc r now mt sl uw)
      (w1SchedStateA kb ib nc now mt sl) := by
  constructor
  intro sc hsc
  rcases w1Sc P hsc with ⟨hI, _⟩ | ⟨rfl, _⟩
  · obtain ⟨c, hc, rfl⟩ := bootC_of hL hI
    have word (K : U64) (hK : K.val < 128) (hcore : K.val ≠ 16) :
        bL.mem (w1S kb ib nc r now mt sl uw) (scWA (idleSA ib c) K) =
          bootScWordA (idleTA ib c) now mt K.val := by
      rw [show scWA (idleSA ib c) K = core.num.U64.wrapping_add (idleSA ib c) K from rfl, w1_sI P hI (by omega)]
      exact idleBootWordsA P.w0 hL hc K hK hcore
    refine ⟨bootScValueA (idleTA ib c) now mt, 0, ?_,
      bootScValueRelA (idleBootScPlacedA hL hc) (idleTA_ne0 hL hc) word⟩
    change Option.map _ (w1KA kb ib nc now sl _) = _
    rcases Nat.eq_zero_or_pos c with rfl | hp
    · rw [show scNameA (w1MA ib nc) (idleSA ib 0) = idleScPtr from bootRen0 hL, w1KA_sc0 hL]
      simp only [Option.map_some, bootRefillObjA, if_neg (show some (specPtr (bwv SCb)) ≠ some idleScPtr from
        fun e => (w1_rootSc_notIdleA hL P hnn).1 (Option.some.inj e))]
      <;> rfl
    · rw [show scNameA (w1MA ib nc) (idleSA ib c) = specPtr (idleSA ib c) from bootRen hL hp hc,
        w1KA_scc hL P hp hc]
      have e : specPtr (bwv SCb) ≠ specPtr (idleSA ib c) := by
        intro he
        have hh := congrArg UScalar.val (specPtr_inj he)
        rw [vSC, idleSA_val hL hc] at hh
        have := P.ibR
        omega
      simp only [Option.map_some, bootRefillObjA, if_neg (show some (specPtr (bwv SCb)) ≠ some (specPtr (idleSA ib c)) from
        fun he => e (Option.some.inj he))]
      <;> rfl
  · have word (K : U64) (hK : K.val < 128) (_ : K.val ≠ 16) :
        bL.mem (w1S kb ib nc r now mt sl uw) (scWA (bwv SCb) K) =
          bootScWordA (bwv RTb) now sl K.val := by
      rw [show scWA (bwv SCb) K = core.num.U64.wrapping_add (bwv SCb) K from rfl, w1_sR P hK]
      by_cases h96 : K.val = 96 <;> by_cases h112 : K.val = 112 <;>
        simp [rscW, bootScWordA, h96, h112]
    have pl : Placed (bwv SCb) (7 + minSchedContextBits) := by
      refine ⟨by decide, ?_, ?_⟩ <;> rw [vSC] <;> decide
    have ht : bwv RTb ≠ 0#u64 := fun e => by have z := congrArg UScalar.val e; rw [vRT] at z; contradiction
    refine ⟨rootScA now sl, 7, ?_, bootScValueRelA pl ht word⟩
    change Option.map _ (w1KA kb ib nc now sl _) = _
    rw [show scNameA (w1MA ib nc) (bwv SCb) = specPtr (bwv SCb) from w1Ren_SC hL P, w1KA_sc]
    simp only [Option.map_some, bootRefillObjA, ↓reduceIte]

private theorem w1IdleHeapA (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    w1KA kb ib nc now sl (scNameA (w1MA ib nc) (idleSA ib c)) =
      some (.schedContext (idleScObjA (specPtr (idleTA ib c))) 0) := by
  rcases Nat.eq_zero_or_pos c with rfl | hp
  · rw [show scNameA (w1MA ib nc) (idleSA ib 0) = idleScPtr from bootRen0 hL]
    exact w1KA_sc0 hL
  · rw [show scNameA (w1MA ib nc) (idleSA ib c) = specPtr (idleSA ib c) from bootRen hL hp hc]
    exact w1KA_scc hL P hp hc

private theorem rootScNameNeIdleA (P : BootLay1 kb ib nc) (hL : BootLayA ib nc)
    (hnn : fl4A64Platform.numNodes ≤ nc) {c : Nat} (hc : c < nc) :
    scNameA (w1MA ib nc) (idleSA ib c) ≠ scNameA (w1MA ib nc) (bwv SCb) := by
  rw [show scNameA (w1MA ib nc) (bwv SCb) = specPtr (bwv SCb) from w1Ren_SC hL P]
  rcases Nat.eq_zero_or_pos c with rfl | hp
  · rw [show scNameA (w1MA ib nc) (idleSA ib 0) = idleScPtr from bootRen0 hL]
    exact (w1_rootSc_notIdleA hL P hnn).1.symm
  · rw [show scNameA (w1MA ib nc) (idleSA ib c) = specPtr (idleSA ib c) from bootRen hL hp hc]
    intro e
    have hv := congrArg UScalar.val (specPtr_inj e)
    rw [vSC, idleSA_val hL hc] at hv
    have := P.ibR
    omega

private theorem w1BootScRangeA (P : BootLay1 kb ib nc) (hL : BootLayA ib nc)
    {c a : U64} (hc : c ∈ (w1H kb ib nc).scs)
    {x : SchedContext} {n : Nat}
    (hk : (w1SA kb ib nc now sl).kheap (scNameA (w1MA ib nc) c) = some (.schedContext x n))
    (ha : ScObjA c n a) :
    (∃ j < nc, c = idleSA ib j ∧ c.val ≤ a.val ∧ a.val < c.val + 128) ∨
    (c = bwv SCb ∧ SCb ≤ a.val ∧ a.val < SCb + 16384) := by
  change w1KA kb ib nc now sl _ = _ at hk
  rcases w1Sc P hc with ⟨hI, _⟩ | ⟨rfl, _⟩
  · obtain ⟨j, hj, rfl⟩ := bootC_of hL hI
    rw [w1IdleHeapA P hL hj] at hk
    cases hk
    exact Or.inl ⟨j, hj, rfl, ha.1, ha.2⟩
  · rw [show scNameA (w1MA ib nc) (bwv SCb) = specPtr (bwv SCb) from w1Ren_SC hL P, w1KA_sc] at hk
    cases hk
    unfold ScObjA at ha
    rw [vSC] at ha
    exact Or.inr ⟨rfl, ha.1, ha.2⟩

private theorem w1BootScPlacedA (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
    (hnn : fl4A64Platform.numNodes ≤ nc) :
    ScPlacedA (w1ZA kb ib nc).th kb (w1ZA kb ib nc).C (w1MA ib nc) (w1SA kb ib nc now sl) := by
  have old := boot_scPlacedA (now := now) hL hK
  have ibR := P.ibR
  have kbR := P.kbR
  constructor
  · intro c hc d hd e
    rcases w1Sc P hc with ⟨hc0, _⟩ | ⟨rfl, _⟩ <;>
      rcases w1Sc P hd with ⟨hd0, _⟩ | ⟨rfl, _⟩
    · rw [← bootCA_eq hL] at hc0 hd0
      exact old.inj c hc0 d hd0 e
    · obtain ⟨j, hj, rfl⟩ := bootC_of hL hc0
      exact (rootScNameNeIdleA P hL hnn hj e).elim
    · obtain ⟨j, hj, rfl⟩ := bootC_of hL hd0
      exact (rootScNameNeIdleA P hL hnn hj e.symm).elim
    · rfl
  · intro c hc d hd hdif x n y k hx hy a ha hb
    obtain ⟨i, hi, rfl, lo, up⟩ | ⟨rfl, lo, up⟩ := w1BootScRangeA P hL hc hx ha
    all_goals obtain ⟨j, hj, rfl, lo', up'⟩ | ⟨rfl, lo', up'⟩ := w1BootScRangeA P hL hd hy hb
    · rw [idleSA_val hL hi] at lo up
      rw [idleSA_val hL hj] at lo' up'
      have ne : i ≠ j := fun eq => hdif (by rw [eq])
      omega
    · rw [idleSA_val hL hi] at lo up
      omega
    · rw [idleSA_val hL hj] at lo' up'
      omega
    · exact hdif rfl
  · intro c hc x n hk a ha
    obtain ⟨i, hi, rfl, lo, up⟩ | ⟨rfl, lo, up⟩ := w1BootScRangeA P hL hc hk ha
    · have ha0 : ScObjA (idleSA ib i) 0 a := ⟨lo, up⟩
      obtain ⟨hOld, hKsb⟩ := old.out _ ⟨i, hi, rfl⟩ _ _ (bootIdleHeapA hL hi) a ha0
      rw [idleSA_val hL hi] at lo up
      refine ⟨?_, hKsb⟩
      intro p k hp
      rcases w1ThA_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact Or.inl (by rw [vRR]; omega)
      · exact Or.inl (by rw [vRT]; omega)
      · exact hOld p k h
    · refine ⟨?_, Or.inr (by unfold ksSizeA; omega)⟩
      intro p k hp
      rcases w1ThA_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · right
        rw [vRR]
        change RRb + 262144 ≤ _
        omega
      · right
        rw [vRT]
        change RTb + 4096 ≤ _
        omega
      · right
        rcases bootTh_loc hL hK h with ⟨j, hj, _, hv, _, hs⟩ | ⟨_, q, hq, hv, _, hs⟩
        · rw [hv, hs]; omega
        · rw [hv, hs]; omega

private theorem w1BootScCaseA {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : w1KA kb ib nc now sl p = some (.schedContext x n)) :
    (p = specPtr (bwv SCb) ∧ x = rootScA now sl ∧ n = 7) ∨
    bootKA kb ib nc p = some (.schedContext x n) := by
  unfold w1KA at hk
  split_ifs at hk with _ _ he _ _ _
  · cases hk
  · cases hk
  · cases hk
    refine Or.inl ⟨?_, rfl, rfl⟩
    rw [← specPtr_fl4Ptr p]
    exact congrArg specPtr (UScalar.eq_of_val_eq (he.trans vSC.symm))
  · cases hk
  · cases hk
  · cases hk
  · exact Or.inr hk

private theorem idleNotInClassA (p : ObjRef) :
    ¬ inClassRSc (idleTcbA p).tcbState (idleTcbA p).tcbFault := by
  simp [inClassRSc, idleTcbA, runnable]

private theorem w0RefillReadyA (hL : BootLayA ib nc) :
    RdA (w0SchedStateA kb ib nc now mt) := by
  intro u x hx hrun
  have ho := bootRefillTcbA.1 hx
  change bootKA kb ib nc u = _ at ho
  rcases bootKA_cases hL ho with ⟨_, _, _, p, he⟩ | ⟨_, he⟩ | he
  · cases he
    exact (idleNotInClassA p hrun).elim
  · cases he
  · cases he

private theorem w1RootRefillReadyA (hsl : MIN_BUDGET ≤ sl.bv) :
    releasedSc (w1SchedStateA kb ib nc now mt sl) (rootScA now sl) := by
  constructor
  · change decide (now.bv + 0 ≤ now.bv) = true
    simp
  · change refillSufficient 0 ⟨now.bv, sl.bv⟩ = true
    simp [refillSufficient, refillCapacity, hsl]

private theorem w1RefillReadyA (hL : BootLayA ib nc) (hsl : MIN_BUDGET ≤ sl.bv) :
    RdA (w1SchedStateA kb ib nc now mt sl) := by
  intro u x hx hr x' p y n hx' hp hy _ _
  have ho := bootRefillTcbA.1 hx
  change w1KA kb ib nc now sl u = _ at ho
  rcases w1KA_cases hL ho with he | he | he | he | ⟨_, he⟩ | he | ⟨_, ⟨_, _, _, q, he⟩ | ⟨_, he⟩ | he⟩
  all_goals try (cases he; done)
  · cases he
    rw [hx] at hx'
    cases hx'
    have eh : some (specPtr (bwv SCb)) = some p := hp
    cases eh
    have ho : (w1SA kb ib nc now sl).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 7) := w1KA_sc
    have hnew := bootRefillScA (now := now) (mt := mt) (root := some (specPtr (bwv SCb))) ho
    rw [bootScReplaceA, if_pos rfl] at hnew
    unfold w1SchedStateA at hy
    rw [hnew] at hy
    cases hy
    exact w1RootRefillReadyA hsl
  · cases he
    exact (idleNotInClassA q hr).elim

/-- The constant SC-to-core map for the boot idle area. -/
def bootSchedScCoreA (ib sc : U64) : U64 := bwv ((sc.val - ib.val) / 8192)

/-- The w1 root scheduling context is on core zero. -/
def w1SchedScCoreA (ib sc : U64) : U64 :=
  if sc = bwv SCb then 0#u64 else bootSchedScCoreA ib sc

private theorem idleBootScCoreA (P : BootLay kb ib nc) (hL : BootLayA ib nc) {j : Nat} (hj : j < nc) :
    bL.mem (bootS kb ib nc r now mt) (scCoreA (idleSA ib j)) = bootSchedScCoreA ib (idleSA ib j) := by
  have mid : idleSA ib j = bwv (ib.val + j * 8192 + 4096) := by
    apply UScalar.eq_of_val_eq
    rw [idleSA_val hL hj, idS_v P hj]
    omega
  calc
    _ = bwv j := by rw [mid]; exact scCore_v P hj
    _ = bootSchedScCoreA ib (idleSA ib j) := by
      unfold bootSchedScCoreA
      rw [idleSA_val hL hj]
      exact congrArg bwv (by omega)

/-- The w0 scheduler relation and SC heap coverage, with S3's boot refills. -/
theorem w0_schedWitnessA (P : BootLay kb ib nc)
    (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576)
    (hnc : nc ≤ fl4A64Platform.numNodes) :
    SchedSRA bst (bootZA kb ib nc) (bootMA ib nc) (bootSchedScCoreA ib)
      (bootS kb ib nc r now mt) (w0SchedStateA kb ib nc now mt) ∧
    ScCovA (bootZA kb ib nc).C (bootMA ib nc) (w0SchedStateA kb ib nc now mt) := by
  have hL := bootLayA_of P hsc
  have hK := bootKsA_of P hsk
  have J := (jbootA_w0 (r := r) (now := now) (mt := mt) (a := ()) (fun _ _ => True) P hsc hsk trivial).1.1
  have hCore : SchedCoreA bst (bootZA kb ib nc).T (bootZA kb ib nc).Cs (bootS kb ib nc r now mt)
      (bootZA kb ib nc).Q (bootZA kb ib nc).R := by
    change SchedCoreA bst (bootTA ib nc) (bootCs nc) (bootS kb ib nc r now mt) (fun _ _ => []) (fun _ => [])
    rw [bootTA_eq (kb := kb) hL]
    exact (boot_sqi P).toCoreA
  have inv : ScInvA (bootMA ib nc) (w0SchedStateA kb ib nc now mt) := by
    apply bootRefillInvA (boot_scInvA hL hnc) rfl
    · intro p x n h
      exact (bootKA_scA hnc h).1
    · intro p x n h _
      exact (bootKA_scA hnc h).2.2
  refine ⟨⟨⟨bootRefillSchedA (Z := bootZA kb ib nc) (Sched.SchedRelA.noSt J.sch), bootRefillRestA J.rest, w0_scStateRelA P hL,
    bootRefillPlaceA (boot_scPlacedA hL hK), J.thT, J.place, J.csN, J.ksFit, J.curT _ J.sch.cpuCs,
    hCore, Fl4ProofsA64.P2.BootVt.b0_aff P, ⟨?_, ?_⟩, ?_, J.cscC _ J.sch.cpuCs, inv, ?_⟩,
    w0RefillReadyA hL⟩, w0_scCovA hL⟩
  · intro d p t ht; cases ht
  · intro t ht; cases ht
  · intro u hu; cases hu
  · rintro _ ⟨j, hj, rfl⟩
    exact idleBootScCoreA P hL hj

/-- The w1 scheduler relation and SC heap coverage, with S3's boot refills. -/
theorem w1_schedWitnessA (P : BootLay1 kb ib nc)
    (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576)
    (hnc : nc ≤ fl4A64Platform.numNodes) (hnn : fl4A64Platform.numNodes ≤ nc)
    (hsl : MIN_BUDGET ≤ sl.bv) :
    SchedSRA bst (w1ZA kb ib nc) (w1MA ib nc) (w1SchedScCoreA ib)
      (w1S kb ib nc r now mt sl uw) (w1SchedStateA kb ib nc now mt sl) ∧
    ScCovA (w1ZA kb ib nc).C (w1MA ib nc) (w1SchedStateA kb ib nc now mt sl) := by
  have hL := bootLayA_of P.w0 hsc
  have hK := bootKsA_of P.w0 hsk
  have W := bootWordsA_w0 (r := r) (now := now) (mt := mt) P.w0 hsc hsk
  have J := w1_jAtZA (uw := uw) (sl := sl) hL hK P W (a := ()) (fun _ _ => True) trivial
  have hCore : SchedCoreA bst (w1ZA kb ib nc).T (w1ZA kb ib nc).Cs (w1S kb ib nc r now mt sl uw)
      (w1ZA kb ib nc).Q (w1ZA kb ib nc).R := (w1_sqi P).toCoreA
  have hOn : bL.mem (w1S kb ib nc r now mt sl uw) (affA (bL.curW (w1S kb ib nc r now mt sl uw))) = 0#u64 := by
    rw [cur1 P]
    exact (w1_tI P (cur_mem P.w0) (K := 3520#u64) (by decide) (fun _ => by decide)).trans
      (Fl4ProofsA64.P2.BootVt.b0_aff P.w0)
  have inv : ScInvA (w1MA ib nc) (w1SchedStateA kb ib nc now mt sl) := by
    apply bootRefillInvA (w1_scInvA hL P hnc hnn hsl) rfl
    · intro p x n hk
      rcases w1BootScCaseA hk with ⟨_, rfl, _⟩ | he
      · rfl
      · exact (bootKA_scA hnc he).1
    · intro p x n hk hn
      rcases w1BootScCaseA hk with ⟨rfl, _, _⟩ | he
      · exact (hn rfl).elim
      · exact (bootKA_scA hnc he).2.2
  refine ⟨⟨⟨bootRefillSchedA (Z := w1ZA kb ib nc) (Sched.SchedRelA.noSt J.sch), bootRefillRestA J.rest, w1_scStateRelA P hL hnn,
    bootRefillPlaceA (w1BootScPlacedA P hL hK hnn), J.thT, J.place, J.csN, J.ksFit,
    J.curT _ J.sch.cpuCs, hCore, hOn, ⟨?_, ?_⟩, ?_, J.cscC _ J.sch.cpuCs, inv, ?_⟩,
    w1RefillReadyA hL hsl⟩, w1_scCovA hL P⟩
  · intro d p t ht; cases ht
  · intro t ht; cases ht
  · intro u hu
    change SchedulerAction.switchThread (specPtr (bwv RTb)) = _ at hu
    have he : u = bwv RTb := specPtr_inj (SchedulerAction.switchThread.inj hu).symm
    subst u
    refine ⟨w1_rtT, ?_⟩
    exact (w1_tR P (K := 3520#u64) (by decide)).trans (by rfl)
  · intro c hc
    rcases w1Sc P hc with ⟨hI, _⟩ | ⟨rfl, _⟩
    · obtain ⟨j, hj, rfl⟩ := bootC_of hL hI
      have hne : idleSA ib j ≠ bwv SCb := by
        intro e
        have h := congrArg UScalar.val e
        rw [idleSA_val hL hj, vSC] at h
        have := P.ibR
        omega
      rw [w1SchedScCoreA, if_neg hne]
      have hw : bL.mem (w1S kb ib nc r now mt sl uw) (scCoreA (idleSA ib j)) =
          bL.mem (bootS kb ib nc r now mt) (scCoreA (idleSA ib j)) :=
        w1_sI P hI (K := layout.sc.CORE) (by simp [layout.sc.CORE])
      exact hw.trans (idleBootScCoreA P.w0 hL hj)
    · rw [w1SchedScCoreA, if_pos rfl]
      have hw : bL.mem (w1S kb ib nc r now mt sl uw) (scCoreA (bwv SCb)) =
          rscW now sl layout.sc.CORE.val := w1_sR P (K := layout.sc.CORE) (by simp [layout.sc.CORE])
      exact hw.trans (by simp [rscW, layout.sc.CORE])

end BootWitness

end
end Fl4ProofsA64.P3.Endp
