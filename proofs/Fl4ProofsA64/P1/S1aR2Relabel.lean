/-
P1 (aarch64, A64-S1A gen 41): R2 relabelled on its unreachable tables, giving the Assign root's descriptor facts
(Architect ruling D3, form C).

R2 types only reachable tables, so its level witness on unreachable kernel tables and on the private level-1 tables
of unmapped HighVSpace roots is free. `relLv` keeps `Lv` on every reachable table and sets the column's `KLv` on the
kernel tables and `1` on those private tables (`Priv`), which join the table set. `S1aR2.relabel`: R2 holds at
`(Tb ∪ Priv, relLv)`. `S1aR2.assignDescK`: there, every unmapped HighVSpace root has `S1aAssignDesc`.

Named premises: none. New definitions and theorems only.
-/
import Fl4ProofsA64.P1.S1aR2KtLevel

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S}

variable (st) in
/-- The private level-1 tables of the unmapped HighVSpace caps. -/
def Priv (OS : Set U64) (s : S) : Set U64 :=
  {q | ∃ y ∈ OS, ∃ r a, capA st s y = .HighVSpace r false a ∧ q = wa r 4096#u64}

open Classical in
variable (st) in
/-- **The relabelled level** (module docstring). -/
noncomputable def relLv (OS Pp Kt : Set U64) (Lv KLv : U64 → Nat) (s : S) (t : U64) : Nat :=
  if VsReach st (PoolSet st Pp s) ∅ Lv s t then Lv t else if t ∈ Kt then KLv t
  else if t ∈ Priv st OS s then 1 else Lv t

theorem relLv_reach {t : U64} (h : VsReach st (PoolSet st Pp s) ∅ Lv s t) :
    relLv st OS Pp Kt Lv KLv s t = Lv t := by
  unfold relLv; rw [if_pos h]

theorem relLv_iff {t : U64} :
    VsReach st (PoolSet st Pp s) ∅ (relLv st OS Pp Kt Lv KLv s) s t ↔ VsReach st (PoolSet st Pp s) ∅ Lv s t :=
  VsReach.congrWords (q := s) (fun _ _ _ _ _ => rfl) (fun _ hp => ⟨relLv_reach hp, fun _ _ _ => rfl⟩)

section
variable (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (K : S1aHiK st OS Kt KLv s)
include R K

theorem relLv_kt {t : U64} (ht : t ∈ Kt) : relLv st OS Pp Kt Lv KLv s t = KLv t := by
  unfold relLv
  by_cases h : VsReach st (PoolSet st Pp s) ∅ Lv s t
  · rw [if_pos h]; exact R.ktLevel K h ht
  · rw [if_neg h, if_pos ht]

include heap in
theorem relLv_root {r : U64} (hr : r ∈ Hr) : relLv st OS Pp Kt Lv KLv s r = 0 := by
  have zero := R.place.high.lv r hr
  have hr' : r ∈ HvRt st OS s := R.highRoots ▸ hr
  obtain ⟨y, hy, m, a, cap⟩ := hr'
  unfold relLv
  by_cases h : VsReach st (PoolSet st Pp s) ∅ Lv s r
  · rw [if_pos h]; exact zero
  · rw [if_neg h]
    have nk : r ∉ Kt := fun hk => R.core.lookup.kt _ hk y hy (Or.inr (Or.inr (Or.inl ⟨m, a, cap⟩)))
    have np : r ∉ Priv st OS s := by
      rintro ⟨y', hy', r', a', cap', rfl⟩
      exact second_not_hv heap (R.highObjects y' hy' r' false a' cap') (R.highObjects y hy _ m a cap) rfl
    rw [if_neg nk, if_neg np]; exact zero

include heap in
theorem relLv_priv {y r a : U64} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace r false a) :
    relLv st OS Pp Kt Lv KLv s (wa r 4096#u64) = 1 := by
  unfold relLv
  have nr := R.unmappedPrivateUnreached heap hy cap
  have nk : wa r 4096#u64 ∉ Kt := fun hk =>
    R.core.lookup.kt _ hk y hy (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, false, a, cap, rfl⟩))))
  rw [if_neg nr, if_neg nk, if_pos ⟨y, hy, r, a, cap, rfl⟩]

end

private theorem val4096 {r : U64} (f : r.val + 8192 ≤ 2 ^ 64) : (wa r 4096#u64).val = r.val + 4096 := by
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  rw [wadd_val (by rw [h4]; omega), h4]

private theorem hvAl (heap : HeapOK H) {r : U64} (h : H r = some (.other 13)) :
    r.val % 8192 = 0 ∧ r.val + 8192 ≤ 2 ^ 64 := by
  have a := heap.align r _ h
  have f := heap.fits r _ h
  simp only [HKind.bits] at a f
  norm_num at a f
  exact ⟨a, by omega⟩

/-- A private-table word is no header `+ 4088` word. -/
theorem priv_ne_hdr (heap : HeapOK H) {r R o : U64} (hr : H r = some (.other 13)) (hR : H R = some (.other 13))
    (ho : o.val < 4096) : wa (wa r 4096#u64) o ≠ wa R 4088#u64 := by
  intro e
  obtain ⟨ar, fr⟩ := hvAl heap hr
  obtain ⟨aR, fR⟩ := hvAl heap hR
  have h88 : (4088#u64 : U64).val = 4088 := by simp
  have v := congrArg UScalar.val e
  rw [wadd_val (by rw [val4096 fr]; omega), val4096 fr, wadd_val (by rw [h88]; omega), h88] at v
  by_cases same : r = R
  · subst same; omega
  · have d := heap.disj r _ R _ hr hR same
    simp only [HKind.bits] at d
    norm_num at d
    omega

/-- **R2 at the relabelled witnesses.** -/
theorem S1aR2.relabel (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (K : S1aHiK st OS Kt KLv s) :
    S1aR2 st H OS Pt Pp (Tb ∪ Priv st OS s) Hr Te Kt (relLv st OS Pp Kt Lv KLv s) Re bits n s := by
  have iff : ∀ t, VsReach st (PoolSet st Pp s) ∅ (relLv st OS Pp Kt Lv KLv s) s t ↔
      VsReach st (PoolSet st Pp s) ∅ Lv s t := fun _ => relLv_iff
  have mem : ∀ t, VsReach st (PoolSet st Pp s) ∅ Lv s t → t ∈ Tb := fun _ h => R.core.stage1.reachableMember h
  have privPt : Priv st OS s ⊆ Pt := by
    rintro q ⟨y, hy, r, a, cap, rfl⟩
    have hr : r ∈ Hr := by rw [R.highRoots]; exact ⟨y, hy, false, a, cap⟩
    exact R.highFootprint ⟨r, hr, Or.inr ⟨rfl, rfl⟩⟩
  have nm : ∀ ptr b, VsNm st (PoolSet st Pp s) ∅ (relLv st OS Pp Kt Lv KLv s) s ptr b →
      VsNm st (PoolSet st Pp s) ∅ Lv s ptr b := by
    rintro ptr b ⟨p, o, reach, lv, rest⟩
    have r' := (iff p).1 reach
    exact ⟨p, o, r', by rw [← relLv_reach r']; exact lv, rest⟩
  have lookup : VsLk st H OS Pp (Tb ∪ Priv st OS s) Te Kt (relLv st OS Pp Kt Lv KLv s) Re bits s :=
    { R.core.lookup with
      bk1 := fun t reach _ nk => R.core.lookup.bk1 t ((iff t).1 reach) (mem t ((iff t).1 reach)) nk
      vh := ⟨R.core.lookup.vh.1,
        fun t reach _ nk => R.core.lookup.vh.2.1 t ((iff t).1 reach) (mem t ((iff t).1 reach)) nk,
        R.core.lookup.vh.2.2⟩ }
  have walk : PtFndAll st OS Pp (relLv st OS Pp Kt Lv KLv s) Re bits n s := by
    intro y hy p asid va cap
    have f := R.core.walk y hy p asid va cap
    exact ⟨f.root, f.s2, fun b h => f.s1 b (nm p b h)⟩
  have stage1 : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (Tb ∪ Priv st OS s) (relLv st OS Pp Kt Lv KLv s) s := by
    refine ⟨R.core.stage1.tbl, fun p hp o ho al nz => ?_, fun p _ reach lv o ho al edge => ?_⟩
    · obtain ⟨a0, a2⟩ := R.core.stage1.pool p hp o ho al nz
      refine ⟨fun t0 => ?_, fun t2 => ?_⟩
      · obtain ⟨m, l⟩ := a0 t0
        exact ⟨Or.inl m, by rw [relLv_reach (.root0 hp ho al nz t0)]; exact l⟩
      · obtain ⟨m, l⟩ := a2 t2
        exact ⟨Or.inl m, by rw [relLv_reach (.root2 hp ho al t2)]; exact l⟩
    · have r' := (iff p).1 reach
      have e := relLv_reach (OS := OS) (Kt := Kt) (KLv := KLv) r'
      rw [e] at lv ⊢
      obtain ⟨m, l⟩ := R.core.stage1.desc p (mem p r') r' lv o ho al edge
      exact ⟨Or.inl m, by rw [relLv_reach (.step r' lv ho al edge)]; exact l⟩
  have high : HrOK (L.ksb s) (PoolSet st Pp s) (Tb ∪ Priv st OS s) (relLv st OS Pp Kt Lv KLv s) Hr := by
    refine ⟨fun r hr => Or.inl (R.place.high.sub hr), fun r hr => relLv_root R heap K hr,
      fun t ht o ho al r hr e => ?_, R.place.high.pp, R.place.high.asw⟩
    rcases ht with ht | ⟨y, hy, r0, a, cap, rfl⟩
    · exact R.place.high.tb t ht o ho al r hr e
    · have hr' : r ∈ HvRt st OS s := R.highRoots ▸ hr
      obtain ⟨y', hy', m', a', cap'⟩ := hr'
      exact (priv_ne_hdr heap (R.highObjects y hy r0 false a cap) (R.highObjects y' hy' r m' a' cap') ho e).elim
  have paths : S1aPathBacking st H OS Pp (Tb ∪ Priv st OS s) Te (relLv st OS Pp Kt Lv KLv s) Re bits n s := by
    refine ⟨fun tag asid shift vaBase t p => ?_, R.paths.children, R.paths.leaves⟩
    have old := R.paths.tables tag asid shift vaBase t p
    by_cases stage : tag = 1#u64
    · rw [if_pos stage] at old ⊢; exact old
    · rw [if_neg stage] at old ⊢
      have reach := p.toStage1 stage
        (fun k b t' q => by
          have g := R.paths.tables tag asid k b t' q
          rw [if_neg stage] at g
          exact g.2)
        (fun a raw entry kind => by
          obtain ⟨x, hx, cap⟩ := R.highOf entry kind
          exact R.place.high.lv _ (by rw [R.highRoots]; exact ⟨x, hx, true, a, cap⟩))
      rw [relLv_reach reach]
      exact ⟨Or.inl old.1, old.2⟩
  exact {
    core := { R.core with lookup := lookup, walk := walk, stage1 := stage1 }
    place := ⟨R.place.pools, Set.union_subset R.place.tables privPt, R.place.granules, high, R.place.stage2⟩
    poolCaps := R.poolCaps
    capRefs := R.capRefs
    paths := paths
    pageTables := R.pageTables
    footprint := R.footprint
    pageObjects := R.pageObjects
    nativeRoots := R.nativeRoots
    eptRoots := R.eptRoots
    highObjects := R.highObjects
    highHeaders := R.highHeaders
    highLink := R.highLink
    highRoots := R.highRoots
    highFootprint := R.highFootprint
    kernelTables := ⟨fun t ht => Or.inl (R.kernelTables.1 ht), R.kernelTables.2⟩
    kernelClosed := fun t ht lv o ho al edge => by
      rw [relLv_kt R K ht] at lv
      exact (K.kt t ht lv o ho al edge).1
    rootSlots := R.rootSlots }

/-- **The Assign root's descriptor facts at the relabelled witnesses.** -/
theorem S1aR2.assignDescK (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (K : S1aHiK st OS Kt KLv s) :
    ∀ y ∈ OS, ∀ r a, capA st s y = .HighVSpace r false a →
      S1aAssignDesc st (Tb ∪ Priv st OS s) Kt (relLv st OS Pp Kt Lv KLv s) s r := by
  intro y hy r a cap p which _ lv o ho al edge
  have hr : r ∈ Hr := by rw [R.highRoots]; exact ⟨y, hy, false, a, cap⟩
  rcases which with rfl | rfl | hk
  · rw [relLv_root R heap K hr]
    by_cases off : o.val < 4088
    · obtain ⟨ck, cl⟩ := K.hdr y hy p false a cap o off al edge
      unfold kChild at ck cl
      exact ⟨Or.inl (R.kernelTables.1 ck), by rw [relLv_kt R K ck, cl]⟩
    · have last : o = 4088#u64 := UScalar.eq_of_val_eq (by change o.val = 4088; omega)
      subst last
      rw [R.highLink p hr]
      exact ⟨Or.inr ⟨y, hy, p, a, cap, rfl⟩, by rw [relLv_priv R heap K hy cap]⟩
  · have z := R.capRefs.highEmpty y hy r a cap o ho al
    rw [z] at edge
    exact absurd edge (by decide)
  · rw [relLv_kt R K hk] at lv ⊢
    obtain ⟨ck, cl⟩ := K.kt p hk lv o ho al edge
    unfold kChild at ck cl
    exact ⟨Or.inl (R.kernelTables.1 ck), by rw [relLv_kt R K ck, cl]⟩

end Fl4ProofsA64.P1.W7.R.ST
