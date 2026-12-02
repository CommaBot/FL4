/-
P1 (aarch64): relate raw VSpace reachability to the executable root domains.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Contract
import Fl4ProofsA64.P1.S1aR2Shrink

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}

/-- A walk is at its initial table or lies in a previously admitted descriptor interval. -/
theorem S1aPath.geometry {tag asid t : U64} {sh va : Nat}
    (h : S1aPath st Pp n s tag asid sh va t) :
    (sh = 12 ∨ sh = 21 ∨ sh = 30 ∨ sh = 39) ∧
      (sh = s1aTopShift tag n ∧ va = (if tag = 2#u64 then 2 ^ 64 - 2 ^ 39 else 0) ∨
        sh < s1aTopShift tag n ∧ s1aUserRange tag n va (2 ^ (sh + 9))) := by
  induction h with
  | native => exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl ⟨rfl, rfl⟩⟩
  | high => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩⟩
  | stage2 =>
    refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [s1aTopShift, show (1#u64 : U64) ≠ 0#u64 by decide,
      show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
    split <;> simp_all
  | @child tag asid t o sh va p deeper width aligned window edge ih =>
    have parent : sh ≤ s1aTopShift tag n := ih.2.elim (fun h => h.1.le) (fun h => h.1.le)
    exact ⟨by rcases ih.1 with e | e | e | e <;> omega,
      Or.inr ⟨by omega, by simpa only [Nat.sub_add_cancel (by omega : 9 ≤ sh)] using window⟩⟩

private theorem rangeOfSubinterval {tag : U64} {b v span len : Nat}
    (h : s1aUserRange tag n b span) (lo : b ≤ v) (hi : v + len ≤ b + span) :
    s1aUserRange tag n v len := by
  unfold s1aUserRange at h ⊢
  by_cases hn : tag = 0#u64
  · simp only [hn, ite_true] at h ⊢
    omega
  · rw [if_neg hn] at h ⊢
    by_cases hh : tag = 2#u64
    · rw [if_pos hh] at h ⊢
      exact ⟨by omega, by omega⟩
    · rw [if_neg hh] at h ⊢
      omega

private theorem subintervalBound {base sh i count : Nat} (hi : i < count) :
    base + i * 2 ^ sh + 2 ^ sh ≤ base + count * 2 ^ sh := by
  have scaled := Nat.mul_le_mul_right (2 ^ sh) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at scaled
  omega

private theorem stage2TopLe (n : U64) : s1aTopShift 1#u64 n ≤ s1aIpaWidth n := by
  unfold s1aTopShift s1aIpaWidth
  simp only [show (1#u64 : U64) ≠ 0#u64 by decide, show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
  split <;> simp_all
  split <;> decide

private theorem widthChild {tag : U64} {sh : Nat} (h : sh < s1aTopShift tag n) :
    s1aTableWidth tag n sh = 4096 := by
  simp [s1aTableWidth, Nat.ne_of_lt h]

/-- A valid word inside a walk table has a complete user-range interval. At the private
HighVSpace L1, the explicit interval bounds identify the window entries. -/
theorem S1aPath.slotRange {tag asid t : U64} {sh va : Nat} {o : U64}
    (h : S1aPath st Pp n s tag asid sh va t) (width : o.val < s1aTableWidth tag n sh)
    (high : tag = 2#u64 → sh = s1aTopShift tag n → 384 * 8 ≤ o.val ∧ o.val < 496 * 8) :
    s1aUserRange tag n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  rcases h.geometry.2 with ⟨eq, base⟩ | ⟨lt, full⟩
  · cases h with
    | native =>
      change o.val < 2048 at width
      have w := subintervalBound (base := 0) (sh := 39) (show o.val / 8 < 256 by omega)
      simpa [s1aUserRange, P0.Consts.fl4_abi.consts.USER_TOP.val_eq] using w
    | high =>
      have win := high rfl rfl
      simp only [s1aUserRange, show (2#u64 : U64) ≠ 0#u64 by decide, ite_false, ite_true,
        P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq, P0.Consts.fl4_abi.consts.HIGH_VSPACE_TOP.val_eq]
      norm_num at win ⊢
      omega
    | stage2 =>
      let top := s1aTopShift 1#u64 n
      have hw : o.val < 8 * 2 ^ (s1aIpaWidth n - top) := by
        simpa [s1aTableWidth, top] using width
      have idx : o.val / 8 < 2 ^ (s1aIpaWidth n - top) := by omega
      have w := subintervalBound (base := 0) (sh := top) idx
      rw [← pow_add, Nat.sub_add_cancel (stage2TopLe n)] at w
      simpa [s1aUserRange, top] using w
    | child parent deep _ _ _ _ =>
      have hp := parent.geometry.2
      have htop := hp.elim (fun z => z.1.le) (fun z => z.1.le)
      omega
  · rw [widthChild lt] at width
    have w := subintervalBound (base := va) (sh := sh) (show o.val / 8 < 512 by omega)
    have span : 512 * 2 ^ sh = 2 ^ (sh + 9) := by rw [pow_add, Nat.mul_comm]; rfl
    rw [span] at w
    exact rangeOfSubinterval full (Nat.le_add_right _ _) w

/-- The exact path and heap facts used to reconstruct executable walks.
All fields are projections of R2 other than its executable walk conclusion. -/
structure S1aRouteFacts (st : machine.Store S) [L : LawfulStore st]
    (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits s
  root : RootAgreement st OS Pp s
  heap : TeH H Te Re bits n
  paths : S1aPathBacking st H OS Pp Tb Te Lv Re bits n s
  capRefs : S1aTableCaps st OS s
  rootSlots : S1aRootSlots st OS Kt n s
  highRoots : Hr = HvRt st OS s
  highLink : ∀ p ∈ Hr,
    wa (L.mem s (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64
  highObjects : HvObjects st H OS s
  eptRoots : EptPlaced st H OS Pt s
  pageObjects : PtObjects st H OS s
  kernelClosed : ∀ t ∈ Kt, Lv t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
    (L.mem s (wa t o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt

/-- The common R2 record supplies all the structural facts for its walks. -/
theorem S1aR2.routeFacts (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s :=
  ⟨h.core.lookup, h.core.root, h.core.heap, h.paths, h.capRefs, h.rootSlots, h.highRoots, h.highLink,
    h.highObjects, h.eptRoots, h.pageObjects, h.kernelClosed⟩

private theorem S1aRouteFacts.nativeCap (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {asid raw : U64} (entry : ActiveAsidRoot st Pp s asid raw)
    (tag : raw &&& 3#u64 = 0#u64) :
    ∃ x ∈ OS, capA st s x = .Pml4 raw true asid := by
  obtain ⟨x, hx, cap⟩ := h.root.backed asid raw entry
  rw [tag, and_not_of raw 3#u64 tag] at cap
  rcases cap with ⟨_, h⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · exact ⟨x, hx, h⟩
  · cases bad
  · cases bad

private theorem S1aRouteFacts.highCap (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {asid raw : U64} (entry : ActiveAsidRoot st Pp s asid raw)
    (tag : raw &&& 3#u64 = 2#u64) :
    ∃ x ∈ OS, capA st s x = .HighVSpace (raw &&& ~~~3#u64) true asid := by
  obtain ⟨x, hx, cap⟩ := h.root.backed asid raw entry
  rw [tag] at cap
  rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, h⟩
  · cases bad
  · cases bad
  · exact ⟨x, hx, h⟩

private theorem S1aRouteFacts.stage2Cap (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {asid raw : U64} (entry : ActiveAsidRoot st Pp s asid raw)
    (tag : raw &&& 3#u64 = 1#u64) :
    ∃ x ∈ OS, ∃ v, capA st s x = .Ept (raw &&& ~~~3#u64) 0#u64 true asid v := by
  obtain ⟨x, hx, cap⟩ := h.root.backed asid raw entry
  rw [tag] at cap
  rcases cap with ⟨bad, _⟩ | ⟨_, v, h⟩ | ⟨bad, _⟩
  · cases bad
  · exact ⟨x, hx, v, h⟩
  · cases bad

/-- Physical storage of a walk table, including the unused root words.
A Stage-2 root occupies two granules for every configured IPA width. -/
def s1aTableStorage (tag n : U64) (level : Nat) : Nat :=
  if tag = 1#u64 ∧ level = s1aTopShift tag n then 8192 else 4096

/-- An executable slot fits inside the physical table allocation. -/
theorem s1aTableWidth.leStorage (tag n : U64) (level : Nat) :
    s1aTableWidth tag n level ≤ s1aTableStorage tag n level := by
  by_cases top : level = s1aTopShift tag n
  · by_cases stage : tag = 1#u64
    · subst tag level
      simp only [s1aTableStorage, s1aTableWidth, ite_true, and_self, s1aIpaWidth, s1aTopShift,
        show (1#u64 : U64) ≠ 0#u64 by decide, show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
      split
      · decide
      · split <;> decide
    · simp only [s1aTableStorage, s1aTableWidth, top, stage, if_true, if_false, false_and]
      split <;> decide
  · simp only [s1aTableStorage, s1aTableWidth, top, and_false, if_false, le_refl]

/-- An active descriptor belongs to the object named by the corresponding
root cap or PageTable cap. HighVSpace walks use the second granule of the root. -/
theorem S1aR2.pathStorageOwner (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid t o : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (bound : o.val < s1aTableStorage tag n sh) :
    ∃ x ∈ OS, ∃ p delta : U64, ∃ z : Nat,
      H p = some (.other z) ∧ 12 ≤ z ∧ delta.val < 2 ^ z ∧
      wa t o = wa p delta ∧ MapV (capA st s x) p ∧ RngKeyA (capA st s x) ∧ ptrA (capA st s x) = p ∧
      let k := kindA (capA st s x)
      k ∈ ({14, 17, 19, 25} : Set Nat) ∧
      t = (if k = 25 then wa p 4096#u64 else p) ∧
      delta.val = (if k = 25 then 4096 else 0) + o.val ∧
      (k = 14 ↔ sh < s1aTopShift tag n) ∧
      (k ≠ 14 → ∃ raw, ActiveAsidRoot st Pp s asid raw ∧ (raw &&& ~~~3#u64) = p) ∧
      (k = 17 → tag = 0#u64 ∧ sh = 39) ∧
      (k = 19 → tag = 1#u64 ∧ sh = s1aTopShift 1#u64 n) ∧
      (k = 25 → tag = 2#u64 ∧ sh = 30 ∧ base = 2 ^ 64 - 2 ^ 39) := by
  cases path with
  | native active tag =>
    obtain ⟨x, hx, cap⟩ := h.routeFacts.nativeCap active tag
    have named (p a : U64) : RngKeyA (.Pml4 p true a) ∧ ptrA (.Pml4 p true a) = p := by
      have phys := physA_eq (.Pml4 p true a)
      have ptr := ptrA_eq (.Pml4 p true a)
      simp only [objects.cap_is_physical] at phys
      simp only [capability.Cap.ptr] at ptr
      exact ⟨⟨(okinj phys).symm, rfl, rfl⟩, (okinj ptr).symm⟩
    change o.val < 4096 at bound
    refine ⟨x, hx, _, o, 12, (h.nativeRoots x hx _ true _ cap).1, by decide, by omega, rfl, ?_⟩
    rw [cap]
    exact ⟨Or.inr (Or.inl ⟨_, rfl⟩), (named _ _).1, (named _ _).2, by simp [kindA], by simp [kindA], by simp [kindA],
      by simp [kindA, s1aTopShift], (fun _ => ⟨_, active, and_not_of _ _ tag⟩), by simp [kindA], by simp [kindA], by simp [kindA]⟩
  | @high _ raw active tag header =>
    obtain ⟨x, hx, cap⟩ := h.routeFacts.highCap active tag
    let root := raw &&& ~~~3#u64
    have membership : root ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, asid, cap⟩
    have link := h.highLink root membership
    change o.val < 4096 at bound
    let delta := wa 4096#u64 o
    have granule : (4096#u64 : U64).val = 4096 := rfl
    have span : (4096#u64 : U64).val + o.val < 2 ^ 64 := by rw [granule]; omega
    have off : delta.val = 4096 + o.val := (wadd_val span).trans (congrArg (· + o.val) granule)
    refine ⟨x, hx, root, delta, 13, h.highObjects x hx root true asid cap, by decide, by omega, ?_, ?_⟩
    · rw [show _ = wa root 4096#u64 from link]
      exact waddA_assoc root 4096#u64 o span
    · rw [cap]
      exact ⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), RngKeyA.hv _ _ _, ptrA_hv _ _ _, by simp [kindA], by simpa only [kindA, if_pos rfl, ite_true] using link,
        by simpa only [kindA, if_pos rfl, ite_true] using off, by simp [kindA, s1aTopShift], (fun _ => ⟨raw, active, rfl⟩), by simp [kindA], by simp [kindA], by simp [kindA]⟩
  | @stage2 _ raw active tag =>
    obtain ⟨x, hx, va, cap⟩ := h.routeFacts.stage2Cap active tag
    let root := raw &&& ~~~3#u64
    rw [s1aTableStorage, if_pos ⟨rfl, rfl⟩] at bound
    refine ⟨x, hx, root, o, 13, (h.eptRoots x hx root 0#u64 true asid va cap).1, by decide, bound, rfl, ?_⟩
    rw [cap]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))), RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _, by simp [kindA], by rfl, by simp [kindA],
      by simp [kindA], (fun _ => ⟨raw, active, rfl⟩), by simp [kindA], by simp [kindA], by simp [kindA]⟩
  | @child k _ _ _ sh _ parent deep extent al range edge =>
    let next := S1aPath.child parent deep extent al range edge
    have upper := parent.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
    have below : sh - 9 < s1aTopShift tag n := by omega
    obtain ⟨x, hx, va, cap, ref⟩ := h.paths.children _ _ _ _ _ next below
    rw [s1aTableStorage, if_neg (fun e => (Nat.ne_of_lt below) e.2)] at bound
    refine ⟨x, hx, _, o, 12, h.pageObjects x hx _ true _ va cap, by decide, bound, rfl, ?_⟩
    rw [cap]
    exact ⟨Or.inl ⟨_, _, rfl⟩, RngKeyA.pt _ _ _ _, ptrA_pt _ _ _ _, by simp [kindA], by simp [kindA], by simp [kindA],
      by simp [kindA, below], by simp [kindA], by simp [kindA], by simp [kindA], by simp [kindA]⟩

/-- An active descriptor belongs to the object named by the corresponding
root cap or PageTable cap. HighVSpace walks use the second granule of the root. -/
theorem S1aR2.pathStorageWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid t o : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (bound : o.val < s1aTableStorage tag n sh) :
    ∃ x ∈ OS, ∃ p delta : U64, ∃ z : Nat,
      H p = some (.other z) ∧ 12 ≤ z ∧ delta.val < 2 ^ z ∧
      wa t o = wa p delta ∧ MapV (capA st s x) p ∧ RngKeyA (capA st s x) ∧ ptrA (capA st s x) = p ∧
      let k := kindA (capA st s x)
      k ∈ ({14, 17, 19, 25} : Set Nat) ∧
      t = (if k = 25 then wa p 4096#u64 else p) ∧
      delta.val = (if k = 25 then 4096 else 0) + o.val ∧
      (k = 14 ↔ sh < s1aTopShift tag n) ∧
      (k ≠ 14 → ∃ raw, ActiveAsidRoot st Pp s asid raw ∧ (raw &&& ~~~3#u64) = p) := by
  obtain ⟨x, hx, p, delta, z, obj, size, off, word, cap, key, ptr, kind, tab, d, child, root, _⟩ :=
    h.pathStorageOwner path bound
  exact ⟨x, hx, p, delta, z, obj, size, off, word, cap, key, ptr, kind, tab, d, child, root⟩

/-- An active descriptor belongs to the object named by the corresponding
root cap or PageTable cap. HighVSpace walks use the second granule of the root. -/
theorem S1aR2.pathWordObject (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid t o : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (bound : o.val < s1aTableWidth tag n sh) :
    ∃ x ∈ OS, ∃ p delta : U64, ∃ z : Nat,
      H p = some (.other z) ∧ 12 ≤ z ∧ delta.val < 2 ^ z ∧
      wa t o = wa p delta ∧ MapV (capA st s x) p ∧ RngKeyA (capA st s x) ∧ ptrA (capA st s x) = p ∧
      let k := kindA (capA st s x)
      k ∈ ({14, 17, 19, 25} : Set Nat) ∧
      t = (if k = 25 then wa p 4096#u64 else p) ∧
      delta.val = (if k = 25 then 4096 else 0) + o.val ∧
      (k = 14 ↔ sh < s1aTopShift tag n) ∧
      (k ≠ 14 → ∃ raw, ActiveAsidRoot st Pp s asid raw ∧ (raw &&& ~~~3#u64) = p) :=
  h.pathStorageWord path (lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n sh))

/-- A descriptor selected by an active walk cannot share a pool word. -/
theorem S1aR2.pathWordOffPool (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    {tag asid t o pool off : U64} {sh base : Nat} (path : S1aPath st Pp n s tag asid sh base t)
    (bound : o.val < s1aTableWidth tag n sh) (active : pool ∈ PoolSet st Pp s) (below : off.val < 4096) :
    wa t o ≠ wa pool off := by
  obtain ⟨x, hx, p, delta, z, obj, _, deltaBound, address, _, key, ptr, kind, _⟩ := h.pathWordObject path bound
  obtain ⟨_, idxOff, lo, hi, al, lookup, live⟩ := active
  obtain ⟨idx, eq⟩ := atOff_of_off lo hi al
  let index := idx &&& 127#u64
  have iv : index.val = idx.val % 128 := by
    simp only [index, UScalar.val_and, show (127#u64 : U64).val = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have indexBound : index.val < 128 := iv ▸ Nat.mod_lt _ (by decide)
  have same : AtOff index = idxOff := by
    rw [← eq]
    apply UScalar.eq_of_val_eq
    rw [AtOff.val_eq, AtOff.val_eq, Nat.mod_eq_of_lt indexBound, iv]
  rw [← same] at lookup
  obtain ⟨_, _, poolObj, y, hy, capBase, cap, _⟩ := h.poolCaps.present index indexBound pool lookup live
  have apart : p ≠ pool := by
    intro e
    have sameKind := kinds.kind x hx y hy key (by rw [cap]; exact RngKeyA.ap _ _)
      (by rw [ptr, e, cap, ptrA_ap])
    rw [cap] at sameKind
    change kindA (capA st s x) = 21 at sameKind
    rw [sameKind] at kind
    simpa using kind
  rw [address]
  exact tableWordsNe heap obj poolObj apart deltaBound below

private theorem s1aNonzero {w tag : U64} (hne : tag ≠ 0#u64) (h : w &&& 3#u64 = tag) :
    w ≠ 0#u64 := by
  rintro rfl
  exact hne h.symm

private theorem edgeNotZero {w : U64} (e : w &&& 3#u64 = 3#u64) : w ≠ 0#u64 :=
  s1aNonzero (by decide) e

private theorem S1aRouteFacts.highMember (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {x p a : U64} (hx : x ∈ OS) (cap : capA st s x = .HighVSpace p true a) : p ∈ Hr := by
  rw [h.highRoots]
  exact ⟨x, hx, true, a, cap⟩

private theorem S1aRouteFacts.stage1Slot (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid p o : U64} {sh va : Nat} (stage : tag = 0#u64 ∨ tag = 2#u64)
    (path : S1aPath st Pp n s tag asid sh va p) (bound : o.val < 4096) (al : o.val % 8 = 0)
    (edge : L.mem s (wa p o) &&& 3#u64 = 3#u64) :
    o.val < s1aTableWidth tag n sh ∧ s1aUserRange tag n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  have original := path
  cases path with
  | native entry kind =>
    obtain ⟨x, hx, cap⟩ := h.nativeCap entry kind
    have width : o.val < 2048 := by
      by_contra hn
      exact edgeNotZero edge (h.rootSlots.native x hx _ true _ cap o ⟨by omega, bound⟩ al)
    exact ⟨width, original.slotRange width (fun bad _ => by cases bad)⟩
  | high entry kind _ =>
    obtain ⟨x, hx, cap⟩ := h.highCap entry kind
    rw [h.highLink _ (h.highMember hx cap)] at edge
    have window : 384 * 8 ≤ o.val ∧ o.val < 496 * 8 := by
      by_contra hn
      have unused : s1aHighUnused o.val := ⟨bound, by omega⟩
      exact edgeNotZero edge (h.rootSlots.highPrivate x hx _ true _ cap o unused al)
    exact ⟨bound, original.slotRange bound (fun _ _ => window)⟩
  | stage2 =>
    rcases stage with z | z <;> cases z
  | @child _ _ _ _ parentSh _ parent deep _ _ _ _ =>
    have old := parent.geometry.2.elim (fun z => z.1.le) (fun z => z.1.le)
    have inner : parentSh - 9 < s1aTopShift tag n := by omega
    have width : o.val < s1aTableWidth tag n (parentSh - 9) := by rwa [widthChild inner]
    exact ⟨width, original.slotRange width (fun _ equal => (Nat.ne_of_lt inner equal).elim)⟩

private theorem S1aRouteFacts.stage2Slot (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {asid p o : U64} {sh va : Nat}
    (path : S1aPath st Pp n s 1#u64 asid sh va p) (bound : o.val < 2 ^ bits p) (al : o.val % 8 = 0)
    (edge : L.mem s (wa p o) &&& 3#u64 = 3#u64) :
    o.val < s1aTableWidth 1#u64 n sh ∧ s1aUserRange 1#u64 n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  have original := path
  have typed : p ∈ Te := by simpa using (h.paths.tables _ _ _ _ _ path).1
  have heap := (h.heap p typed).1
  have width : o.val < s1aTableWidth 1#u64 n sh := by
    cases path with
    | stage2 entry kind =>
      obtain ⟨x, hx, v, cap⟩ := h.stage2Cap entry kind
      have size : bits _ = 13 := HKind.other.inj (Option.some.inj (heap.symm.trans (h.eptRoots x hx _ _ _ _ _ cap).1))
      rw [size] at bound
      by_contra hn
      exact edgeNotZero edge (h.rootSlots.stage2 x hx _ true _ v cap o ⟨by omega, bound⟩ al)
    | @child _ _ _ _ parentSh _ parent deep _ _ _ _ =>
      have old := parent.geometry.2.elim (fun z => z.1.le) (fun z => z.1.le)
      have inner : parentSh - 9 < s1aTopShift 1#u64 n := by omega
      obtain ⟨x, hx, v, cap, _⟩ := h.paths.children _ _ _ _ _ original inner
      have size := HKind.other.inj (Option.some.inj (heap.symm.trans (h.pageObjects x hx _ true _ v cap)))
      rw [size] at bound
      rw [widthChild inner]
      exact bound
  exact ⟨width, path.slotRange width (fun bad _ => by cases bad)⟩

/-- Raw Stage-1 reachability is a High header, a kernel table, or an exact user walk. -/
theorem S1aRouteFacts.classifyStage1 (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s p) :
    p ∈ Kt ∨
      (∃ raw asid, ActiveAsidRoot st Pp s asid raw ∧ raw &&& 3#u64 = 2#u64 ∧ p = raw &&& ~~~3#u64) ∨
      ∃ tag asid sh va, (tag = 0#u64 ∨ tag = 2#u64) ∧ S1aPath st Pp n s tag asid sh va p := by
  induction reach with
  | hr bad => exact (Set.notMem_empty _ bad).elim
  | root0 hp ho al nz tag =>
    obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al nz
    exact Or.inr (Or.inr ⟨0#u64, asid, 39, 0, Or.inl rfl, .native entry tag⟩)
  | root2 hp ho al tag =>
    obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al (s1aNonzero (by decide) tag)
    exact Or.inr (Or.inl ⟨_, asid, entry, tag, rfl⟩)
  | @step p o _ lv ho al edge ih =>
    rcases ih with kt | ⟨raw, asid, entry, tag, rfl⟩ | ⟨tag, asid, sh, va, stage, walk⟩
    · exact Or.inl (h.kernelClosed p kt lv o ho al edge)
    · obtain ⟨x, hx, cap⟩ := h.highCap entry tag
      by_cases off : o.val < 4088
      · exact Or.inl (h.rootSlots.highCopies x hx _ true asid cap o off al edge)
      · have last : o = 4088#u64 := UScalar.eq_of_val_eq (by
          change o.val = 4088
          omega)
        subst o
        exact Or.inr (Or.inr ⟨2#u64, asid, 30, 2 ^ 64 - 2 ^ 39, Or.inr rfl, .high entry tag edge⟩)
    · have geom := h.paths.tables _ _ _ _ _ walk
      have level : sh + 9 * Lv p = 39 := by
        rcases stage with rfl | rfl <;> exact (show _ ∧ _ from geom).2
      have deep : 12 < sh := by omega
      obtain ⟨width, range⟩ := h.stage1Slot stage walk ho al edge
      exact Or.inr (Or.inr ⟨tag, asid, sh - 9, va + o.val / 8 * 2 ^ sh, stage,
        .child walk deep width al range edge⟩)

/-- Raw Stage-2 reachability follows the exact IPA walk. -/
theorem S1aRouteFacts.classifyStage2 (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s p) :
    ∃ asid sh va, S1aPath st Pp n s 1#u64 asid sh va p := by
  induction reach with
  | root hp ho al tag =>
    obtain ⟨asid, entry⟩ := ActiveAsidRoot.forWord hp ho al (s1aNonzero (by decide) tag)
    exact ⟨asid, _, 0, .stage2 entry tag⟩
  | @step p o _ lv ho al edge ih =>
    obtain ⟨asid, sh, va, walk⟩ := ih
    have geom := h.paths.tables _ _ _ _ _ walk
    have level : sh = 12 + 9 * Re p := (show _ ∧ _ ∧ _ from geom).2.1
    have deep : 12 < sh := by omega
    obtain ⟨width, range⟩ := h.stage2Slot walk ho al edge
    have masks : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
      simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
    rw [masks]
    exact ⟨asid, sh - 9, va + o.val / 8 * 2 ^ sh, .child walk deep width al range edge⟩

/-- A raw Stage-1 edge to a table outside the kernel tree is a live `HighVSpace` header's private
entry or an edge of an executable user path. -/
theorem S1aRouteFacts.classifyEdge1 (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {t p o : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s p) (level : Lv p < 3)
    (width : o.val < 4096) (al : o.val % 8 = 0) (edge : (L.mem s (wa p o) &&& 3#u64) = 3#u64)
    (target : wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE = t) (noKernel : t ∉ Kt) :
    (∃ x ∈ OS, ∃ asid, capA st s x = .HighVSpace p true asid ∧ wa p 4096#u64 = t ∧ o = 4088#u64) ∨
      ∃ tag asid sh va, (tag = 0#u64 ∨ tag = 2#u64) ∧ S1aPath st Pp n s tag asid sh va p ∧
        12 < sh ∧ o.val < s1aTableWidth tag n sh ∧ s1aUserRange tag n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  rcases h.classifyStage1 reach with kernel | ⟨raw, asid, entry, kind, rfl⟩ | ⟨tag, asid, sh, va, stage, walk⟩
  · exact (noKernel (target ▸ h.kernelClosed p kernel level o width al edge)).elim
  · obtain ⟨x, hs, capHigh⟩ := h.highCap entry kind
    by_cases copied : o.val < 4088
    · exact (noKernel (target ▸ h.rootSlots.highCopies x hs _ true asid capHigh o copied al edge)).elim
    · have last : o = 4088#u64 := UScalar.eq_of_val_eq (by change o.val = 4088; omega)
      subst o
      rw [h.highLink _ (h.highMember hs capHigh)] at target
      exact Or.inl ⟨x, hs, asid, capHigh, target, rfl⟩
  · obtain ⟨inWidth, range⟩ := h.stage1Slot stage walk width al edge
    have exactLevel := h.paths.tables _ _ _ _ _ walk
    have depth : sh + 9 * Lv p = 39 := by rcases stage with rfl | rfl <;> exact (show _ ∧ _ from exactLevel).2
    exact Or.inr ⟨tag, asid, sh, va, stage, walk, by omega, inWidth, range⟩

/-- A raw Stage-1 parent of an ordinary PageTable is an executable user path. -/
theorem S1aRouteFacts.classifyPageTableParent1 (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) {slot ptr a v b : U64} {m : Bool} (hx : slot ∈ OS)
    (cap : capA st s slot = .PageTable ptr m a v)
    (parent : VsNm st (PoolSet st Pp s) ∅ Lv s ptr b) :
    ∃ tag asid sh va p o, (tag = 0#u64 ∨ tag = 2#u64) ∧ S1aPath st Pp n s tag asid sh va p ∧
      12 < sh ∧ o.val < s1aTableWidth tag n sh ∧ o.val % 8 = 0 ∧ b = wa p o ∧
      s1aUserRange tag n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  obtain ⟨p, o, reach, level, width, al, rfl, edge, target⟩ := parent
  have noKernel : ptr ∉ Kt := fun hk => h.lookup.kt ptr hk slot hx (Or.inl ⟨m, a, v, cap⟩)
  rcases h.classifyEdge1 reach level width al edge target noKernel with
    ⟨x, hs, _, capHigh, second, _⟩ | ⟨tag, asid, sh, va, stage, walk, deep, inWidth, range⟩
  · exact (h.highObjects.second_ne heap hs capHigh (h.pageObjects slot hx ptr m a v cap) second).elim
  · exact ⟨tag, asid, sh, va, p, o, stage, walk, deep, inWidth, al, rfl, range⟩

/-- A raw Stage-2 parent of a PageTable is in the executable IPA domain. -/
theorem S1aRouteFacts.classifyPageTableParent2 (h : S1aRouteFacts st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {ptr b : U64} (parent : S2Nm st (PoolSet st Pp s) Re bits s ptr b) :
    ∃ asid sh va p o, S1aPath st Pp n s 1#u64 asid sh va p ∧
      12 < sh ∧ o.val < s1aTableWidth 1#u64 n sh ∧ o.val % 8 = 0 ∧ b = wa p o ∧
      s1aUserRange 1#u64 n (va + o.val / 8 * 2 ^ sh) (2 ^ sh) := by
  obtain ⟨p, o, reach, level, width, al, rfl, edge, _⟩ := parent
  obtain ⟨asid, sh, va, walk⟩ := h.classifyStage2 reach
  obtain ⟨inWidth, range⟩ := h.stage2Slot walk width al edge
  have exactLevel := h.paths.tables _ _ _ _ _ walk
  have depth : sh = 12 + 9 * Re p := (show _ ∧ _ ∧ _ from exactLevel).2.1
  exact ⟨asid, sh, va, p, o, walk, by omega, inWidth, al, rfl, range⟩

/-- Raw Stage-1 reachability is a High header, a kernel table, or an exact user walk. -/
theorem S1aR2.classifyStage1 (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s p) :
    p ∈ Kt ∨
      (∃ raw asid, ActiveAsidRoot st Pp s asid raw ∧ raw &&& 3#u64 = 2#u64 ∧ p = raw &&& ~~~3#u64) ∨
      ∃ tag asid sh va, (tag = 0#u64 ∨ tag = 2#u64) ∧ S1aPath st Pp n s tag asid sh va p :=
  h.routeFacts.classifyStage1 reach

/-- Raw Stage-2 reachability follows the exact IPA walk. -/
theorem S1aR2.classifyStage2 (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s p) :
    ∃ asid sh va, S1aPath st Pp n s 1#u64 asid sh va p :=
  h.routeFacts.classifyStage2 reach

end Fl4ProofsA64.P1.W7.R.ST
