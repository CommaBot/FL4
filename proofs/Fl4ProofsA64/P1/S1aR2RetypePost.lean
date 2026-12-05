/-
P1 (aarch64): the full VSpace record at a Retype creation end, on the end heap and slots.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2RetypeNew
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 Pt Pp Tb Hr Te Kt U0 Ac : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- The batch bases when the object type is `kind`. -/
def s1aNewT (aligned nt us win : U64) (kind : Nat) : Set U64 :=
  {t | nt.val = kind ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j}

/-- The VSpace footprint after Retype: surviving pages and every new table granule. -/
def s1aRtPt (Pt : Set U64) (lo hi : Nat) (aligned nt us win : U64) : Set U64 :=
  PtOffR Pt lo hi ∪ NewPt nt aligned us win ∪ Gran (NewEpt nt aligned us win) (fun _ => 13) ∪
    s1aNewT aligned nt us win 8 ∪ Gran (s1aNewT aligned nt us win 14) (fun _ => 13)

/-- Surviving Stage-1 table witnesses and the new HighVSpace roots. -/
def s1aRtTb (Tb Pt : Set U64) (lo hi : Nat) (aligned nt us win : U64) : Set U64 :=
  {t | t ∈ Tb ∧ t ∈ PtOffR Pt lo hi} ∪ s1aNewT aligned nt us win 14

/-- Surviving Stage-2 table witnesses. -/
def s1aRtTe (H' : Heap) (Te : Set U64) (bits : U64 → Nat) (lo hi : Nat) : Set U64 :=
  {t | t ∈ Te ∧ H' t = some (.other (bits t)) ∧ (t.val + 2 ^ bits t ≤ lo ∨ hi ≤ t.val)}

open Classical in
/-- New HighVSpace roots are level-zero tables. -/
noncomputable def s1aRtLv (Lv : U64 → Nat) (aligned nt us win : U64) : U64 → Nat :=
  fun t => if t ∈ s1aNewT aligned nt us win 14 then 0 else Lv t

private theorem wordZero (t : U64) : wa t 0#u64 = t := by
  apply UScalar.eq_of_val_eq
  rw [wa_val]
  have : t.val < 2 ^ 64 := by scalar_tac
  simp [Nat.mod_eq_of_lt this]

namespace S1aRtIn

variable (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

/-- A heap object whose first word is owned survives off the hole. -/
theorem objOff (sep : S1aKtUt st OS Kt s) {t : U64} {k : HKind} (obj : H t = some k)
    (own : S1aRetypeWordOwner st H OS Kt s t) : H' t = some k ∧ (t.val + 2 ^ k.bits ≤ lo ∨ hi ≤ t.val) := by
  obtain ⟨r, kind, found, inside, after, outside⟩ := E.owner sep own
  have same : r = t := by
    by_contra different
    have disjoint := E.place.heap.disj r kind t k found obj different
    have positive := Nat.two_pow_pos k.bits
    unfold InObj at inside
    generalize kind.bits = width at disjoint inside
    generalize k.bits = other at disjoint positive
    generalize (2 : Nat) ^ width = A at disjoint inside
    generalize (2 : Nat) ^ other = B at disjoint positive
    omega
  subst r
  rw [obj] at found
  obtain rfl := Option.some.inj found
  exact ⟨after, outside⟩

/-- A table named by an old capability survives off the hole. -/
theorem tableObj (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) {y : U64} (hy : y ∈ OS) {k : Nat × U64}
    (key : s1aTableKey (capA st s y) = some k) :
    ∃ z, 12 ≤ z ∧ H k.2 = some (.other z) ∧ H' k.2 = some (.other z) ∧ (k.2.val + 2 ^ z ≤ lo ∨ hi ≤ k.2.val) := by
  have finish {t : U64} {z : Nat} (size : 12 ≤ z) (obj : H t = some (.other z))
      (range : RngKeyA (capA st s y)) (named : ptrA (capA st s y) = t) :
      ∃ z, 12 ≤ z ∧ H t = some (.other z) ∧ H' t = some (.other z) ∧ (t.val + 2 ^ z ≤ lo ∨ hi ≤ t.val) := by
    refine ⟨z, size, obj, E.old obj ⟨y, hy, range, ?_⟩⟩
    rw [named]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
  cases cap : capA st s y <;> rw [cap] at key <;> simp only [s1aTableKey] at key <;> try (cases key; done)
  all_goals obtain rfl := Option.some.inj key
  case PageTable t m a v =>
    exact finish le_rfl (h.pageObjects y hy t m a v cap) (cap ▸ RngKeyA.pt t m a v) (cap ▸ ptrA_pt t m a v)
  case Pml4 t m a =>
    exact finish le_rfl (h.nativeRoots y hy t m a cap).1 (cap ▸ RngKeyA.pml4 t m a) (cap ▸ ptrA_pml4 t m a)
  case Ept t l m a v =>
    exact finish (by decide) (h.eptRoots y hy t l m a v cap).1 (cap ▸ RngKeyA.ept t l m a v)
      (cap ▸ ptrA_ept t l m a v)
  case HighVSpace t m a =>
    exact finish (by decide) (h.highObjects y hy t m a cap) (cap ▸ RngKeyA.hv t m a) (cap ▸ ptrA_hv t m a)

/-- A table granule named by an old capability lies outside the hole. -/
theorem namedOff (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) {y t : U64} (hy : y ∈ OS)
    (named : NamesV (capA st s y) t) : t.val + 4096 ≤ lo ∨ hi ≤ t.val := by
  have base {k : Nat × U64} (key : s1aTableKey (capA st s y) = some k) :
      k.2.val + 4096 ≤ lo ∨ hi ≤ k.2.val := by
    obtain ⟨z, size, _, _, outside⟩ := E.tableObj h hy key
    have := Nat.pow_le_pow_right (n := 2) (by decide) size
    norm_num at this
    omega
  rcases named with ⟨m, a, v, cap⟩ | ⟨m, a, cap⟩ | ⟨m, a, cap⟩ | ⟨R, m, a, cap, rfl⟩ | ⟨l, m, a, v, cap⟩
  · exact base (k := (0, t)) (by rw [cap]; rfl)
  · exact base (k := (1, t)) (by rw [cap]; rfl)
  · exact base (k := (3, t)) (by rw [cap]; rfl)
  · have obj := h.highObjects y hy R m a cap
    have after := (E.old obj ⟨y, hy, cap ▸ RngKeyA.hv R m a,
      by rw [cap, ptrA_hv]; exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩⟩).2
    have fit := E.place.heap.fits R _ obj
    change R.val + 8192 ≤ 2 ^ 64 at fit
    change R.val + 8192 ≤ lo ∨ hi ≤ R.val at after
    have value : (wa R 4096#u64).val = R.val + 4096 := wadd_val (by change R.val + 4096 < 2 ^ 64; omega)
    omega
  · exact base (k := (2, t)) (by rw [cap]; rfl)

/-- A new table base has an exact object in the hole. -/
theorem newT {kind : Nat} (allowed : kind = 8 ∨ kind = 11 ∨ kind = 13 ∨ kind = 14) {t : U64}
    (member : t ∈ s1aNewT aligned nt us win kind) :
    ∃ z, (z = 12 ∨ z = 13) ∧ (kind = 14 → z = 13) ∧ (kind = 8 → z = 12) ∧ H' t = some (.other z) ∧
      t.val % 2 ^ z = 0 ∧ t.val + 2 ^ z ≤ 2 ^ 64 ∧ lo ≤ t.val ∧ t.val + 2 ^ z ≤ hi := by
  obtain ⟨type, j, hj, rfl⟩ := member
  obtain ⟨_, size, obj, al, fit, low, high⟩ := E.newObj hj (type ▸ allowed)
  refine ⟨_, size, fun e => ?_, fun e => ?_, obj, al, fit, low, high⟩
  · rw [type, e]; simp [zA]
  · rw [type, e]; simp [zA]

theorem newPt_sub : NewPt nt aligned us win ⊆ s1aRtPt Pt lo hi aligned nt us win :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))

/-- The record's placement and slot facts, ready to be combined with the walks. -/
theorem footprintAt (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (kept : PtHG H' (PtOffR Pt lo hi ∪ NewPt nt aligned us win)) :
    PtHG H' (s1aRtPt Pt lo hi aligned nt us win) := by
  refine PtHG.union (PtHG.union (PtHG.union kept
    (UtEnd.newEptPtHG E.pre E.place E.sys E.source E.creation E.window)) ?_) ?_
  · intro t member
    obtain ⟨z, size, _, native, obj, al, fit, _, _⟩ := E.newT (Or.inl rfl) member
    obtain rfl := native rfl
    exact ⟨al, t, 12, obj, le_rfl, le_rfl⟩
  · intro g hg
    obtain ⟨t, member, which⟩ := hg
    obtain ⟨z, _, high, _, obj, al, fit, _, _⟩ := E.newT (Or.inr (Or.inr (Or.inr rfl))) member
    obtain rfl := high rfl
    norm_num at al fit
    rcases which with rfl | ⟨_, rfl⟩
    · exact ⟨by omega, g, 13, obj, le_rfl, by norm_num⟩
    · have value : (wa t 4096#u64).val = t.val + 4096 := wadd_val (by change t.val + 4096 < 2 ^ 64; omega)
      exact ⟨by rw [value]; omega, t, 13, obj, by rw [value]; omega, by rw [value]; norm_num⟩

set_option maxHeartbeats 4000000 in
/-- Retype establishes the full R2 record. The walk words and paths come from the decode's frame,
the new HighVSpace roots from its initializer, and kind and frame placement from the end state. -/
theorem r2 (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (words : ∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem q b = L.mem s b)
    (tab : TabKeep st s q)
    (roots : ∀ asid raw, ActiveAsidRoot st Pp q asid raw ↔ ActiveAsidRoot st Pp s asid raw)
    (paths : ∀ tag asid sh base t, S1aPath st Pp n q tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t)
    (init : ∀ x ∈ OS, capA st s x = .Null →
      (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
      ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st Kt q t)
    (kinds : KindA st (s1aRtSlots OS1 dev nt us aligned win) q)
    (frames : FrameOK st H' (s1aRtSlots OS1 dev nt us aligned win) q)
    (headers : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q)
    (ksOff : HeapKsOff H' (L.ksb s))
    (tables : PtCap st (PtOffR Pt lo hi ∪ NewPt nt aligned us win) (s1aRtSlots OS1 dev nt us aligned win) q ∧
      PtHG H' (PtOffR Pt lo hi ∪ NewPt nt aligned us win)) :
    S1aR2 st H' (s1aRtSlots OS1 dev nt us aligned win) (s1aRtPt Pt lo hi aligned nt us win) Pp
      (s1aRtTb Tb Pt lo hi aligned nt us win) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtTe H' Te bits lo hi) Kt (s1aRtLv Lv aligned nt us win) Re bits n q := by
  have heap' := E.heapOK
  have hn := E.creation.A.hn
  have highKind : (14 : Nat) = 8 ∨ (14 : Nat) = 11 ∨ (14 : Nat) = 13 ∨ (14 : Nat) = 14 := by decide
  have pools : PoolSet st Pp q = PoolSet st Pp s := tab.poolSet_eq
  have notSource {x : U64} (empty : capA st s x ≠ .Null) (ut : ∀ a b c d, capA st s x ≠ .Untyped a b c d) :
      x ≠ slot := by
    rintro rfl
    exact ut _ _ _ _ E.sourceCap
  have keepCap {y : U64} (hy : y ∈ OS) {c : capability.Cap} (cap : capA st s y = c) (nonnull : c ≠ .Null)
      (ut : ∀ a b d e, c ≠ .Untyped a b d e) :
      y ∈ s1aRtSlots OS1 dev nt us aligned win ∧ capA st q y = c := by
    have source : y ≠ slot := notSource (cap ▸ nonnull) (fun a b d e => cap ▸ ut a b d e)
    obtain ⟨member, same⟩ := E.capKeep hy (cap ▸ nonnull) source
    exact ⟨member, same.trans cap⟩
  have tableCap {x : U64} (hx : x ∈ s1aRtSlots OS1 dev nt us aligned win) {c : capability.Cap}
      (cap : capA st q x = c) (nonnull : c ≠ .Null) (ut : ∀ a b d e, c ≠ .Untyped a b d e) :
      (x ∈ OS ∧ capA st s x = c) ∨
        (∃ j, j < win.val ∧ x = djA dest off j ∧ c = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) := by
    rcases E.capAt hx cap nonnull ut with ⟨member, _, old⟩ | new
    · exact Or.inl ⟨member, old⟩
    · exact Or.inr new
  have obj {t : U64} {k : HKind} (found : H t = some k) (own : S1aRetypeWordOwner st H OS Kt s t) :=
    E.objOff sep found own
  have keep {b : U64} (placed : PtW Pt b) (own : S1aRetypeWordOwner st H OS Kt s b) : L.mem q b = L.mem s b :=
    words b (Or.inl placed) own
  have offPt {t : U64} (placed : t ∈ Pt) (own : S1aRetypeWordOwner st H OS Kt s t) : t ∈ PtOffR Pt lo hi :=
    E.tableOff sep h.footprint placed own
  have offNotNew {t : U64} (outside : t.val + 4096 ≤ lo ∨ hi ≤ t.val) {kind : Nat}
      (allowed : kind = 8 ∨ kind = 11 ∨ kind = 13 ∨ kind = 14) : t ∉ s1aNewT aligned nt us win kind := by
    intro member
    obtain ⟨z, size, _, _, _, _, _, low, high⟩ := E.newT allowed member
    rcases size with rfl | rfl <;> norm_num at high <;> omega
  have lvOld {t : U64} (outside : t.val + 4096 ≤ lo ∨ hi ≤ t.val) :
      s1aRtLv Lv aligned nt us win t = Lv t := by
    unfold s1aRtLv
    rw [if_neg (offNotNew outside highKind)]
  have lvNew {t : U64} (member : t ∈ s1aNewT aligned nt us win 14) : s1aRtLv Lv aligned nt us win t = 0 := by
    unfold s1aRtLv
    rw [if_pos member]
  have ptFit {t : U64} (placed : t ∈ Pt) : t.val + 4096 ≤ 2 ^ 64 := h.footprint.fit E.place.heap t placed
  have value {t o : U64} (fit : t.val + 8192 ≤ 2 ^ 64) (bound : o.val < 8192) : (wa t o).val = t.val + o.val :=
    wadd_val (by omega)
  have valuePage {t o : U64} (fit : t.val + 4096 ≤ 2 ^ 64) (bound : o.val < 4096) :
      (wa t o).val = t.val + o.val := wadd_val (by omega)
  -- the live pool pages
  have poolOwn {t : U64} (active : t ∈ PoolSet st Pp s) {o : U64} (bound : o.val < 4096) (al : o.val % 8 = 0) :=
    h.poolWordOwner E.place.heap active bound al
  have poolWords : ∀ t ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem q (wa t o) = L.mem s (wa t o) := fun t ht o bound al =>
    let ⟨placed, own⟩ := poolOwn ht bound al
    keep placed own
  have poolOff {t : U64} (active : t ∈ PoolSet st Pp s) : t ∈ PtOffR Pt lo hi := by
    have own := (poolOwn active (o := 0#u64) (by decide) (by decide)).2
    rw [wordZero] at own
    exact offPt (h.place.pools active) own
  -- raw reachability
  have off1 {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (member : t ∈ Tb) :
      t ∈ PtOffR Pt lo hi := by
    have own := (h.reachWord1 E.place.heap reach (o := 0#u64) (by decide) (by decide)).2
    rw [wordZero] at own
    exact offPt (h.place.tables member) own
  have words1 {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (o : U64) (bound : o.val < 4096)
      (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
    let ⟨placed, own⟩ := h.reachWord1 E.place.heap reach bound al
    keep placed own
  have off1' {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) : t.val + 4096 ≤ lo ∨ hi ≤ t.val := by
    obtain ⟨placed, own⟩ := h.reachWord1 E.place.heap reach (o := 0#u64) (by decide) (by decide)
    rw [wordZero] at own placed
    have member : t ∈ Pt := by
      rcases h.classifyStage1 reach with kernel | ⟨raw, asid, active, tag, rfl⟩ | ⟨tag, asid, sh, va, stage, path⟩
      · exact h.place.tables (h.kernelTables.1 kernel)
      · obtain ⟨x, hx, backed⟩ := h.core.root.backed asid raw active
        rw [tag] at backed
        rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
        · cases bad
        · cases bad
        have held : (raw &&& ~~~3#u64) ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, asid, cap⟩
        exact h.place.tables (h.place.high.sub held)
      · have typed := h.paths.tables tag asid sh va t path
        have plain : tag ≠ 1#u64 := by rcases stage with rfl | rfl <;> decide
        rw [ite_eq_right plain] at typed
        exact h.place.tables typed.1
    exact (offPt member own).2
  have lvReach {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) :
      s1aRtLv Lv aligned nt us win t = Lv t := lvOld (off1' reach)
  have reach1 {t : U64} : VsReach st (PoolSet st Pp s) ∅ (s1aRtLv Lv aligned nt us win) q t ↔
      VsReach st (PoolSet st Pp s) ∅ Lv s t :=
    VsReach.congrWords poolWords (fun r reach => ⟨lvReach reach, words1 reach⟩)
  have tbOld {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t)
      (member : t ∈ s1aRtTb Tb Pt lo hi aligned nt us win) : t ∈ Tb := by
    rcases member with ⟨member, _⟩ | new
    · exact member
    · exact (offNotNew (off1' reach) highKind new).elim
  have tbKeep {t : U64} (reach : VsReach st (PoolSet st Pp s) ∅ Lv s t) (member : t ∈ Tb) :
      t ∈ s1aRtTb Tb Pt lo hi aligned nt us win := Or.inl ⟨member, off1 reach member⟩
  have words2 {t : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s t) (o : U64) (bound : o.val < 2 ^ bits t)
      (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
    let ⟨placed, own⟩ := h.reachWord2 E.place.heap reach bound al
    keep placed own
  have reach2 {t : U64} : S2Reach st (PoolSet st Pp s) Re bits q t ↔ S2Reach st (PoolSet st Pp s) Re bits s t :=
    S2Reach.congrWords poolWords (fun r reach => words2 reach)
  have teKeep {t : U64} (reach : S2Reach st (PoolSet st Pp s) Re bits s t) (member : t ∈ Te) :
      t ∈ s1aRtTe H' Te bits lo hi := by
    have own := (h.reachWord2 E.place.heap reach (o := 0#u64) (Nat.two_pow_pos _) (by decide)).2
    rw [wordZero] at own
    exact ⟨member, obj (h.core.heap t member).1 own⟩
  -- HighVSpace roots, old and new
  have oldRoot {y R asid : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace R m asid) :
      R ∈ Hr ∧ H R = some (.other 13) ∧ H' R = some (.other 13) ∧ (R.val + 8192 ≤ lo ∨ hi ≤ R.val) := by
    have held : R ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, m, asid, cap⟩
    have found := h.highObjects y hy R m asid cap
    refine ⟨held, found, E.old found ⟨y, hy, cap ▸ RngKeyA.hv R m asid, ?_⟩⟩
    rw [cap, ptrA_hv]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
  have newRoot {R : U64} (member : R ∈ s1aNewT aligned nt us win 14) :
      R ∈ HvRt st (s1aRtSlots OS1 dev nt us aligned win) q := by
    obtain ⟨type, j, hj, rfl⟩ := member
    obtain ⟨slotMember, cap⟩ := E.newSlot hj
    refine ⟨_, slotMember, false, 0#u64, cap.trans ?_⟩
    rw [type]
    simp [newCapA]
  have rootCases {R : U64} (member : R ∈ HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) :
      (∃ y ∈ OS, ∃ m asid, capA st s y = .HighVSpace R m asid) ∨ R ∈ s1aNewT aligned nt us win 14 := by
    obtain ⟨y, hy, m, asid, cap⟩ := member
    rcases tableCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨old, before⟩ | ⟨j, hj, _, new⟩
    · exact Or.inl ⟨y, old, m, asid, before⟩
    · obtain ⟨type, base⟩ := newCapA_hv hn new.symm
      exact Or.inr ⟨type, j, hj, base⟩
  have newInit {R : U64} (member : R ∈ s1aNewT aligned nt us win 14) : S1aHighInit st Kt q R := by
    obtain ⟨type, j, hj, rfl⟩ := member
    exact E.highInit init hj type
  have rootPlaced {R : U64} (held : R ∈ Hr) (outside : R.val + 8192 ≤ lo ∨ hi ≤ R.val) {g : U64}
      (granule : g = R ∨ g = wa R 4096#u64) : g ∈ PtOffR Pt lo hi := by
    have placed : g ∈ Pt := h.highFootprint (granule.elim (fun e => ⟨R, held, Or.inl e⟩)
      (fun e => ⟨R, held, Or.inr ⟨rfl, e⟩⟩))
    have fit := E.place.heap.fits R (.other 13) (by
      rw [h.highRoots] at held
      obtain ⟨y, hy, m, asid, cap⟩ := held
      exact h.highObjects y hy R m asid cap)
    change R.val + 8192 ≤ 2 ^ 64 at fit
    refine ⟨placed, ?_⟩
    rcases granule with rfl | rfl
    · omega
    · have v : (wa R 4096#u64).val = R.val + 4096 := wadd_val (by change R.val + 4096 < 2 ^ 64; omega)
      omega
  have rootWords {y R asid : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace R m asid)
      {g o : U64} (granule : g = R ∨ g = wa R 4096#u64) (bound : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa g o) = L.mem s (wa g o) := by
    obtain ⟨held, found, _, _⟩ := oldRoot hy cap
    have placed : g ∈ Pt := h.highFootprint (granule.elim (fun e => ⟨R, held, Or.inl e⟩)
      (fun e => ⟨R, held, Or.inr ⟨rfl, e⟩⟩))
    have fit := E.place.heap.fits R _ found
    change R.val + 8192 ≤ 2 ^ 64 at fit
    refine keep ⟨g, placed, o, bound, al, rfl⟩ ⟨R, .other 13, found, ?_, Or.inr ⟨y, hy, ?_⟩⟩
    · have word : (wa g o).val = R.val + (g.val - R.val) + o.val ∧ g.val - R.val ≤ 4096 ∧ R.val ≤ g.val := by
        rcases granule with rfl | rfl
        · rw [value fit (by omega)]; omega
        · have v : (wa R 4096#u64).val = R.val + 4096 := wadd_val (by change R.val + 4096 < 2 ^ 64; omega)
          have w : (wa (wa R 4096#u64) o).val = R.val + 4096 + o.val := by
            rw [wadd_val (by omega), v]
          omega
      unfold InObj
      change R.val ≤ (wa g o).val ∧ (wa g o).val < R.val + 8192
      omega
    · rw [cap]
      exact ⟨RngKeyA.hv R m asid, ptrA_hv R m asid⟩
  -- the footprint
  have footprint := E.footprintAt h tables.2
  have keptSub : PtOffR Pt lo hi ∪ NewPt nt aligned us win ⊆ s1aRtPt Pt lo hi aligned nt us win :=
    fun _ g => Or.inl (Or.inl (Or.inl g))
  have offSub : PtOffR Pt lo hi ⊆ s1aRtPt Pt lo hi aligned nt us win := fun _ g => keptSub (Or.inl g)
  have highNewSub : s1aNewT aligned nt us win 14 ⊆ s1aRtPt Pt lo hi aligned nt us win := by
    rintro t ⟨type, j, hj, rfl⟩
    exact E.newPt_sub ⟨Or.inr type, j, hj, rfl⟩
  have highGran : Gran (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) (fun _ => 13) ⊆
      s1aRtPt Pt lo hi aligned nt us win := by
    rintro g ⟨R, member, which⟩
    rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
    · obtain ⟨held, _, _, outside⟩ := oldRoot hy cap
      exact offSub (rootPlaced held outside (which.imp_right And.right))
    · exact Or.inr ⟨R, new, which⟩
  have notAs : ∀ b, PtW (s1aRtPt Pt lo hi aligned nt us win) b → ¬ AsW (L.ksb s) b :=
    HeapKsOff.ptAsWG ksOff footprint E.sys.ly.ksw (footprint.fit heap')
  have tbSub : s1aRtTb Tb Pt lo hi aligned nt us win ⊆ s1aRtPt Pt lo hi aligned nt us win := by
    rintro t (⟨_, outside⟩ | new)
    · exact offSub outside
    · exact highNewSub new
  have teSub : Gran (s1aRtTe H' Te bits lo hi) bits ⊆ s1aRtPt Pt lo hi aligned nt us win := by
    rintro g ⟨t, ⟨member, found, outside⟩, which⟩
    have placed : g ∈ Pt := h.place.granules ⟨t, member, which⟩
    have size := h.place.stage2.sz t member
    have fit := heap'.fits t _ found
    change t.val + 2 ^ bits t ≤ 2 ^ 64 at fit
    refine offSub ⟨placed, ?_⟩
    rcases which with rfl | ⟨wide, rfl⟩
    · rcases size with e | e <;> rw [e] at outside <;> norm_num at outside <;> omega
    · rw [wide] at outside fit
      norm_num at outside fit
      have v : (wa t 4096#u64).val = t.val + 4096 := wadd_val (by change t.val + 4096 < 2 ^ 64; omega)
      omega
  -- a word of an old table never meets a new object
  have apart {t o R k : U64} (outside : t.val + 4096 ≤ lo ∨ hi ≤ t.val) (fit : t.val + 4096 ≤ 2 ^ 64)
      (bound : o.val < 4096) (member : R ∈ s1aNewT aligned nt us win 14) (offset : k.val < 4096) :
      wa t o ≠ wa R k := by
    obtain ⟨z, _, wide, _, _, _, rfit, low, high⟩ := E.newT highKind member
    obtain rfl := wide rfl
    norm_num at rfit high
    have rfit : R.val + 8192 ≤ 2 ^ 64 := by omega
    intro same
    have v := congrArg UScalar.val same
    rw [valuePage fit bound, value rfit (by omega)] at v
    omega
  have newValue {R k : U64} (member : R ∈ s1aNewT aligned nt us win 14) (bound : k.val < 8192) :
      (wa R k).val = R.val + k.val ∧ R.val % 8192 = 0 := by
    obtain ⟨z, _, wide, _, _, al, rfit, _, _⟩ := E.newT highKind member
    obtain rfl := wide rfl
    norm_num at al rfit
    exact ⟨value (by omega) bound, al⟩
  have highPlace : HrOK (L.ksb s) (PoolSet st Pp s) (s1aRtTb Tb Pt lo hi aligned nt us win)
      (s1aRtLv Lv aligned nt us win) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R member
      rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
      · obtain ⟨held, _, _, outside⟩ := oldRoot hy cap
        exact Or.inl ⟨h.place.high.sub held, rootPlaced held outside (Or.inl rfl)⟩
      · exact Or.inr new
    · intro R member
      rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
      · obtain ⟨held, _, _, outside⟩ := oldRoot hy cap
        rw [lvOld (by omega)]
        exact h.place.high.lv R held
      · exact lvNew new
    · intro t table o bound al R member same
      rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
      · obtain ⟨held, found, _, outside⟩ := oldRoot hy cap
        rcases table with ⟨table, _⟩ | fresh
        · exact h.place.high.tb t table o bound al R held same
        · have fit := E.place.heap.fits R _ found
          change R.val + 8192 ≤ 2 ^ 64 at fit
          exact (apart (t := R) (o := 4088#u64) (by omega) (by omega) (by decide) fresh bound same.symm).elim
      · rcases table with ⟨_, outside⟩ | fresh
        · exact (apart outside.2 (ptFit outside.1) bound new (by decide) same).elim
        · obtain ⟨v1, a1⟩ := newValue fresh (k := o) (by omega)
          obtain ⟨v2, a2⟩ := newValue new (k := 4088#u64) (by decide)
          have v := congrArg UScalar.val same
          rw [v1, v2, show (4088#u64 : U64).val = 4088 from rfl] at v
          exact UScalar.eq_of_val_eq (by omega)
    · intro t active o bound al R member same
      rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
      · exact h.place.high.pp t active o bound al R (oldRoot hy cap).1 same
      · have outside := poolOff active
        exact apart outside.2 (ptFit outside.1) bound new (by decide) same
    · intro R member word
      rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
      · exact h.place.high.asw R (oldRoot hy cap).1 word
      · exact notAs _ ⟨R, highNewSub new, 4088#u64, by decide, by decide, rfl⟩ word
  have stage2Place : S2OK (s1aRtTe H' Te bits lo hi) bits (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) := by
    refine ⟨fun t member => h.place.stage2.sz t member.1, fun t member => h.place.stage2.al t member.1, ?_⟩
    rintro b ⟨t, ⟨member, found, outside⟩, o, bound, al, rfl⟩ R root same
    rcases rootCases root with ⟨y, hy, m, asid, cap⟩ | new
    · exact h.place.stage2.hr _ ⟨t, member, o, bound, al, rfl⟩ R (oldRoot hy cap).1 same
    · obtain ⟨z, _, wide, _, _, _, rfit, low, high⟩ := E.newT highKind new
      obtain rfl := wide rfl
      norm_num at rfit high
      have word := h.place.stage2.val member bound
      have v := congrArg UScalar.val same
      rw [word, value (t := R) (o := 4088#u64) (by omega) (by decide), show (4088#u64 : U64).val = 4088 from rfl] at v
      omega
  have place : S1aR2Place (s1aRtPt Pt lo hi aligned nt us win) (PoolSet st Pp s)
      (s1aRtTb Tb Pt lo hi aligned nt us win) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtTe H' Te bits lo hi) (s1aRtLv Lv aligned nt us win) bits (L.ksb s) :=
    ⟨fun t active => offSub (poolOff active), tbSub, teSub, highPlace, stage2Place⟩
  -- caps against objects
  have oldNeNew {y : U64} (hy : y ∈ OS) {k : Nat × U64} (key : s1aTableKey (capA st s y) = some k) {j : Nat}
      (hj : j < win.val) (allowed : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14)
      (same : k.2 = bjA aligned (zA nt.val us) j) : False := by
    obtain ⟨z, size, _, _, outside⟩ := E.tableObj h hy key
    obtain ⟨_, sizes, _, _, _, low, high⟩ := E.newObj hj allowed
    rw [same] at outside
    have big := Nat.pow_le_pow_right (n := 2) (by decide) size
    norm_num at big
    rcases sizes with e | e <;> rw [e] at high <;> norm_num at high <;> omega
  have oldMapped {y t : U64} (hy : y ∈ s1aRtSlots OS1 dev nt us aligned win) (mapped : MapV (capA st q y) t) :
      y ∈ OS ∧ MapV (capA st s y) t := by
    have shape : capA st q y ≠ .Null ∧ ∀ a b d e, capA st q y ≠ .Untyped a b d e := by
      rcases mapped with ⟨a, v, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨R, a, e, _⟩ | ⟨l, a, v, e⟩ <;>
        rw [e] <;> exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
    rcases tableCap hy rfl shape.1 shape.2 with ⟨old, same⟩ | ⟨j, _, _, new⟩
    · exact ⟨old, same.symm ▸ mapped⟩
    · rw [new] at mapped
      exact (newCapA_notMapV hn _ mapped).elim
  have keepMapped {y t : U64} (hy : y ∈ OS) (mapped : MapV (capA st s y) t) :
      y ∈ s1aRtSlots OS1 dev nt us aligned win ∧ capA st q y = capA st s y := by
    have shape : capA st s y ≠ .Null ∧ ∀ a b d e, capA st s y ≠ .Untyped a b d e := by
      rcases mapped with ⟨a, v, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ | ⟨R, a, e, _⟩ | ⟨l, a, v, e⟩ <;>
        rw [e] <;> exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
    exact keepCap hy rfl shape.1 shape.2
  have rootBacked : RootAgreement st (s1aRtSlots OS1 dev nt us aligned win) Pp q := by
    refine ⟨fun asid raw entry => ?_, fun x hx y hy root a b tag tag' cx cy => ?_⟩
    · obtain ⟨x, hx, backed⟩ := h.core.root.backed asid raw ((roots asid raw).mp entry)
      have shape : capA st s x ≠ .Null ∧ ∀ a b d e, capA st s x ≠ .Untyped a b d e := by
        rcases backed with ⟨_, e⟩ | ⟨_, v, e⟩ | ⟨_, e⟩ <;>
          rw [e] <;> exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
      obtain ⟨member, same⟩ := keepCap hx rfl shape.1 shape.2
      exact ⟨x, member, same.symm ▸ backed⟩
    · have old {z r : U64} {i t : U64} (hz : z ∈ s1aRtSlots OS1 dev nt us aligned win)
          (mapped : MappedAsidRoot (capA st q z) r i t) : z ∈ OS ∧ MappedAsidRoot (capA st s z) r i t := by
        have shape : capA st q z ≠ .Null ∧ ∀ a b d e, capA st q z ≠ .Untyped a b d e := by
          rcases mapped with ⟨_, e⟩ | ⟨_, v, e⟩ | ⟨_, e⟩ <;>
            rw [e] <;> exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
        rcases tableCap hz rfl shape.1 shape.2 with ⟨member, same⟩ | ⟨j, _, _, new⟩
        · exact ⟨member, same.symm ▸ mapped⟩
        · rw [new] at mapped
          exact (newCapA_notMappedRoot hn _ _ _ mapped).elim
      obtain ⟨xo, cxo⟩ := old hx cx
      obtain ⟨yo, cyo⟩ := old hy cy
      exact h.core.root.agree x xo y yo root a b tag tag' cxo cyo
  have kernelOff {t : U64} (member : t ∈ Kt) := E.kernel sep member (h.kernelTables.2 t member)
  -- unmapped caps
  have unmShape {c : capability.Cap} {t : U64} {width : Nat} (unm : UnmCap c t width) :
      c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧ NamesV c t := by
    refine ⟨?_, ?_, unm.names⟩ <;> rcases unm with ⟨_, a, v, e⟩ | ⟨_, a, v, e⟩ <;> rw [e]
    · exact fun e => by cases e
    · exact fun e => by cases e
    · exact fun _ _ _ _ e => by cases e
    · exact fun _ _ _ _ e => by cases e
  have lookup : VsLk st H' (s1aRtSlots OS1 dev nt us aligned win) Pp (s1aRtTb Tb Pt lo hi aligned nt us win)
      (s1aRtTe H' Te bits lo hi) Kt (s1aRtLv Lv aligned nt us win) Re bits q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t reach member outside
      rw [pools] at reach
      have old := reach1.mp reach
      obtain ⟨y, hy, mapped⟩ := h.core.lookup.bk1 t old (tbOld old member) outside
      obtain ⟨after, same⟩ := keepMapped hy mapped
      exact ⟨y, after, same.symm ▸ mapped⟩
    · intro t reach member
      rw [pools] at reach
      obtain ⟨y, hy, mapped⟩ := h.core.lookup.bk2 t (reach2.mp reach) member.1
      obtain ⟨after, same⟩ := keepMapped hy mapped
      exact ⟨y, after, same.symm ▸ mapped⟩
    · intro t kernel y hy named
      have shape : capA st q y ≠ .Null ∧ ∀ a b d e, capA st q y ≠ .Untyped a b d e := by
        rcases named with ⟨m, a, v, e⟩ | ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨R, m, a, e, _⟩ | ⟨l, m, a, v, e⟩ <;>
          rw [e] <;> exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
      rcases tableCap hy rfl shape.1 shape.2 with ⟨old, same⟩ | ⟨j, hj, _, new⟩
      · exact h.core.lookup.kt t kernel y old (same.symm ▸ named)
      · rw [new] at named
        obtain ⟨allowed, which⟩ := newCapA_namesV hn named
        obtain ⟨_, sizes, _, _, fit, low, high⟩ := E.newObj hj allowed
        have outside := (kernelOff kernel).2
        rcases which with rfl | ⟨type, rfl⟩
        · rcases sizes with e | e <;> rw [e] at high <;> norm_num at high <;> omega
        · have wide : (zA nt.val us).val = 13 := by rw [type]; simp [zA]
          rw [wide] at high fit
          norm_num at high fit
          have v : (wa (bjA aligned (zA nt.val us) j) 4096#u64).val = (bjA aligned (zA nt.val us) j).val + 4096 :=
            wadd_val (by change (bjA aligned (zA nt.val us) j).val + 4096 < 2 ^ 64; omega)
          omega
    · intro x hx y hy t width unm mapped
      obtain ⟨yo, before⟩ := oldMapped hy mapped
      obtain ⟨nonnull, ut, _⟩ := unmShape unm
      rcases tableCap hx rfl nonnull ut with ⟨xo, same⟩ | ⟨j, hj, _, new⟩
      · exact h.core.lookup.ex x xo y yo t width (same.symm ▸ unm) before
      · rw [new] at unm
        obtain ⟨rfl, which⟩ := newCapA_unm hn unm
        have allowed : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14 := by omega
        have outside := E.namedOff h yo before.names
        obtain ⟨_, sizes, _, _, _, low, high⟩ := E.newObj hj allowed
        rcases sizes with e | e <;> rw [e] at high <;> norm_num at high <;> omega
    · intro x hx t width unm o bound al
      obtain ⟨nonnull, ut, _⟩ := unmShape unm
      rcases tableCap hx rfl nonnull ut with ⟨xo, same⟩ | ⟨j, hj, _, new⟩
      · have before : UnmCap (capA st s x) t width := same.symm ▸ unm
        obtain ⟨z, exactSize, found⟩ := h.core.lookup.vh.1 x xo t width before
        have kept : L.mem q (wa t o) = L.mem s (wa t o) := by
          have inside : o.val < 2 ^ z := exactSize ▸ bound
          rcases before with ⟨wide, a, v, cap⟩ | ⟨wide, a, v, cap⟩
          · refine keep ⟨t, h.pageTables x xo t false a v cap, o, wide ▸ bound, al, rfl⟩
              ⟨t, .other z, found, inObjWord E.place.heap found inside, Or.inr ⟨x, xo, ?_⟩⟩
            rw [cap]
            exact ⟨RngKeyA.pt _ _ _ _, ptrA_pt _ _ _ _⟩
          · have granules := (h.eptRoots x xo t 0#u64 false a v cap).2
            have word : PtWb {t} (fun _ => 13) (wa t o) :=
              ⟨t, Set.mem_singleton t, o, show o.val < 2 ^ 13 by rw [wide] at bound; exact bound, al, rfl⟩
            refine keep (ptw_mono granules (ptwb_gran (fun _ _ => Or.inr rfl) word))
              ⟨t, .other z, found, inObjWord E.place.heap found inside, Or.inr ⟨x, xo, ?_⟩⟩
            rw [cap]
            exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _⟩
        rw [kept]
        exact h.core.lookup.zr x xo t width before o bound al
      · rw [new] at unm
        obtain ⟨rfl, which⟩ := newCapA_unm hn unm
        have allowed : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14 := by omega
        obtain ⟨ram, _, _, al8, _, _, _⟩ := E.newObj hj allowed
        have creation := E.creation.E
        rw [ram] at creation
        have base8 := E.creation.A.al
        have total := E.creation.A.aw.trans E.creation.A.pf
        refine CrtE.zeroTable creation (by omega) base8 total hj o ?_ al
        rcases which with ⟨type, rfl⟩ | ⟨type, rfl⟩
        · rw [show (zA nt.val us).val = 12 by rw [type]; simp [zA]]
          exact bound
        · rw [show (zA nt.val us).val = 13 by rw [type]; simp [zA]]
          exact bound
    · intro x hx t width unm
      obtain ⟨nonnull, ut, _⟩ := unmShape unm
      rcases tableCap hx rfl nonnull ut with ⟨xo, same⟩ | ⟨j, hj, _, new⟩
      · have before : UnmCap (capA st s x) t width := same.symm ▸ unm
        obtain ⟨z, exactSize, found⟩ := h.core.lookup.vh.1 x xo t width before
        have key : ∃ k : Nat × U64, s1aTableKey (capA st s x) = some k ∧ k.2 = t := by
          rcases before with ⟨_, a, v, cap⟩ | ⟨_, a, v, cap⟩
          · exact ⟨(0, t), by rw [cap]; rfl, rfl⟩
          · exact ⟨(2, t), by rw [cap]; rfl, rfl⟩
        obtain ⟨k, key, rfl⟩ := key
        obtain ⟨z', _, found', after, _⟩ := E.tableObj h xo key
        exact ⟨z, exactSize, by rw [after, ← found', found]⟩
      · rw [new] at unm
        obtain ⟨rfl, which⟩ := newCapA_unm hn unm
        have allowed : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14 := by omega
        obtain ⟨_, _, found, _, _, _, _⟩ := E.newObj hj allowed
        refine ⟨_, ?_, found⟩
        rcases which with ⟨type, rfl⟩ | ⟨type, rfl⟩
        · rw [show (zA nt.val us).val = 12 by rw [type]; simp [zA]]
          norm_num
        · rw [show (zA nt.val us).val = 13 by rw [type]; simp [zA]]
          norm_num
    · intro t reach member outside
      rw [pools] at reach
      have old := reach1.mp reach
      rcases h.core.lookup.vh.2.1 t old (tbOld old member) outside with plain | ⟨R, found, granule, y, hy, a, cap⟩
      · have own := (h.reachWord1 E.place.heap old (o := 0#u64) (by decide) (by decide)).2
        rw [wordZero] at own
        exact Or.inl (obj plain own).1
      · obtain ⟨_, _, after, _⟩ := oldRoot hy cap
        obtain ⟨member', same⟩ := keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
        exact Or.inr ⟨R, after, granule, y, member', a, same⟩
    · intro t _ member
      exact member.2.1
  have exactPaths : S1aPathBacking st H' (s1aRtSlots OS1 dev nt us aligned win) Pp
      (s1aRtTb Tb Pt lo hi aligned nt us win) (s1aRtTe H' Te bits lo hi) (s1aRtLv Lv aligned nt us win)
      Re bits n q := by
    have pathOwn {tag asid t : U64} {sh va : Nat} (path : S1aPath st Pp n s tag asid sh va t) :
        S1aRetypeWordOwner st H OS Kt s t := by
      have positive : 0 < s1aTableStorage tag n sh := by
        unfold s1aTableStorage
        split <;> decide
      have own := (h.storageWord E.place.heap path (o := 0#u64) positive (by decide)).2
      rwa [wordZero] at own
    have pathWords {tag asid t o : U64} {sh va : Nat} (path : S1aPath st Pp n s tag asid sh va t)
        (bound : o.val < s1aTableWidth tag n sh) (al : o.val % 8 = 0) : L.mem q (wa t o) = L.mem s (wa t o) :=
      let ⟨placed, own⟩ := h.storageWord E.place.heap path
        (lt_of_lt_of_le bound (s1aTableWidth.leStorage tag n sh)) al
      keep placed own
    refine ⟨fun tag asid sh va t path => ?_, fun tag asid sh va t path child => ?_,
      fun tag asid sh va t path o bound al range valid => ?_⟩
    · have before := (paths _ _ _ _ _).mp path
      have typed := h.paths.tables tag asid sh va t before
      by_cases stage : tag = 1#u64
      · rw [ite_eq_left stage] at typed ⊢
        have found := (h.core.heap t typed.1).1
        exact ⟨⟨typed.1, obj found (pathOwn before)⟩, typed.2⟩
      · rw [ite_eq_right stage] at typed ⊢
        have outside := offPt (h.place.tables typed.1) (pathOwn before)
        exact ⟨Or.inl ⟨typed.1, outside⟩, by rw [lvOld outside.2]; exact typed.2⟩
    · obtain ⟨x, hx, address, cap, ref⟩ := h.paths.children tag asid sh va t ((paths _ _ _ _ _).mp path) child
      obtain ⟨member, same⟩ := keepCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
      exact ⟨x, member, address, same, ref⟩
    · have before := (paths _ _ _ _ _).mp path
      have word := pathWords before bound al
      rw [word] at valid ⊢
      obtain ⟨x, hx, sz, rights, device, address, size, cap, ref, found⟩ :=
        h.paths.leaves tag asid sh va t before o bound al range valid
      obtain ⟨member, same⟩ := keepCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
      refine ⟨x, member, sz, rights, device, address, size, same, ref, ?_⟩
      cases device
      · have placed := (frames x member _ sz rights _ _ _ _ same _ size).toObj_exact
        have exponent : (⟨BitVec.ofNat 64 sh⟩ : U64).val = sh := by
          rcases before.geometry.1 with e | e | e | e <;> rw [e] <;> rfl
        rw [exponent] at placed
        exact Or.inr ⟨_, _, placed, le_rfl, le_rfl⟩
      · exact Or.inl rfl
  have highLink : ∀ R ∈ HvRt st (s1aRtSlots OS1 dev nt us aligned win) q,
      wa (L.mem q (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa R 4096#u64 := by
    intro R member
    rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
    · rw [rootWords hy cap (Or.inl rfl) (o := 4088#u64) (by decide) (by decide)]
      exact h.highLink R (oldRoot hy cap).1
    · exact (newInit new).2.1
  have highObj : HvObjects st H' (s1aRtSlots OS1 dev nt us aligned win) q :=
    UtEnd.hvObjects E.pre E.place E.sys E.source E.creation E.kept E.reset E.window h.highObjects
  have ept : EptPlaced st H' (s1aRtSlots OS1 dev nt us aligned win) (s1aRtPt Pt lo hi aligned nt us win) q := by
    have placed := UtEnd.eptPlaced E.pre E.place E.sys E.source E.creation E.kept E.reset E.window h.eptRoots
    exact placed.mono fun g member =>
      member.elim (fun kept => offSub kept) (fun new => Or.inl (Or.inl (Or.inr new)))
  have pageObj : PtObjects st H' (s1aRtSlots OS1 dev nt us aligned win) q :=
    UtEnd.ptObjects E.pre E.place E.sys E.source E.creation E.kept E.reset E.window h.pageObjects
  have closed : ∀ t ∈ Kt, s1aRtLv Lv aligned nt us win t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (L.mem q (wa t o) &&& 3#u64) = 3#u64 →
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    intro t member level o bound al edge
    rw [lvOld (kernelOff member).2] at level
    have found := h.kernelTables.2 t member
    have word : L.mem q (wa t o) = L.mem s (wa t o) :=
      keep ⟨t, h.place.tables (h.kernelTables.1 member), o, bound, al, rfl⟩
        ⟨t, .other 12, found, inObjWord E.place.heap found bound, Or.inl ⟨member, rfl⟩⟩
    rw [word] at edge ⊢
    exact h.kernelClosed t member level o bound al edge
  have rootSlots : S1aRootSlots st (s1aRtSlots OS1 dev nt us aligned win) Kt n q := by
    have creationRam {j : Nat} (hj : j < win.val) (allowed : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14) :
        CrtE st H1 H.frame OS1 s1 q slot p sb false aligned nt us dest off win := by
      have creation := E.creation.E
      rwa [(E.newObj hj allowed).1] at creation
    have total := E.creation.A.aw.trans E.creation.A.pf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx t m a cap o bound al
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · have found := (h.nativeRoots x xo t m a before).1
        have word : L.mem q (wa t o) = L.mem s (wa t o) := by
          refine keep ⟨t, (h.nativeRoots x xo t m a before).2, o, bound.2, al, rfl⟩
            ⟨t, .other 12, found, inObjWord E.place.heap found bound.2, Or.inr ⟨x, xo, ?_⟩⟩
          rw [before]
          exact ⟨RngKeyA.pml4 _ _ _, ptrA_pml4 _ _ _⟩
        rw [word]
        exact h.rootSlots.native x xo t m a before o bound al
      · obtain ⟨type, rfl, _⟩ := newCapA_pml4 hn new.symm
        exact CrtE.nativeRootSlots (creationRam hj (Or.inl type)) type E.creation.A.al total hj o bound al
    · intro x hx t m a v cap o bound al
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · obtain ⟨found, granules⟩ := h.eptRoots x xo t _ m a v before
        have word : PtWb {t} (fun _ => 13) (wa t o) := ⟨t, Set.mem_singleton t, o, bound.2, al, rfl⟩
        have same : L.mem q (wa t o) = L.mem s (wa t o) := by
          refine keep (ptw_mono granules (ptwb_gran (fun _ _ => Or.inr rfl) word))
            ⟨t, .other 13, found, inObjWord E.place.heap found bound.2, Or.inr ⟨x, xo, ?_⟩⟩
          rw [before]
          exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _⟩
        rw [same]
        exact h.rootSlots.stage2 x xo t m a v before o bound al
      · obtain ⟨type, rfl, _, _⟩ := newCapA_eptShape hn new.symm
        exact CrtE.stage2RootSlots (creationRam hj (Or.inr (Or.inr (Or.inl type)))) type E.creation.A.al total hj
          n o bound al
    · intro x hx t m a cap o bound al edge
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · rw [rootWords xo before (Or.inl rfl) (by omega) al] at edge ⊢
        exact h.rootSlots.highCopies x xo t m a before o bound al edge
      · obtain ⟨type, base⟩ := newCapA_hv hn new.symm
        exact (newInit ⟨type, j, hj, base⟩).1 o bound al edge
    · intro x hx t m a cap o bound al
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · rw [rootWords xo before (Or.inr rfl) bound.1 al]
        exact h.rootSlots.highPrivate x xo t m a before o bound al
      · obtain ⟨type, base⟩ := newCapA_hv hn new.symm
        exact (newInit ⟨type, j, hj, base⟩).2.2 o bound.1 al
  have capRefs : S1aTableCaps st (s1aRtSlots OS1 dev nt us aligned win) q := by
    have classify {x : U64} (hx : x ∈ s1aRtSlots OS1 dev nt us aligned win) {k : Nat × U64}
        (key : s1aTableKey (capA st q x) = some k) :
        (x ∈ OS ∧ capA st s x = capA st q x) ∨
          (∃ j, j < win.val ∧ x = djA dest off j ∧ k.2 = bjA aligned (zA nt.val us) j ∧
            (nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14) ∧ s1aTableRef (capA st q x) = none) := by
      have shape : capA st q x ≠ .Null ∧ ∀ a b d e, capA st q x ≠ .Untyped a b d e := by
        constructor
        · intro e; rw [e] at key; cases key
        · intro a b d e eq; rw [eq] at key; cases key
      rcases tableCap hx rfl shape.1 shape.2 with old | ⟨j, hj, slotEq, new⟩
      · exact Or.inl old
      · rw [new] at key ⊢
        obtain ⟨allowed, base, empty⟩ := newCapA_tableKey hn key
        exact Or.inr ⟨j, hj, slotEq, base, allowed, empty⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy k kx ky
      rcases classify hx kx with ⟨xo, sx⟩ | ⟨i, hi', _, bi, ai, ei⟩
      · rcases classify hy ky with ⟨yo, sy⟩ | ⟨j, hj, _, bj, aj, _⟩
        · rw [← sx, ← sy]
          exact h.capRefs.references x xo y yo k (sx ▸ kx) (sy ▸ ky)
        · exact (oldNeNew xo (sx ▸ kx) hj aj bj).elim
      · rcases classify hy ky with ⟨yo, sy⟩ | ⟨j, hj, _, bj, aj, ej⟩
        · exact (oldNeNew yo (sy ▸ ky) hi' ai bi).elim
        · rw [ei, ej]
    · intro x hx y hy k kx ky empty
      rcases classify hx kx with ⟨xo, sx⟩ | ⟨i, hi', xi, bi, ai, _⟩
      · rcases classify hy ky with ⟨yo, sy⟩ | ⟨j, hj, _, bj, aj, _⟩
        · exact h.capRefs.unique x xo y yo k (sx ▸ kx) (sy ▸ ky) (sx ▸ empty)
        · exact (oldNeNew xo (sx ▸ kx) hj aj bj).elim
      · rcases classify hy ky with ⟨yo, sy⟩ | ⟨j, hj, yj, bj, _, _⟩
        · exact (oldNeNew yo (sy ▸ ky) hi' ai bi).elim
        · have same := E.baseInj hj hi' (bj.symm.trans bi)
          rw [yj, xi, same]
    · intro x hx t a cap o bound al
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · have found := (h.nativeRoots x xo t false a before).1
        have word : L.mem q (wa t o) = L.mem s (wa t o) := by
          refine keep ⟨t, (h.nativeRoots x xo t false a before).2, o, bound, al, rfl⟩
            ⟨t, .other 12, found, inObjWord E.place.heap found bound, Or.inr ⟨x, xo, ?_⟩⟩
          rw [before]
          exact ⟨RngKeyA.pml4 _ _ _, ptrA_pml4 _ _ _⟩
        rw [word]
        exact h.capRefs.nativeEmpty x xo t a before o bound al
      · obtain ⟨type, rfl, _⟩ := newCapA_pml4 hn new.symm
        have creation := E.creation.E
        rw [(E.newObj hj (Or.inl type)).1] at creation
        refine CrtE.zeroTable creation (Or.inl type) E.creation.A.al (E.creation.A.aw.trans E.creation.A.pf) hj o ?_ al
        rw [show (zA nt.val us).val = 12 by rw [type]; simp [zA]]
        exact bound
    · intro x hx t a cap o bound al
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · rw [rootWords xo before (Or.inr rfl) bound al]
        exact h.capRefs.highEmpty x xo t a before o bound al
      · obtain ⟨type, base⟩ := newCapA_hv hn new.symm
        exact (newInit ⟨type, j, hj, base⟩).2.2 o bound al
  have poolCaps : S1aPoolCaps st H' (s1aRtSlots OS1 dev nt us aligned win) (s1aRtPt Pt lo hi aligned nt us win) Pp q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi' t word nz
      have before := (tab.2 i).symm.trans word
      obtain ⟨active, placed, found, x, hx, base, cap, low⟩ := h.poolCaps.present i hi' t before nz
      have after := E.old found ⟨x, hx, cap ▸ RngKeyA.ap t base,
        by rw [cap, ptrA_ap]; exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩⟩
      obtain ⟨member, same⟩ := keepCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
      refine ⟨active, offSub ⟨placed, ?_⟩, after.1, x, member, base, same, low⟩
      have outside := after.2
      change t.val + 4096 ≤ lo ∨ hi ≤ t.val at outside
      exact outside
    · intro x hx t base cap
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, _, _, new⟩
      · obtain ⟨i, hi', low, nz, word⟩ := h.poolCaps.cap x xo t base before
        exact ⟨i, hi', low, nz, (tab.2 i).trans word⟩
      · exact (newCapA_ne_ap hn _ _ _ _ _ new.symm).elim
    · intro i j t hi' hj nz wi wj
      exact h.poolCaps.index i j t hi' hj nz ((tab.2 i).symm.trans wi) ((tab.2 j).symm.trans wj)
    · intro raw entry
      exact h.poolCaps.noZero raw ((roots _ _).mp entry)
  have stage1 : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (s1aRtTb Tb Pt lo hi aligned nt us win)
      (s1aRtLv Lv aligned nt us win) q := by
    refine ⟨?_, ?_, ?_⟩
    · intro o low high al nz
      have word : L.mem q (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := by
        have same := tab.off low high al
        rwa [E.ksb] at same
      rw [word] at nz ⊢
      exact h.core.stage1.tbl o low high al nz
    · intro t active o bound al nz
      rw [poolWords t active o bound al] at nz ⊢
      have old := h.core.stage1.pool t active o bound al nz
      refine ⟨fun tag => ?_, fun tag => ?_⟩
      · have reach := VsReach.root0 (Hr := ∅) (Lv := Lv) active bound al nz tag
        obtain ⟨member, level⟩ := old.1 tag
        exact ⟨tbKeep reach member, (lvReach reach).trans level⟩
      · have reach := VsReach.root2 (Hr := ∅) (Lv := Lv) active bound al tag
        obtain ⟨member, level⟩ := old.2 tag
        exact ⟨tbKeep reach member, (lvReach reach).trans level⟩
    · intro t member reach level o bound al edge
      have before := reach1.mp reach
      rw [words1 before o bound al] at edge ⊢
      rw [lvReach before] at level ⊢
      obtain ⟨target, next⟩ := h.core.stage1.desc t (tbOld before member) before level o bound al edge
      have step := VsReach.step before level bound al edge
      exact ⟨tbKeep step target, (lvReach step).trans next⟩
  have stage2 : S2TyR st n (PoolSet st Pp s) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtTe H' Te bits lo hi) Re bits q := by
    refine ⟨?_, ?_, ?_⟩
    · intro t active o bound al nz
      rw [poolWords t active o bound al] at nz ⊢
      rcases h.core.stage2.tag t active o bound al nz with ⟨tag, outside⟩ | ⟨tag, held⟩ | ⟨tag, member, level, size⟩
      · refine Or.inl ⟨tag, fun member => ?_⟩
        rcases rootCases member with ⟨y, hy, m, asid, cap⟩ | new
        · exact outside (oldRoot hy cap).1
        · have reach := VsReach.root0 (Hr := ∅) (Lv := Lv) active bound al nz tag
          exact offNotNew (off1' reach) highKind new
      · refine Or.inr (Or.inl ⟨tag, ?_⟩)
        rw [h.highRoots] at held
        obtain ⟨y, hy, m, asid, cap⟩ := held
        obtain ⟨member, same⟩ := keepCap hy cap (fun e => by cases e) (fun _ _ _ _ e => by cases e)
        exact ⟨y, member, m, asid, same⟩
      · have reach := S2Reach.root (Re := Re) (bits := bits) active bound al tag
        exact Or.inr (Or.inr ⟨tag, teKeep reach member, level, size⟩)
    · intro R member
      obtain ⟨y, hy, m, asid, cap⟩ := member
      exact headers y hy R m asid cap
    · intro t member reach level o bound al edge
      have before := reach2.mp reach
      rw [words2 before o bound al] at edge ⊢
      obtain ⟨target, next⟩ := h.core.stage2.desc t member.1 before level o bound al edge
      exact ⟨teKeep (S2Reach.step before level bound al edge) target, next⟩
  have typedHeap : TeH H' (s1aRtTe H' Te bits lo hi) Re bits n :=
    fun t member => ⟨member.2.1, (h.core.heap t member.1).2⟩
  have routes : S1aRouteFacts st H' (s1aRtSlots OS1 dev nt us aligned win) (s1aRtPt Pt lo hi aligned nt us win) Pp
      (s1aRtTb Tb Pt lo hi aligned nt us win) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtTe H' Te bits lo hi) Kt (s1aRtLv Lv aligned nt us win) Re bits n q :=
    ⟨lookup, rootBacked, typedHeap, exactPaths, capRefs, rootSlots, rfl, highLink, highObj, ept, pageObj, closed⟩
  have ksb : L.ksb q = L.ksb s := E.ksb
  exact {
    core := ⟨lookup, routes.recoverWalk heap' kinds, rootBacked,
      by rw [ksb, pools]; exact stage1, by rw [pools]; exact stage2, typedHeap⟩
    place := by rw [ksb, pools]; exact place
    poolCaps := poolCaps
    capRefs := capRefs
    paths := exactPaths
    pageTables := fun y hy t m a v cap =>
      keptSub (tables.1 y hy t m a v cap)
    footprint := footprint
    pageObjects := pageObj
    nativeRoots := fun x hx t m a cap => by
      rcases tableCap hx cap (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨xo, before⟩ | ⟨j, hj, _, new⟩
      · obtain ⟨found, placed⟩ := h.nativeRoots x xo t m a before
        have after := E.old found ⟨x, xo, before ▸ RngKeyA.pml4 t m a,
          by rw [before, ptrA_pml4]; exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩⟩
        have outside := after.2
        change t.val + 4096 ≤ lo ∨ hi ≤ t.val at outside
        exact ⟨after.1, offSub ⟨placed, outside⟩⟩
      · obtain ⟨type, rfl, _⟩ := newCapA_pml4 hn new.symm
        have fresh : bjA aligned (zA nt.val us) j ∈ s1aNewT aligned nt us win 8 := ⟨type, j, hj, rfl⟩
        obtain ⟨z, _, _, native, found, _⟩ := E.newT (Or.inl rfl) fresh
        obtain rfl := native rfl
        exact ⟨found, Or.inl (Or.inr fresh)⟩
    eptRoots := ept
    highObjects := highObj
    highHeaders := headers
    highLink := highLink
    highRoots := rfl
    highFootprint := highGran
    kernelTables := ⟨fun t member => by
        have outside := (kernelOff member).2
        exact Or.inl ⟨h.kernelTables.1 member, h.place.tables (h.kernelTables.1 member), outside⟩,
      fun t member => (kernelOff member).1⟩
    kernelClosed := closed
    rootSlots := rootSlots }

end S1aRtIn

end Fl4ProofsA64.P1.W7.R.ST
