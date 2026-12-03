/-
P1 (aarch64): old objects, new objects and capability provenance at a Retype creation end.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2RetypeFrame
import Fl4ProofsA64.P1.S1aR2RetypeHigh

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 Pt Kt U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- The inputs and the single creation end of one Retype decode. -/
structure S1aRtIn (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS U0 Ac : Set U64) (s : S)
    (ia ie : Nat) (slot p sb fi : U64) (dev : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (H1 H' : Heap) (OS1 : Set U64) (s1 q : S) (lo hi : Nat) (aligned nt us dest off win : U64) : Prop where
  pre : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s (.Untyped p sb fi dev) extra
  place : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot
  sys : SysL st H Cs OS ia ie s
  source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)
  creation : UtEnd st H Cs OS s slot p sb dev H1 H' OS1 s1 q lo hi aligned nt us dest off win
  kept : UtX H H1 lo hi us
  window : win.val = 0 ∨ ∃ reset, UtArgs st s extra slot p sb fi dev reset aligned nt us dest off win
  reset : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s slot = ok (.Ok v)) ∧ lo = p.val ∧
    hi = p.val + 2 ^ sb.val)

/-- The slots at the creation end. -/
abbrev s1aRtSlots (OS1 : Set U64) (dev : Bool) (nt us aligned win : U64) : Set U64 :=
  OS1 ∪ NewSl dev nt us aligned win

namespace S1aRtIn

variable (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

theorem sourceCap : capA st s slot = .Untyped p sb fi dev :=
  okinj ((capA_eq s slot).symm.trans E.source)

theorem ksb : L.ksb q = L.ksb s := E.creation.E.fr.1.trans E.creation.w1.1

/-- An object holding the target of a live range-keyed cap survives the reset and the creation. -/
theorem old {t : U64} {k : HKind} (obj : H t = some k)
    (held : ∃ y ∈ OS, RngKeyA (capA st s y) ∧ InObj t k (ptrA (capA st s y))) :
    H' t = some k ∧ (t.val + 2 ^ k.bits ≤ lo ∨ hi ≤ t.val) := by
  have survive : H1 t = some k := by
    rcases E.reset with same | ⟨ram, ⟨v, childless⟩, low, high⟩
    · exact same.symm ▸ obj
    rcases E.kept.kept t k obj with kept | ⟨above, below⟩
    · exact kept
    obtain ⟨y, hy, key, inside⟩ := held
    obtain ⟨_, _, tree, _, _⟩ := E.sys.sys.stz.1.1.tree
    have source := E.sourceCap
    rw [ram] at source
    cases v
    have outside := cdt.ensure_no_children.noKey E.place.os tree.utRangeOrd E.sys.sys.stz.1.2.1
      E.place.src source childless y hy key
    unfold InObj at inside
    exact (outside (by omega)).elim
  exact ⟨E.creation.grow t k survive, E.creation.hole t k survive⟩

/-- A kernel table survives the creation. -/
theorem kernel (sep : S1aKtUt st OS Kt s) {t : U64} (member : t ∈ Kt) (obj : H t = some (.other 12)) :
    H' t = some (.other 12) ∧ (t.val + 4096 ≤ lo ∨ hi ≤ t.val) :=
  E.creation.kernelTables E.kept E.reset E.sourceCap sep member obj

/-- The object of every owned VSpace word survives, off the hole. -/
theorem owner (sep : S1aKtUt st OS Kt s) {b : U64} (own : S1aRetypeWordOwner st H OS Kt s b) :
    ∃ t k, H t = some k ∧ InObj t k b ∧ H' t = some k ∧ (t.val + 2 ^ k.bits ≤ lo ∨ hi ≤ t.val) := by
  obtain ⟨t, k, obj, inside, kernel | ⟨y, hy, key, ptr⟩⟩ := own
  · obtain ⟨member, rfl⟩ := kernel
    exact ⟨t, _, obj, inside, E.kernel sep member obj⟩
  · refine ⟨t, k, obj, inside, E.old obj ⟨y, hy, key, ?_⟩⟩
    rw [ptr]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩

/-- A placed table whose base word is owned stays outside the hole. -/
theorem tableOff (sep : S1aKtUt st OS Kt s) (footprint : PtHG H Pt) {t : U64} (member : t ∈ Pt)
    (own : S1aRetypeWordOwner st H OS Kt s t) : t ∈ PtOffR Pt lo hi := by
  obtain ⟨_, base, z, object, low, high⟩ := footprint t member
  obtain ⟨r, k, obj, inside, _, outside⟩ := E.owner sep own
  have same : r = base := by
    by_contra different
    have disjoint := E.place.heap.disj r k base (.other z) obj object different
    unfold InObj at inside
    rw [show HKind.bits (.other z) = z from rfl] at disjoint
    generalize k.bits = width at disjoint inside
    generalize (2 : Nat) ^ z = Z at disjoint high
    generalize (2 : Nat) ^ width = K at disjoint inside
    omega
  subst base
  rw [obj] at object
  obtain rfl := Option.some.inj object
  refine ⟨member, ?_⟩
  simp only [HKind.bits] at outside
  generalize (2 : Nat) ^ z = Z at outside high
  omega

/-- Every non-null capability other than an Untyped at the end is a kept one or a fresh one. -/
theorem capAt {x : U64} (member : x ∈ s1aRtSlots OS1 dev nt us aligned win) {c : capability.Cap}
    (cap : capA st q x = c) (nonnull : c ≠ .Null) (other : ∀ a b d e, c ≠ .Untyped a b d e) :
    (x ∈ OS ∧ x ≠ slot ∧ capA st s x = c) ∨
      (∃ j, j < win.val ∧ x = djA dest off j ∧ c = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) := by
  have fit : (L.ksb q).val + 788736 ≤ 2 ^ 64 := by
    rw [E.ksb]
    exact E.sys.ly.ksw
  rcases member with member | member
  · have source : x ≠ slot := by
      rintro rfl
      obtain ⟨index, write⟩ := E.creation.E.src
      exact other _ _ _ _ (cap.symm.trans write)
    by_cases new : ∃ j, j < win.val ∧ x = djA dest off j
    · obtain ⟨j, hj, rfl⟩ := new
      exact Or.inr ⟨j, hj, rfl, cap.symm.trans (E.creation.E.new j hj)⟩
    · refine Or.inl ⟨E.creation.os x member, source, ?_⟩
      rw [← cap, E.creation.E.keep x member source (fun j hj eq => new ⟨j, hj, eq⟩),
        E.creation.k1 x member source]
  · exact (nonnull (cap.symm.trans ((E.creation.freshN E.kept fit).null x member))).elim

/-- Every non-null capability apart from the source is kept. -/
theorem capKeep {y : U64} (member : y ∈ OS) (nonnull : capA st s y ≠ .Null) (other : y ≠ slot) :
    y ∈ s1aRtSlots OS1 dev nt us aligned win ∧ capA st q y = capA st s y :=
  let ⟨kept, cap⟩ := E.creation.capFwd member nonnull other
  ⟨Or.inl kept, cap⟩

/-- A destination slot of the batch holds the fresh capability. -/
theorem newSlot {j : Nat} (hj : j < win.val) :
    djA dest off j ∈ s1aRtSlots OS1 dev nt us aligned win ∧
      capA st q (djA dest off j) = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev :=
  ⟨Or.inl (E.creation.dO j hj), E.creation.E.new j hj⟩

/-- A new table or root has an exact aligned object inside the hole. -/
theorem newObj {j : Nat} (hj : j < win.val) (kind : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14) :
    let t := bjA aligned (zA nt.val us) j
    let z := (zA nt.val us).val
    dev = false ∧ (z = 12 ∨ z = 13) ∧ H' t = some (.other z) ∧ t.val % 2 ^ z = 0 ∧
      t.val + 2 ^ z ≤ 2 ^ 64 ∧ lo ≤ t.val ∧ t.val + 2 ^ z ≤ hi := by
  intro t z
  rcases E.window with none | ⟨reset, args⟩
  · omega
  have ram : dev = false := by
    cases h : dev
    · rfl
    · rw [h] at args
      rcases UtArgs.devK args with e | e | e | e <;> omega
  have size : z = 12 ∨ z = 13 := by
    rcases kind with e | e | e | e <;> simp [z, e, zA]
  have typed : H' t = some (.other z) :=
    E.creation.hn ram j hj (.other z) (by rcases kind with e | e | e | e <;> simp [z, e, zA, newKind])
  have align := UtEnd.bjAligned E.pre E.place E.sys E.source E.creation args hj
  have total := E.creation.A.aw.trans E.creation.A.pf
  obtain ⟨value, inside⟩ := bj_facts hj total
  obtain ⟨low, high⟩ := E.creation.whR ram
  refine ⟨ram, size, typed, align, inside.trans total, ?_, inside.trans high⟩
  change lo ≤ (bjA aligned (zA nt.val us) j).val
  omega

/-- Fresh batch positions with equal bases are equal. -/
theorem baseInj {i j : Nat} (hi' : i < win.val) (hj : j < win.val)
    (same : bjA aligned (zA nt.val us) i = bjA aligned (zA nt.val us) j) : i = j := by
  have total := E.creation.A.aw.trans E.creation.A.pf
  have value := congrArg UScalar.val same
  rw [(bj_facts hi' total).1, (bj_facts hj total).1] at value
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel value)

/-- A destination slot of a childless RAM source lies outside the source's region. -/
theorem destOff {j : Nat} (hj : j < win.val) (ram : dev = false)
    (childless : cdt.ensure_no_children st s slot = ok (.Ok ())) :
    (djA dest off j).val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (djA dest off j).val := by
  obtain ⟨z, hz, base, radix, guard, bits, cap, i, index, address⟩ := E.creation.dcv j hj
  have object := (E.sys.cn z hz).1 base radix guard bits cap
  have fit := E.place.heap.fits base _ object
  have small := E.place.heap.lt64 base _ object
  simp only [HKind.bits] at fit small
  have radix64 : radix.val % 64 = radix.val := Nat.mod_eq_of_lt (by omega)
  rw [radix64] at index
  have pow : 2 ^ (radix.val + 5) = 2 ^ radix.val * 32 := by rw [Nat.pow_add]
  have value : (slotIdx base i).val = base.val + 32 * i.val := by
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have source := E.sourceCap
  rw [ram] at source
  have key : RngKeyA (capA st s z) := by
    rw [cap]
    exact ⟨physA_cnode _ _ _ _, rfl, rfl⟩
  have named : ptrA (capA st s z) = base := by
    rw [cap, ptrA_cnode]
  rw [address]
  by_contra overlap
  have off (b : U64) (low : (slotIdx base i).val ≤ b.val) (high : b.val < (slotIdx base i).val + 32) :
      ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) :=
    untypedWordOffNamed E.place E.sys source childless object
      (by unfold InObj; simp only [HKind.bits]; omega) ⟨z, hz, key, named⟩
  have positive := Nat.two_pow_pos sb.val
  by_cases first : p.val ≤ (slotIdx base i).val
  · exact off _ le_rfl (by omega) ⟨first, by omega⟩
  · exact off p (by omega) (by omega) ⟨le_rfl, by omega⟩

/-- Every new HighVSpace root of the batch is initialized. -/
theorem highInit (init : ∀ x ∈ OS, capA st s x = .Null →
      (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
      ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st Kt q t)
    {j : Nat} (hj : j < win.val) (high : nt.val = 14) :
    S1aHighInit st Kt q (bjA aligned (zA nt.val us) j) := by
  have ram := (E.newObj hj (Or.inr (Or.inr (Or.inr high)))).1
  refine init (djA dest off j) (E.creation.os _ (E.creation.dO j hj)) (E.creation.A.dn0 j hj)
    (E.destOff hj ram) _ false 0#u64 ?_
  rw [(E.newSlot hj).2, high]
  simp [newCapA]

end S1aRtIn

end Fl4ProofsA64.P1.W7.R.ST
