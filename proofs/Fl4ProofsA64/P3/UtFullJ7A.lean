/-
P3 (aarch64, A64-P3 Untyped, full-record post): **`J7A` after a creation**, for every object type (`HighVSpace` with
`KTab`).

The page-table set of the new `J7A` is A64 P1's `s1aRtPt`: the old pages off the creation's hole plus the new table
pages (`UtSchedNewA`, `utRtPt_memA`). `S1aR2` at it is P1's `S1aRtIn.r2`; `KTab` holds at the new level function
(a kernel table is off the hole); `VrOK` is proved word by word: an old word's object survives off the hole, a new
word lies in the creation window.

* `UtOffRgA`: at a childless source (the reset's case) `x`'s page is off the source's region.
* `UtJ7SplitA`: the new sets `Z'`, split into old members (off the region if childless) and the new objects.
* **`utRt_j7MadeA`**: `J7A (J7R2A st ar n)` at a creation end (P1's `S1aRtIn`) for every such `Z'`.
* **`utRt_j7SplitA`**: the split holds for `utRtZA` over any old sets `Z0 ⊆ Z` (`Z` itself, or `Z` after a drop) whose
  members are off the region if the source is childless.
* **`utRt_j7TopA`**: P1's creation top at the record's facts, with `HeapKsOff` and either an unchanged state
  (`H`, `OS`, `s`: the old `J7A` holds as it is) or a creation end with `J7A` for every split.

Hypotheses: the decode-site facts of `utRt_p1TopA` (`DecPre`, `SysPlace`, `SymL` [J], `A64FrameMasks` [P],
`ArchTotal` [P]), the old `J7A`, and `HeapKsOff` at the old heap (`JEntA.ko`). No new named premise (`KTab` [P] is
`J7R2A`'s). New definitions and theorems only.
-/
import Fl4ProofsA64.P1.S1aKtRetype
import Fl4ProofsA64.P3.UtFullUbA
import Fl4ProofsA64.P3.UtRtJ7A
import Fl4ProofsA64.P3.UtRtEndA
import Fl4ProofsA64.P3.UtRtPostA
import Fl4ProofsA64.P1.S1aKtRetype
import Fl4ProofsA64.P1.S1aUbW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The page at `x` is off the source's region if the source is childless** (module docstring). -/
def UtOffRgA (st : machine.Store S) [LawfulStore st] (s : S) (slot p sb x : U64) : Prop :=
  (∃ v, cdt.ensure_no_children st s slot = ok (.Ok v)) → x.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val

/-- **The sets after a creation, split into old and new members** (module docstring). -/
structure UtJ7SplitA (st : machine.Store S) [LawfulStore st] (Z Z' : XSetsA) (OS' : Set U64) (s q : S)
    (slot p sb nt us aligned : U64) (win : Nat) : Prop where
  cs : Z'.Cs = Z.Cs
  pp : ∀ x ∈ Z'.Pp, x ∈ Z.Pp ∧ UtOffRgA st s slot p sb x
  s1 : ∀ x ∈ Z'.S1, (x ∈ Z.S1 ∧ UtOffRgA st s slot p sb x) ∨ x ∈ UtSchedNewA nt us aligned win
  t2 : ∀ x ∈ Z'.T2, (x ∈ Z.T2 ∧ UtOffRgA st s slot p sb x) ∨ x ∈ UtSchedNewA nt us aligned win
  x : ∀ r ∈ Z'.X, (r ∈ Z.X ∧ UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64)) ∨
    (r ∈ UtSchedNewA nt us aligned win ∧ wa r 4096#u64 ∈ UtSchedNewA nt us aligned win)
  y : ∀ r ∈ Z'.Y, (r ∈ Z.Y ∧ UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64)) ∨
    (r ∈ UtSchedNewA nt us aligned win ∧ wa r 4096#u64 ∈ UtSchedNewA nt us aligned win)
  v : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ UtOffRgA st s slot p sb v) ∨
    (nt.val = 12 ∧ ∃ j < win, v = bjA aligned (zA nt.val us) j)
  vcc : VcCap st Z'.V OS' q

/-- A new table page names its type. -/
theorem utSchedNew_typeA {nt us aligned : U64} {win : Nat} {x : U64} (h : x ∈ UtSchedNewA nt us aligned win) :
    (nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14) ∧ 0 < win := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨?_, by omega⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- **P1's footprint after a Retype**: the old pages off the hole and the new table pages. -/
theorem utRtPt_memA {Pt : Set U64} {lo hi : Nat} {aligned nt us win x : U64} :
    x ∈ s1aRtPt Pt lo hi aligned nt us win ↔ x ∈ PtOffR Pt lo hi ∨ x ∈ UtSchedNewA nt us aligned win.val := by
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl h
    · obtain ⟨t, j, hj, e⟩ := h
      refine Or.inr ⟨j, hj, ?_⟩
      rcases t with t | t
      · exact Or.inl ⟨Or.inr t, e⟩
      · exact Or.inr (Or.inr ⟨t, Or.inl e⟩)
    · obtain ⟨b, ⟨t, j, hj, e⟩, h⟩ := h
      refine Or.inr ⟨j, hj, Or.inr (Or.inl ⟨t, ?_⟩)⟩
      rcases h with h | ⟨-, h⟩
      · exact Or.inl (h.trans e)
      · exact Or.inr (e ▸ h)
    · obtain ⟨t, j, hj, e⟩ := h
      exact Or.inr ⟨j, hj, Or.inl ⟨Or.inl t, e⟩⟩
    · obtain ⟨b, ⟨t, j, hj, e⟩, h⟩ := h
      refine Or.inr ⟨j, hj, Or.inr (Or.inr ⟨t, ?_⟩)⟩
      rcases h with h | ⟨-, h⟩
      · exact Or.inl (h.trans e)
      · exact Or.inr (e ▸ h)
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    rcases h with ⟨t | t, e⟩ | ⟨t, e⟩ | ⟨t, e⟩
    · exact Or.inl (Or.inr ⟨t, j, hj, e⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl t, j, hj, e⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨_, ⟨t, j, hj, rfl⟩, ?_⟩))
      exact e.imp id fun e => ⟨rfl, e⟩
    · refine Or.inr ⟨_, ⟨t, j, hj, rfl⟩, ?_⟩
      exact e.imp id fun e => ⟨rfl, e⟩

/-- Two heap objects that hold one word are one. -/
theorem utObj_uniqA {H : Heap} (hH : HeapOK H) {q r b : U64} {k k' : HKind} (h : H q = some k) (h' : H r = some k')
    (a : InObj q k b) (c : InObj r k' b) : r = q ∧ k' = k := by
  have e : r = q := by
    by_contra ne
    have d := hH.disj r k' q k h' h ne
    unfold InObj at a c
    generalize (2 : Nat) ^ k.bits = A at d a
    generalize (2 : Nat) ^ k'.bits = B at d c
    omega
  subst e
  exact ⟨rfl, Option.some.inj (h'.symm.trans h)⟩

end

section made
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

/-- An old object's word survives, off the hole. -/
theorem utEnd_wordKeptA {r b : U64} {k : HKind} (h : H r = some k) (hin : InObj r k b)
    (res : lo ≤ b.val → b.val < hi → H1 = H) : H' r = some k ∧ ¬ (lo ≤ b.val ∧ b.val < hi) := by
  have k1 : H1 r = some k := by
    by_cases g : lo ≤ b.val ∧ b.val < hi
    · rw [res g.1 g.2]; exact h
    · rcases E.kept.kept r k h with a | ⟨a, c⟩
      · exact a
      · unfold InObj at hin
        exact absurd (show lo ≤ b.val ∧ b.val < hi by omega) g
  refine ⟨E.creation.grow r k k1, fun g => ?_⟩
  unfold InObj at hin
  rcases E.creation.hole r k k1 with o | o <;> omega

/-- An old page off the source's region survives, off the hole. -/
theorem utEnd_pageKeptA {Pt : Set U64} (ph : PtHG H Pt) {x : U64} (hx : x ∈ Pt) (off : UtOffRgA st s slot p sb x) :
    x ∈ PtOffR Pt lo hi := by
  obtain ⟨-, r, z, h, a, c⟩ := ph x hx
  have k1 : H1 r = some (.other z) := by
    rcases E.reset with e | ⟨-, v, el, eh⟩
    · rw [e]; exact h
    · rcases E.kept.kept r _ h with g | ⟨g1, g2⟩
      · exact g
      · simp only [HKind.bits] at g2
        rcases off v with o | o <;> omega
  have o := E.creation.hole r _ k1
  simp only [HKind.bits] at o
  exact ⟨hx, by omega⟩

/-- **An old word keeps `om`, `sg` and `sc`** in the grown heap. -/
theorem utEnd_oldWordA {b : U64} (om : b ∈ H.omega) (res : lo ≤ b.val → b.val < hi → H1 = H) :
    b ∈ H'.omega ∧ (b ∉ H.frame → b ∉ H'.frame) ∧
      ((∀ c ∈ H.scs, ¬ InSC c (H.scBits c) b) → ∀ c ∈ H'.scs, ¬ InSC c (H'.scBits c) b) ∧
      ¬ (lo ≤ b.val ∧ b.val < hi) := by
  obtain ⟨al, r, k, h, kk, hin⟩ := om
  obtain ⟨h', out⟩ := utEnd_wordKeptA E h hin res
  have hH' := E.heapOK
  refine ⟨⟨al, r, k, h', kk, hin⟩, fun nf f => nf ?_, fun nsc c hc ic => ?_, out⟩
  · obtain ⟨-, r2, k2, h2, kk2, hin2⟩ := f
    obtain ⟨e1, e2⟩ := utObj_uniqA hH' h' h2 hin hin2
    subst e1 e2
    exact ⟨al, r2, k2, h, kk2, hin⟩
  · obtain ⟨z, hz⟩ := hc
    rw [Heap.scBits_eq hz] at ic
    have ic' : InObj c (.sc z) b := ic
    obtain ⟨e1, e2⟩ := utObj_uniqA hH' h' hz hin ic'
    subst e1 e2
    refine nsc c ⟨z, h⟩ ?_
    rw [Heap.scBits_eq h]
    exact ic

/-- A new table page lies in the window, hence in the hole and in the source's region; the source is RAM. -/
theorem utEnd_newPageA {x : U64} (hx : x ∈ UtSchedNewA nt us aligned win.val) :
    dev = false ∧ aligned.val ≤ x.val ∧ x.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
      lo ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ hi ∧ p.val ≤ aligned.val ∧
      aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := by
  obtain ⟨ty, pos⟩ := utSchedNew_typeA hx
  have ram := (E.newObj pos ty).1
  have fit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := E.creation.A.aw.trans E.creation.A.pf
  obtain ⟨a, b⟩ := utSchedNew_inWinA fit x hx
  obtain ⟨c, d⟩ := E.creation.whR ram
  exact ⟨ram, a, b, c, d, E.creation.A.pa, E.creation.A.aw⟩

/-- A RAM source's region is off the kernel-state block. -/
theorem utEnd_ksRegionA (ram : dev = false) :
    (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := by
  have R := UtDecP.of_live E.pre E.sys.sys E.place E.source E.sys.ln E.sys.vr E.sys.ly
  subst ram
  exact (R.stz.2.2 slot R.src p sb fi R.cap).2

/-- **The user words are off a creation window** (childless: off the whole region; else the window is above the free
index). -/
theorem utEnd_ubWinA {Ub : Set U64} (K : S1aCapCol st H OS Ub s) (al : ∀ b ∈ Ub, Aligned b) (ram : dev = false)
    (pos : 0 < win.val) : ∀ b ∈ Ub, ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
  intro b hb g
  have R := UtDecP.of_live E.pre E.sys.sys E.place E.source E.sys.ln E.sys.vr E.sys.ly
  obtain ⟨reset, args⟩ := E.window.resolve_left (by omega)
  have ar := UtArgs.arithA R.ty R.ext R.cap R.utv args
  have cap : capA st s slot = .Untyped p sb fi false := ram ▸ E.sourceCap
  have aw := E.creation.A.aw
  have pa := E.creation.A.pa
  by_cases ch : ∃ v, cdt.ensure_no_children st s slot = ok (.Ok v)
  · obtain ⟨⟨⟩, ch⟩ := ch
    exact E.sys.offNoCh E.place.os K.uf al E.place.src cap ch b hb (by omega)
  · have nr : reset = false := by
      cases reset
      · rfl
      obtain ⟨x, -, -, idx, dep, val, -, -, -, -, iff, -⟩ := args
      exact absurd (iff.mp rfl) ch
    subst nr
    have lo' := ar.2.2.2.1
    simp only [Bool.false_eq_true, ite_false] at lo'
    exact (E.sys.userOffFr.toUb K.uf al).1 slot E.place.src p sb fi cap b hb (by omega)

/-- **`J7A` at a creation end** (module docstring). -/
theorem utRt_j7MadeA {A : Type} {ar : machine.Arch A} {Z Z' : XSetsA} {Ub Pt Pp Tb Hr Te Kt Vc'' : Set U64}
    {Lv Re bits : U64 → Nat} {n : U64} {σ' : Fl4SpecA64.State Unit} {m' : Fl4SpecA64.McState}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt)
    (C : S1aArmCol st H Cs OS Z.V Ub s) (K : S1aCapCol st H OS Ub s) (al : ∀ b ∈ Ub, Aligned b)
    (sched : ∀ x, SchedPageA st Z OS s x → x ∈ Pt)
    (apart : ∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (kt : KTab ar Kt Lv)
    (pools : PoolNamed st (s1aRtSlots OS1 dev nt us aligned win) q)
    (C' : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc'' Ub q)
    (K' : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win) Ub q)
    (devs : DevFrAl st (s1aRtSlots OS1 dev nt us aligned win) q)
    (hic : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q)
    (R2 : S1aR2 st H' (s1aRtSlots OS1 dev nt us aligned win) (s1aRtPt Pt lo hi aligned nt us win) Pp
      (s1aRtTb Tb Pt lo hi aligned nt us win) (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtTe H' Te bits lo hi) Kt (s1aRtLv Lv aligned nt us win) Re bits n q)
    (hcs : Cs = Z.Cs) (F : UtJ7SplitA st Z Z' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val)
    -- record edit #5: the user words, and the kernel-table levels
    (frub : FrUb st Ub OS s) (vcub : ∀ b, VcW Z.V b → b ∉ Ub) {KLv : U64 → Nat} (ktab : KTab ar Kt KLv)
    (hik : S1aHiK st OS Kt KLv s)
    (words : ∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem q b = L.mem s b)
    (init1 : ∀ x ∈ OS, capA st s x = .Null →
      (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
      ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st (Kt1 ar) q t) :
    J7A st (J7R2A st ar n) Z' H' (s1aRtSlots OS1 dev nt us aligned win) q σ' m' := by
  have hH' := E.heapOK
  have ksb : L.ksb q = L.ksb s := E.ksb
  have ksw := E.sys.ly.ksw
  -- an old VCPU of the new set
  have oldV {v : U64} (hv : v ∈ Z.V) (off : UtOffRgA st s slot p sb v) :
      H' v = some (.other 12) ∧ ∀ b : U64, v.val ≤ b.val → b.val < v.val + 4096 → ¬ (lo ≤ b.val ∧ b.val < hi) := by
    have hv12 := C.vh v hv
    have k1 : H1 v = some (.other 12) := by
      rcases E.reset with e | ⟨-, w, el, eh⟩
      · rw [e]; exact hv12
      · rcases E.kept.kept v _ hv12 with g | ⟨g1, g2⟩
        · exact g
        · simp only [HKind.bits] at g2
          rcases off w with o | o <;> omega
    refine ⟨E.creation.grow v _ k1, fun b a c => ?_⟩
    have o := E.creation.hole v _ k1
    simp only [HKind.bits] at o
    omega
  -- a new VCPU
  have newV {v : U64} (hv : nt.val = 12 ∧ ∃ j < win.val, v = bjA aligned (zA nt.val us) j) :
      dev = false ∧ H' v = some (.other 12) ∧
        ∀ b : U64, v.val ≤ b.val → b.val < v.val + 4096 →
          (lo ≤ b.val ∧ b.val < hi) ∧ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
    obtain ⟨e12, j, hj, rfl⟩ := hv
    have ram : dev = false := by
      obtain ⟨reset, args⟩ := E.window.resolve_left (show ¬ win.val = 0 by omega)
      cases h : dev
      · rfl
      · rw [h] at args
        rcases UtArgs.devK args with g | g | g | g <;> omega
    have ez : (zA nt.val us).val = 12 := by rw [e12]; simp [zA]
    have kd : newKind nt.val us.val = some (.other 12) := by rw [e12]; simp [newKind]
    have obj := E.creation.hn ram j hj _ kd
    have pos := (utEnd_bjA E.creation hj).1
    have step : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at step
    rw [ez] at step pos
    obtain ⟨c, d⟩ := E.creation.whR ram
    have aw := E.creation.A.aw
    have pa := E.creation.A.pa
    rw [ez] at d aw
    exact ⟨ram, obj, fun b x y => by omega⟩
  -- a frame word of the new slots is an old user word, or a word of a new frame in the window
  have newFr : ∀ b ∈ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q, b ∈ Ub ∨
      (dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
        (nt.val ≠ 8 ∧ nt.val ≠ 11 ∧ nt.val ≠ 12 ∧ nt.val ≠ 13 ∧ nt.val ≠ 14) ∧
        ∃ r z, H' r = some (.other z) ∧ r.val ≤ b.val ∧ b.val < r.val + 2 ^ z) := by
    rintro b ⟨bal, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, b1, b2⟩
    rcases E.capAt hy hc (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨yo, -, was⟩ | ⟨j, hj, -, new⟩
    · exact Or.inl (frub y yo ptr size rights x1 x2 x3 x4 was bits hb b bal b1 b2)
    have h := new.symm
    have ram := newCapA_frame_dev E.creation.A.hn h
    obtain ⟨-, kind⟩ := newCapA_frame E.creation.A.hn h
    obtain ⟨eptr, ebits⟩ := newCapA_frame_z E.creation.A.hn h hb
    have obj := E.creation.hn ram j hj _ (kind bits hb)
    have pos := (utEnd_bjA E.creation hj).1
    have step : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at step
    rw [eptr] at b1 b2
    have b2' := b2
    rw [ebits] at b2'
    have ty : nt.val ≠ 8 ∧ nt.val ≠ 11 ∧ nt.val ≠ 12 ∧ nt.val ≠ 13 ∧ nt.val ≠ 14 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at h <;> simp [newCapA] at h
    exact Or.inr ⟨ram, by omega, by omega, ty, _, _, obj, b1, b2⟩
  -- the words of an old table page or of the ASID table
  have old {b : U64} (hb : VsR (L.ksb s) Pt b) (res : lo ≤ b.val → b.val < hi → H1 = H) :
      Aligned b ∧ b ∈ H'.omega ∧ b ∉ H'.frame ∧ (∀ c ∈ H'.scs, ¬ InSC c (H'.scBits c) b) ∧
        ¬ InOS (s1aRtSlots OS1 dev nt us aligned win) b ∧ ¬ VcW Z'.V b ∧
        b ∉ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q ∧
        ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b := by
    obtain ⟨om, sg, sc, out⟩ := utEnd_oldWordA E (vr.om b hb) res
    have nub : b ∉ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q := by
      rintro (u | fw)
      · exact vr.ub b hb u
      rcases newFr b fw with u | ⟨ram, a1, a2, -⟩
      · exact vr.ub b hb u
      obtain ⟨c1, c2⟩ := E.creation.whR ram
      exact out (by omega)
    refine ⟨vr.al b hb, om, sg (vr.sg b hb), sc (vr.sc b hb), ?_, ?_, nub, vr.ks b hb⟩
    · rintro ⟨y, (hy | hy), a, c⟩
      · exact vr.os b hb ⟨y, E.creation.os y hy, a, c⟩
      · obtain ⟨ram, j, hj, i, ty, e⟩ := hy
        have posj := (utEnd_bjA E.creation hj).1
        have step : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at step
        have size : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by
          rcases ty with ⟨t, hi7⟩ | ⟨t, hin⟩
          · have : (zA nt.val us).val = 12 := by rw [t]; simp [zA]
            rw [this]; omega
          · have : (zA nt.val us).val = us.val + 5 := by
              have u := E.kept.us64
              rw [t]
              simp [zA]
              scalar_tac
            rw [this, Nat.pow_add]; omega
        obtain ⟨c1, c2⟩ := E.creation.whR ram
        exact out (by omega)
    · rintro ⟨v, hv, o, ho, h8, e⟩
      rcases F.v v hv with ⟨vo, off⟩ | nv
      · exact vr.vc b hb ⟨v, vo, o, ho, h8, e⟩
      · obtain ⟨-, obj, inw⟩ := newV nv
        have fit := hH'.fits v _ obj
        simp only [HKind.bits] at fit
        have bv : b.val = v.val + o.val := by rw [e]; exact wadd_val (by omega)
        exact out (inw b (by omega) (by omega)).1
  have kept : ∀ b, VsR (L.ksb s) (PtOffR Pt lo hi) b → VsR (L.ksb s) Pt b ∧ (lo ≤ b.val → b.val < hi → H1 = H) := by
    rintro b (⟨x, hx, o, ho, h8, e⟩ | a)
    · refine ⟨Or.inl ⟨x, hx.1, o, ho, h8, e⟩, fun c d => ?_⟩
      have fit := h.footprint.fit E.place.heap x hx.1
      have bv : b.val = x.val + o.val := by rw [e]; exact wadd_val (by omega)
      rcases hx.2 with g | g <;> omega
    · refine ⟨Or.inr a, fun c d => ?_⟩
      rcases E.reset with e | ⟨ram, -, el, eh⟩
      · exact e
      obtain ⟨o, o1, o2, -, e⟩ := a
      have bv : b.val = (L.ksb s).val + o.val := by rw [e]; exact wadd_val (by omega)
      rcases utEnd_ksRegionA E ram with r | r <;> omega
  have all : ∀ b, VsR (L.ksb s) (s1aRtPt Pt lo hi aligned nt us win) b →
        Aligned b ∧ b ∈ H'.omega ∧ b ∉ H'.frame ∧ (∀ c ∈ H'.scs, ¬ InSC c (H'.scBits c) b) ∧
          ¬ InOS (s1aRtSlots OS1 dev nt us aligned win) b ∧ ¬ VcW Z'.V b ∧
          b ∉ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q ∧
          ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b := by
      intro b hb
      have split : VsR (L.ksb s) (PtOffR Pt lo hi) b ∨
          ∃ x ∈ UtSchedNewA nt us aligned win.val, ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa x o := by
        rcases hb with ⟨x, hx, o, ho⟩ | a
        · rcases utRtPt_memA.mp hx with g | g
          · exact Or.inl (Or.inl ⟨x, g, o, ho⟩)
          · exact Or.inr ⟨x, g, o, ho⟩
        · exact Or.inl (Or.inr a)
      rcases split with g | ⟨x, hx, o, ho, h8, e⟩
      · obtain ⟨a, b'⟩ := kept b g
        exact old a b'
      obtain ⟨ram, a1, a2, l1, l2, r1, r2⟩ := utEnd_newPageA E hx
      obtain ⟨xal, r, z, obj, rl, rh⟩ := R2.footprint x (utRtPt_memA.mpr (Or.inr hx))
      have fit := hH'.fits r _ obj
      simp only [HKind.bits] at fit
      have bv : b.val = x.val + o.val := by rw [e]; exact wadd_val (by omega)
      have bal : Aligned b := by
        show b.val % 8 = 0
        omega
      have hin : InObj r (.other z) b := ⟨by omega, by simp only [HKind.bits]; omega⟩
      obtain ⟨om, sg⟩ := HeapOK.otherW hH' obj bal hin.1 hin.2
      have win' : aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by omega
      obtain ⟨ty, pos⟩ := utSchedNew_typeA hx
      have nub : b ∉ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q := by
        rintro (u | fw)
        · exact utEnd_ubWinA E K al ram pos b u win'
        rcases newFr b fw with u | ⟨-, -, -, ty', -⟩
        · exact utEnd_ubWinA E K al ram pos b u win'
        omega
      refine ⟨bal, om, sg, fun c hc ic => ?_, ?_, ?_, nub, fun o' ho' e' => ?_⟩
      · obtain ⟨z', hz⟩ := hc
        rw [Heap.scBits_eq hz] at ic
        have ic' : InObj c (.sc z') b := ic
        cases (utObj_uniqA hH' obj hz hin ic').2
      · rintro ⟨y, (hy | hy), c, d⟩
        · have slotw := E.creation.os1.slot y hy
          have yfit := E.creation.os1.fit y hy
          have yal : y.val % 8 = 0 := slotw.1
          have b8 : b.val % 8 = 0 := bal
          have ov : (⟨BitVec.ofNat 64 (b.val - y.val)⟩ : U64).val = b.val - y.val := by
            show (BitVec.ofNat 64 (b.val - y.val)).toNat = _
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          have w := slotw.2 ⟨BitVec.ofNat 64 (b.val - y.val)⟩ (by rw [ov]; omega) (by rw [ov]; omega)
          have eb : wa y ⟨BitVec.ofNat 64 (b.val - y.val)⟩ = b := by
            apply UScalar.eq_of_val_eq
            rw [wadd_val (by rw [ov]; have := b.hBounds; scalar_tac), ov]
            omega
          rw [eb] at w
          have off1 {r' : U64} {k : HKind} (h1 : H1 r' = some k) (i : InObj r' k b) : False := by
            unfold InObj at i
            rcases E.creation.hole r' k h1 with g | g <;> omega
          rcases w with ⟨t, ht, K', hK, e'⟩ | ⟨⟨-, r', k, h1, -, i⟩, -⟩
          · have tf := E.creation.hp1.fits t _ ht
            have tbits : 224 ≤ 2 ^ (HKind.tcb).bits := by simp [HKind.bits]
            have : b.val = t.val + K'.val := by rw [e']; exact wadd_val (by omega)
            exact off1 ht ⟨by omega, by omega⟩
          · exact off1 h1 i
        · obtain ⟨-, j, -, i, t, -⟩ := hy
          rcases t with ⟨t, -⟩ | ⟨t, -⟩ <;> omega
      · rintro ⟨v, hv, o', ho', h8', e'⟩
        rcases F.v v hv with ⟨vo, off⟩ | ⟨e12, -⟩
        · obtain ⟨obj', out⟩ := oldV vo off
          have vf := hH'.fits v _ obj'
          simp only [HKind.bits] at vf
          have : b.val = v.val + o'.val := by rw [e']; exact wadd_val (by omega)
          exact out b (by omega) (by omega) (by omega)
        · omega
      · have : b.val = (L.ksb s).val + o'.val := by rw [← e']; exact wadd_val (by omega)
        rcases utEnd_ksRegionA E ram with k | k <;> omega
  have vr' : VrOK H'.omega H'.frame H'.scs H'.scBits (s1aRtSlots OS1 dev nt us aligned win) Z'.V
      (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q) (L.ksb q) (s1aRtPt Pt lo hi aligned nt us win) := by
    rw [ksb]
    exact ⟨fun b hb => (all b hb).1, fun b hb => (all b hb).2.1, fun b hb => (all b hb).2.2.1,
      fun b hb => (all b hb).2.2.2.1, fun b hb => (all b hb).2.2.2.2.1, fun b hb => (all b hb).2.2.2.2.2.1,
      fun b hb => (all b hb).2.2.2.2.2.2.1, fun b hb => (all b hb).2.2.2.2.2.2.2⟩
  have vh : VcH H' Z'.V := fun v hv =>
    (F.v v hv).elim (fun g => (oldV g.1 g.2).1) (fun g => (newV g).2.1)
  have apart' : ∀ b, VcW Z'.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb q) o ≠ b := by
    rintro b ⟨v, hv, o', ho', h8', e'⟩ o ho
    rw [ksb]
    rcases F.v v hv with ⟨vo, -⟩ | nv
    · exact apart b ⟨v, vo, o', ho', h8', e'⟩ o ho
    · obtain ⟨ram, obj, inw⟩ := newV nv
      have vf := hH'.fits v _ obj
      simp only [HKind.bits] at vf
      have bv : b.val = v.val + o'.val := by rw [e']; exact wadd_val (by omega)
      intro e
      have : b.val = (L.ksb s).val + o.val := by rw [← e]; exact wadd_val (by omega)
      have g := (inw b (by omega) (by omega)).2
      rcases utEnd_ksRegionA E ram with k | k <;> omega
  -- the page inclusion
  have inOld {x : U64} (g : SchedPageA st Z OS s x) (off : UtOffRgA st s slot p sb x) :
      x ∈ s1aRtPt Pt lo hi aligned nt us win :=
    utRtPt_memA.mpr (Or.inl (utEnd_pageKeptA E h.footprint (sched x g) off))
  have inNew {x : U64} (g : x ∈ UtSchedNewA nt us aligned win.val) : x ∈ s1aRtPt Pt lo hi aligned nt us win :=
    utRtPt_memA.mpr (Or.inr g)
  have sched' : ∀ x, SchedPageA st Z' (s1aRtSlots OS1 dev nt us aligned win) q x →
      x ∈ s1aRtPt Pt lo hi aligned nt us win := by
    intro x hx
    unfold SchedPageA at hx
    rcases hx with m | m | m | m | ⟨r, m, e⟩ | m | ⟨r, m, e⟩ | ⟨u, hu, c⟩
    · exact inOld (Or.inl (F.pp x m).1) (F.pp x m).2
    · exact (F.s1 x m).elim (fun g => inOld (Or.inr (Or.inl g.1)) g.2) inNew
    · exact (F.t2 x m).elim (fun g => inOld (Or.inr (Or.inr (Or.inl g.1))) g.2) inNew
    · exact (F.x x m).elim (fun g => inOld (Or.inr (Or.inr (Or.inr (Or.inl g.1)))) g.2.1) (fun g => inNew g.1)
    · rcases F.x r m with g | g
      · exact inOld (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, g.1, e⟩))))) (e ▸ g.2.2)
      · exact inNew (e ▸ g.2)
    · exact (F.y x m).elim (fun g => inOld (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g.1)))))) g.2.1)
        (fun g => inNew g.1)
    · rcases F.y r m with g | g
      · exact inOld (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, g.1, e⟩))))))) (e ▸ g.2.2)
      · exact inNew (e ▸ g.2)
    have shape : capA st q u ≠ .Null ∧ ∀ a b d e, capA st q u ≠ .Untyped a b d e := by
      rcases c with ⟨_, _, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c, -⟩ | ⟨_, _, c, -⟩ <;> rw [c] <;>
        exact ⟨(fun e => by cases e), (fun _ _ _ _ e => by cases e)⟩
    rcases E.capAt hu rfl shape.1 shape.2 with ⟨uo, -, same⟩ | ⟨j, hj, -, new⟩
    · rw [← same] at c
      have g : SchedPageA st Z OS s x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, uo, c⟩))))))
      have xp := sched x g
      have fit := h.footprint.fit E.place.heap x xp
      refine utRtPt_memA.mpr (Or.inl ⟨xp, ?_⟩)
      rcases c with ⟨m, a, v, c⟩ | ⟨m, a, c⟩ | ⟨a, v, c⟩ | ⟨r, a, v, c, e⟩ | ⟨r, a, c, e⟩
      · exact E.namedOff h uo (Or.inl ⟨m, a, v, c⟩)
      · exact E.namedOff h uo (Or.inr (Or.inl ⟨m, a, c⟩))
      · exact E.namedOff h uo (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, c⟩))))
      · obtain ⟨obj, gr⟩ := h.eptRoots u uo _ _ _ _ _ c
        obtain ⟨z, -, ho, -, out⟩ := E.tableObj h uo (k := (2, r)) (by rw [c]; rfl)
        rw [obj] at ho
        cases ho
        have rf := E.place.heap.fits r _ obj
        simp only [HKind.bits] at rf
        have xv : x.val = r.val + 4096 := by rw [e]; exact wadd_val (by change r.val + 4096 < 2 ^ 64; omega)
        simp only at out
        omega
      · exact E.namedOff h uo (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, _, _, c, e⟩))))
    · rw [new] at c
      obtain ⟨c1, c2, c3, c4⟩ := utNewCap_schedA E.creation.A.hn (bjA aligned (zA nt.val us) j) us dev
      refine inNew ⟨j, hj, ?_⟩
      rcases c with ⟨_, _, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨r, _, _, c, e⟩ | ⟨r, _, c, e⟩
      · obtain ⟨a, b⟩ := c1 _ _ _ _ c
        exact Or.inl ⟨Or.inr a, b⟩
      · obtain ⟨a, b⟩ := c2 _ _ _ c
        exact Or.inl ⟨Or.inl a, b⟩
      · obtain ⟨a, b⟩ := c3 _ _ _ _ _ c
        exact Or.inr (Or.inl ⟨a, Or.inl b⟩)
      · obtain ⟨a, b⟩ := c3 _ _ _ _ _ c
        exact Or.inr (Or.inl ⟨a, Or.inr (b ▸ e)⟩)
      · obtain ⟨a, b⟩ := c4 _ _ _ c
        exact Or.inr (Or.inr ⟨a, Or.inr (b ▸ e)⟩)
  have kt' : KTab ar Kt (s1aRtLv Lv aligned nt us win) := by
    refine ⟨fun a i e hi' he h3 => ?_⟩
    obtain ⟨m, lv⟩ := kt.l0 a i e hi' he h3
    refine ⟨m, ?_⟩
    have out := (E.kernel sep m (h.kernelTables.2 _ m)).2
    unfold s1aRtLv
    rw [ite_eq_right, lv]
    intro new
    obtain ⟨z, -, h13, -, -, -, -, low, high⟩ := E.newT (Or.inr (Or.inr (Or.inr rfl))) new
    have wide : (2 : Nat) ^ z = 8192 := by rw [h13 rfl]; norm_num
    omega
  have sep' : S1aKtUt st (s1aRtSlots OS1 dev nt us aligned win) Kt q :=
    E.creation.s1aKtUt E.kept E.sys.ly.ksw E.sourceCap sep
  -- the grown user words
  have ksuN : ∀ b ∈ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q,
      b.val < (L.ksb q).val ∨ (L.ksb q).val + 788736 ≤ b.val := by
    rintro b (u | fw)
    · exact C'.kb.ksU b u
    rcases newFr b fw with u | ⟨ram, a1, a2, -⟩
    · exact C'.kb.ksU b u
    have aw := E.creation.A.aw
    have pa := E.creation.A.pa
    rw [ksb]
    rcases utEnd_ksRegionA E ram with k | k <;> omega
  have ntN : NtOffU H' (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q) := by
    rintro b (u | fw) n0 hn ⟨c1, c2⟩
    · exact C'.nt b u n0 hn ⟨c1, c2⟩
    rcases newFr b fw with u | ⟨-, -, -, -, r, z, obj, r1, r2⟩
    · exact C'.nt b u n0 hn ⟨c1, c2⟩
    have i1 : InObj r (.other z) b := ⟨r1, by simpa only [HKind.bits] using r2⟩
    have i2 : InObj n0 .ntfn b := ⟨c1, by simpa [HKind.bits] using c2⟩
    cases (utObj_uniqA hH' obj hn i1 i2).2
  have poolN : UbPoolT st (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q) q := by
    intro i nz b hb ⟨c1, c2⟩
    have v := AtOff.v i
    have inPp := R2.core.stage1.tbl (AtOff i) v.1 v.2.1 v.2.2 nz
    have inPt := R2.place.pools inPp
    have obj := pool_of_poolObj C'.case.pobj nz
    have fit := hH'.fits _ _ obj
    have al12 := hH'.align _ _ obj
    simp only [HKind.bits] at fit al12
    have bal : b.val % 8 = 0 := by
      rcases hb with u | fw
      · exact al b u
      · exact fw.1
    generalize he : L.mem q (wa (L.ksb q) (AtOff i)) = e at c1 c2 inPt fit al12
    have ov : (⟨BitVec.ofNat 64 (b.val - e.val)⟩ : U64).val = b.val - e.val := by
      show (BitVec.ofNat 64 (b.val - e.val)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := b.hBounds; scalar_tac)
    have eb : b = wa e ⟨BitVec.ofNat 64 (b.val - e.val)⟩ := by
      apply UScalar.eq_of_val_eq
      rw [wadd_val (by rw [ov]; have := b.hBounds; scalar_tac), ov]
      omega
    have vsr : VsR (L.ksb s) (s1aRtPt Pt lo hi aligned nt us win) b :=
      Or.inl ⟨e, inPt, _, by rw [ov]; omega, by rw [ov]; omega, eb⟩
    exact (all b vsr).2.2.2.2.2.2.1 hb
  have C'' : S1aArmCol st H' Z'.Cs (s1aRtSlots OS1 dev nt us aligned win) Z'.V
      (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q) q := by
    rw [F.cs, ← hcs]
    exact ⟨C'.case, ⟨C'.kb.ks, C'.kb.ksIn, C'.kb.slotKs, ksuN, C'.kb.hT⟩, ntN, poolN, vh⟩
  have K'' : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win)
      (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q) q :=
    ⟨fun b hb => hb.elim (K'.uf b) (fun fw => fw.2), K'.uo, K'.fo⟩
  have frub' : FrUb st (Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q)
      (s1aRtSlots OS1 dev nt us aligned win) q :=
    fun y hy ptr size rights x1 x2 x3 x4 hc bits hb b bal b1 b2 =>
      Or.inr ⟨bal, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, b1, b2⟩
  have al' : ∀ b ∈ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q, Aligned b :=
    fun b hb => hb.elim (al b) (fun fw => fw.1)
  have vcub' : ∀ b, VcW Z'.V b → b ∉ Ub ∪ FrameWords st (s1aRtSlots OS1 dev nt us aligned win) q := by
    rintro b ⟨v, hv, o', ho', h8', e'⟩ hb
    rcases F.v v hv with ⟨vo, off⟩ | nv
    · obtain ⟨obj', out⟩ := oldV vo off
      have vf := hH'.fits v _ obj'
      simp only [HKind.bits] at vf
      have bv : b.val = v.val + o'.val := by rw [e']; exact wadd_val (by omega)
      have nu : b ∉ Ub := vcub b ⟨v, vo, o', ho', h8', e'⟩
      rcases hb with u | fw
      · exact nu u
      rcases newFr b fw with u | ⟨ram, a1, a2, -⟩
      · exact nu u
      obtain ⟨c1, c2⟩ := E.creation.whR ram
      exact out b (by omega) (by omega) (by omega)
    · obtain ⟨ram, obj, -⟩ := newV nv
      obtain ⟨e12, j, hj, ev⟩ := nv
      have vf := hH'.fits v _ obj
      simp only [HKind.bits] at vf
      have bv : b.val = v.val + o'.val := by rw [e']; exact wadd_val (by omega)
      have ez : (zA nt.val us).val = 12 := by rw [e12]; simp [zA]
      have pos := (utEnd_bjA E.creation hj).1
      have step : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at step
      rw [← ev] at pos
      rw [ez] at step pos
      have win' : aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
        rw [ez]; omega
      rcases hb with u | fw
      · exact utEnd_ubWinA E K al ram (by omega) b u win'
      rcases newFr b fw with u | ⟨-, -, -, ty', -⟩
      · exact utEnd_ubWinA E K al ram (by omega) b u win'
      omega
  have hiK' : S1aHiK st (s1aRtSlots OS1 dev nt us aligned win) Kt KLv q :=
    E.hiK h hik words init1 (Kt1.sub ktab)
  exact ⟨_, _, vr', pools, C'', K'', F.vcc, devs, hic, sched', apart', frub', al', vcub',
    _, _, _, _, _, _, _, _, R2, sep', kt', KLv, ktab, hiK'⟩

/-- **The split for the assembly's sets** (`utRtZA` over old sets `Z0` inside `Z`; module docstring). `vc0`: the
caps at the decode's start name VCPUs of `Z0`. -/
theorem utRt_j7SplitA {Z Z0 : XSetsA} {G' : MdbGhostA} {Tn Cn Vn : Set U64}
    (cs : Z0.Cs = Z.Cs) (pp : Z0.Pp ⊆ Z.Pp) (s1' : Z0.S1 ⊆ Z.S1) (t2 : Z0.T2 ⊆ Z.T2) (x : Z0.X ⊆ Z.X)
    (y : Z0.Y ⊆ Z.Y) (v : Z0.V ⊆ Z.V)
    (off : ∀ r, (r ∈ Z0.Pp ∨ r ∈ Z0.S1 ∨ r ∈ Z0.T2 ∨ r ∈ Z0.V) → UtOffRgA st s slot p sb r)
    (off2 : ∀ r, (r ∈ Z0.X ∨ r ∈ Z0.Y) → UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64))
    (vc0 : VcCap st Z0.V OS s)
    (hVn : ∀ r ∈ Vn, nt.val = 12 ∧ r ∈ utBasesA aligned (zA nt.val us) win.val)
    (hVn12 : nt.val = 12 → ∀ r ∈ utBasesA aligned (zA nt.val us) win.val, r ∈ Vn) :
    UtJ7SplitA st Z (utRtZA Z0 G' nt us aligned win.val Tn Cn Vn) (s1aRtSlots OS1 dev nt us aligned win) s q
      slot p sb nt us aligned win.val where
  cs := cs
  pp r h := ⟨pp h, off r (Or.inl h)⟩
  s1 r h := by
    rcases h with h | ⟨t, j, hj, e⟩
    · exact Or.inl ⟨s1' h, off r (Or.inr (Or.inl h))⟩
    · exact Or.inr ⟨j, hj, Or.inl ⟨t, e⟩⟩
  t2 r h := Or.inl ⟨t2 h, off r (Or.inr (Or.inr (Or.inl h)))⟩
  x r h := by
    rcases h with h | ⟨t, j, hj, e⟩
    · exact Or.inl ⟨x h, off2 r (Or.inl h)⟩
    · exact Or.inr ⟨⟨j, hj, Or.inr (Or.inl ⟨t, Or.inl e⟩)⟩, ⟨j, hj, Or.inr (Or.inl ⟨t, Or.inr (e ▸ rfl)⟩)⟩⟩
  y r h := by
    rcases h with h | ⟨t, j, hj, e⟩
    · exact Or.inl ⟨y h, off2 r (Or.inr h)⟩
    · exact Or.inr ⟨⟨j, hj, Or.inr (Or.inr ⟨t, Or.inl e⟩)⟩, ⟨j, hj, Or.inr (Or.inr ⟨t, Or.inr (e ▸ rfl)⟩)⟩⟩
  v r h := by
    rcases h with h | h
    · exact Or.inl ⟨v h, off r (Or.inr (Or.inr (Or.inr h)))⟩
    · exact Or.inr (hVn r h)
  vcc := by
    intro u hu r hc
    rcases E.capAt hu hc (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨uo, -, old⟩ | ⟨j, hj, -, new⟩
    · exact Or.inl (vc0 u uo r old)
    · obtain ⟨e12, e⟩ := utNewCap_vcpuA new.symm
      exact Or.inr (hVn12 e12 r ⟨j, hj, e⟩)

end made

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **P1's creation top at the record's facts, with `J7A`** (module docstring). -/
theorem utRt_j7TopA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {H : Heap} {Z : XSetsA}
    {OS U Ac Pp0 Tb0 : Set U64} {Lv0 : U64 → Nat} {ia ie : Nat} {s : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : U64}
    (I : SysInvA st H Z.Cs OS U Ac Pp0 Tb0 Lv0 ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot) (Y : SymL st H Z.Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s)
    (J : J7A st (J7R2A st ar n) Z H OS s σ m) (ko : HeapKsOff H (L.ksb s)) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' Ub : Set U64), ArmQIVAt st H Z.Cs OS ia ie s H' OS' Vn q ∧ TabKeep st s q ∧
        Vc'' ⊆ Z.V ∪ Vn ∧ VcCap st Vc'' OS' q ∧ S1aArmCol st H' Z.Cs OS' Vc'' Ub q ∧ S1aCapCol st H' OS' Ub q ∧
        HeapKsOff H' (L.ksb s) ∧ DevFrAl st OS' q ∧ HiCap511 st OS' q ∧
        ((H' = H ∧ OS' = OS ∧ q = s) ∨
          ∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Z.Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            OS' = s1aRtSlots OS1 dev nt us aligned win ∧
            ∀ (Z' : XSetsA) (σ' : Fl4SpecA64.State Unit) (m' : Fl4SpecA64.McState),
              UtJ7SplitA st Z Z' OS' s q slot p sb nt us aligned win.val →
                J7A st (J7R2A st ar n) Z' H' OS' q σ' m') ⦄ := by
  obtain ⟨Pt, Ub0, vr0, pools, C0, K0, vc, frame, hic0, sched, apart, frub, alub, vcub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits,
    h, sep, kt, KLv, ktab, hik⟩ := J
  have vr := utAlUb_vrA vr0
  have C := utAlUb_colA C0
  have K := utAlUb_capA K0
  have al := utAlUb_alA Ub0
  have B := I.sysl
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.s1aRtVJH hA D P B Y hcap hfm vr pools C K al vc a lbl len buf
      (fun H' O q => (H' = H ∧ O = OS ∧ q = s ∧ HeapKsOff H' (L.ksb s) ∧ DevFrAl st O q ∧
          (HrW st (HvRt st OS s) s q → HiCap511 st O q)) ∨
        ∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
          S1aRtIn st H Z.Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
          O = s1aRtSlots OS1 dev nt us aligned win ∧ HeapKsOff H' (L.ksb s) ∧ DevFrAl st O q ∧
          (HrW st (HvRt st OS s) s q → HiCap511 st O q))
      (Or.inl ⟨rfl, rfl, rfl, ko, frame, fun _ => hic0⟩) ?_)
    (WP.spec_and (untyped.decode.keepOwnedVsWords hA D P B hcap hfm vr sep a lbl len buf)
      (WP.spec_and (untyped.decode.tabK hA D P B hcap hfm vr a lbl len buf)
        (WP.spec_and (untyped.decode.keepActivePaths hA D P B hcap hfm vr h sep a lbl len buf)
          (WP.spec_and (untyped.decode.newHighInit hA kt D P B hcap hfm a lbl len buf)
            (WP.spec_and (untyped.decode.keepOldHi hA D P B hcap hfm vr h.footprint
              (show HvPt st Pt OS s from fun y hy t mp asid cap =>
                h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, mp, asid, cap⟩, Or.inl rfl⟩)
              a lbl len buf) (untyped.decode.newHighInit hA (Kt1.ktab ktab) D P B hcap hfm a lbl len buf))))))) ?_
  · intro H1 H' OS1 s1 q lo hi aligned nt us dest off win E X window reset init
    have rt : S1aRtIn st H Z.Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win :=
      ⟨D, P, B, hcap, E, X, window, reset⟩
    exact Or.inr ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, rfl, E.heapKsOff X offState ko,
      UtEnd.devFrN D P B hcap E X window frame, fun keep => E.hiCap511 X B.ly.ksw init keep hic0⟩
  · rintro ⟨_, q, _⟩ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, made⟩, words, writes, ⟨roots, paths⟩, fresh, keep, fresh1⟩
    have after : SysL st H' Z.Cs OS' ia ie q := h1.1
    obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
    rcases made with ⟨eH, eO, eq, ks', devs, hic⟩ | ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, eO, ks', devs, hic⟩
    · exact ⟨H', OS', Vn, Vc', _, h1, h2, h3, h4, h5, h6, ks', devs, hic keep, Or.inl ⟨eH, eO, eq⟩⟩
    refine ⟨H', OS', Vn, Vc', _, h1, h2, h3, h4, h5, h6, ks', devs, hic keep,
      Or.inr ⟨H1, OS1, s1, lo, hi, aligned, nt, us, dest, off, win, rt, eO, fun Z' σ' m' F => ?_⟩⟩
    subst eO
    have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ h => h
    have tables := UtEnd.ptCapHG D P B hcap rt.creation rt.kept rt.window rt.reset h.pageTables h.footprint
    have R2 := rt.r2 h sep words tab roots paths fresh kinds after.sys.fr (hic keep) ks' tables
    exact utRt_j7MadeA rt vr C K al sched apart h sep kt (h1.2.2.2.2.2.2.1 pools) h5 h6 devs (hic keep) R2 rfl F
      (utAlUb_frA frub) (fun b hb m => vcub b hb m.1) ktab hik words fresh1

end top

end Fl4ProofsA64.P3
