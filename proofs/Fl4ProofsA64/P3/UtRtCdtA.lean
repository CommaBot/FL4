/-
P3 (aarch64, A64-P3 Untyped W5): **the derivation tree after a Retype, and `CdtRelA`** (lead 01:47Z, item 2).

* `utPA` / `utGA`: the ghost after the first `i` inserts — each destination's parent is the untyped slot, inserted
  into its chain (A64 P1's `insG`).
* **`utRetype_treeXA`**: after a non-reset Retype, FL4's tree is `TreeA` at exactly that ghost (P1's `treeG`, which
  hides it), and the revocable bits: set on every destination, kept elsewhere.
* `utEnd_newSlotZeroA`: a new CNode's or TCB's slot words are zero (`CrtE.zero`, `DbgX`).
* **`utEnd_cdtRelA`**: `CdtRelA` at the new typed heap, at FL4's final state against the spec's `cdt` and
  original-cap updates (`utRtBody_invA`).

Hypotheses: the record's `hsub` / `hnul` (closure item A) at the creation's start, the spec / FL4 slot
correspondence, `hcdtfree` / `horigfree` (no spec CDT or original bit at a new address, `SpecFreeA`'s shape), and
the untyped slot revocable (`UtRev`). No named premise.
-/
import Fl4ProofsA64.P3.UtRtCapsA
import Fl4ProofsA64.P1.MdbUZL
import Fl4ProofsA64.P1.MdbTreeR
import Fl4ProofsA64.P3.EntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The parent map after the first `i` inserts. -/
def utPA (src : U64) (dslot : Nat → U64) (par0 : U64 → Option U64) (i : Nat) : U64 → Option U64 := fun x =>
  if ∃ j < i, x = dslot j then some src else par0 x

/-- The chains after the first `i` inserts. -/
def utGA (src : U64) (dslot : Nat → U64) (G0 : List (List U64)) : Nat → List (List U64)
  | 0 => G0
  | i + 1 => insG src (dslot i) (utGA src dslot G0 i)

theorem utPA_zero (src : U64) (dslot : Nat → U64) (par0 : U64 → Option U64) : utPA src dslot par0 0 = par0 := by
  funext x
  unfold utPA
  rw [ite_eq_right]
  rintro ⟨j, hj, -⟩
  exact Nat.not_lt_zero j hj

theorem utPA_succ (src : U64) (dslot : Nat → U64) (par0 : U64 → Option U64) (i : Nat) :
    Function.update (utPA src dslot par0 i) (dslot i) (some src) = utPA src dslot par0 (i + 1) := by
  funext x
  by_cases h : x = dslot i
  · subst h
    rw [Function.update_self]
    unfold utPA
    rw [ite_eq_left ⟨i, by omega, rfl⟩]
  · rw [Function.update_of_ne h]
    unfold utPA
    refine if_congr ⟨fun ⟨j, hj, e⟩ => ⟨j, by omega, e⟩, fun ⟨j, hj, e⟩ => ⟨j, ?_, e⟩⟩ rfl rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
    · exact g
    · exact absurd e h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {T Ω Sg : Set U64}

/-- The loop invariant at the explicit ghost (P1's `LoopA` with its ghosts named, and the revocable bits). -/
def UtLoopA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (G0 : List (List U64))
    (par0 : U64 → Option U64) (s1 : S) (src : U64) (dslot : Nat → U64) (cj : Nat → capability.Cap) (s : S)
    (i : Nat) : Prop :=
  MdbLk st OS (utGA src dslot G0 i) s ∧ Fl4Proofs.P3.Mdb.MdbOK (utPA src dslot par0 i) (utGA src dslot G0 i) ∧
    src ∈ (utGA src dslot G0 i).flatten ∧
    (∀ x ∈ OS, (∀ j, j < i → x ≠ dslot j) → capA st s x = capA st s1 x) ∧
    (∀ j, j < i → capA st s (dslot j) = cj j) ∧
    (∀ y x, Fl4Proofs.P3.Mdb.Desc (utPA src dslot par0 i) y x ↔ Fl4Proofs.P3.Mdb.Desc par0 y x ∨
      ∃ j, j < i ∧ y = dslot j ∧ (x = src ∨ Fl4Proofs.P3.Mdb.Desc par0 src x)) ∧
    (∀ y ∈ OS, (∀ j, j < i → y ≠ dslot j) → L.mem s (wa y 24#u64) &&& RVB = L.mem s1 (wa y 24#u64) &&& RVB) ∧
    (∀ j, j < i → L.mem s (wa (dslot j) 24#u64) &&& RVB = RVB)

variable {OS : Set U64} {G0 : List (List U64)} {par0 : U64 → Option U64} {s1 : S} {src : U64} {dslot : Nat → U64}
  {cj : Nat → capability.Cap}

/-- A step writing no `OS` word keeps the invariant. -/
theorem UtLoopA.keep (_ : OSOK T Ω Sg OS) {s s' : S} {i : Nat} (h : UtLoopA st OS G0 par0 s1 src dslot cj s i)
    (hdO : ∀ j, j < i → dslot j ∈ OS) (k : OSKeep st OS s s') : UtLoopA st OS G0 par0 s1 src dslot cj s' i := by
  have hw : ∀ y ∈ OS, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy => (k y hy).2.2.2
  obtain ⟨hM, hT, hs, h1, h2, h3, h4, h5⟩ := h
  refine ⟨hM.keep (fun x hx => ⟨(k x hx).2.2.1, (k x hx).2.2.2⟩) (fun x hx => by rw [k.capA hx]), hT, hs, fun x hx hn => (k.capA hx).trans (h1 x hx hn),
    fun j hj => (k.capA (hdO j hj)).trans (h2 j hj), h3, fun y hy hn => by rw [hw y hy]; exact h4 y hy hn,
    fun j hj => by rw [hw _ (hdO j hj)]; exact h5 j hj⟩

theorem UtLoopA.step (hO : OSOK T Ω Sg OS) {s : S} {i w : Nat} (hi : i < w)
    (h : UtLoopA st OS G0 par0 s1 src dslot cj s i) (hdO : ∀ j, j < w → dslot j ∈ OS)
    (hdn : ∀ j, j < w → capA st s1 (dslot j) = .Null) (hdc : ∀ j, j < w → obj.sext48 (dslot j) = ok (dslot j))
    (hinj : ∀ j l, j < w → l < w → dslot j = dslot l → j = l) (hsn : ∀ j, j < w → src ≠ dslot j)
    (hwf : ∀ j, j < w → CapRt.EncWf (cj j)) (hcn : ∀ j, j < w → cj j ≠ .Null) :
    cdt.insert_new_cap st s src (dslot i) (cj i) ⦃ s' => UtLoopA st OS G0 par0 s1 src dslot cj s' (i + 1) ⦄ := by
  obtain ⟨hM, hT, hs, h1, h2, h3, h4, h5⟩ := h
  have hne : ∀ j, j < i → dslot i ≠ dslot j := fun j hj e => by
    have := hinj i j hi (by omega) e; omega
  have hd0 : capA st s (dslot i) = .Null := by rw [h1 _ (hdO i hi) hne]; exact hdn i hi
  have dG : dslot i ∉ (utGA src dslot G0 i).flatten := fun hm => ((hM.members _).1 hm).2 hd0
  have hsOS : src ∈ OS := ((hM.members src).1 hs).1
  have hN := (MdbLk.nxG hO hM hs).2
  refine WP.spec_mono (spec_andL (cdt.insert_new_cap.lkT hO hM hT hs (hdO i hi) hd0 (hdc i hi) (hwf i hi) (hcn i hi))
    (cdt.insert_new_cap.rvb hO hsOS (hdO i hi) (hsn i hi) (hwf i hi) hN)) ?_
  rintro s' ⟨⟨hM', hT', ed, ek⟩, rk, rd⟩
  rw [utPA_succ] at hT'
  refine ⟨hM', hT', ?_, fun x hx hn => ?_, fun j hj => ?_, fun y x => ?_, fun y hy hn => ?_, fun j hj => ?_⟩
  · refine (hM'.members src).2 ⟨hsOS, ?_⟩
    rw [ek src hsOS (hsn i hi)]; exact ((hM.members src).1 hs).2
  · rw [ek x hx (hn i (by omega))]; exact h1 x hx fun j hj => hn j (by omega)
  · by_cases hji : j = i
    · subst hji; exact ed
    · rw [ek _ (hdO j (by omega)) (fun e => hji (hinj j i (by omega) hi e))]; exact h2 j (by omega)
  · have hpd : ∀ z, utPA src dslot par0 i z ≠ some (dslot i) := fun z e => dG (hT.par_mem z _ e).2
    have hdn' : utPA src dslot par0 i (dslot i) = none := by
      cases e : utPA src dslot par0 i (dslot i) with
      | none => rfl
      | some q => exact absurd (hT.par_mem _ q e).1 dG
    have hsrcd : ∀ x, Fl4Proofs.P3.Mdb.Desc (utPA src dslot par0 i) src x ↔
        Fl4Proofs.P3.Mdb.Desc par0 src x := fun x => by
      rw [h3]
      constructor
      · rintro (h | ⟨j, hj, e, -⟩)
        · exact h
        · exact absurd e (hsn j (by omega))
      · exact Or.inl
    rw [← utPA_succ, desc_upd_src hpd hdn' (hsn i hi), h3, hsrcd]
    constructor
    · rintro ((h | ⟨j, hj, e, hx⟩) | ⟨e, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, e, hx⟩
      · exact Or.inr ⟨i, by omega, e, hx⟩
    · rintro (h | ⟨j, hj, e, hx⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hji : j = i
        · subst hji; exact Or.inr ⟨e, hx⟩
        · exact Or.inl (Or.inr ⟨j, by omega, e, hx⟩)
  · rw [rk y hy (hn i (by omega))]
    exact h4 y hy fun j hj => hn j (by omega)
  · by_cases hji : j = i
    · subst hji; exact rd
    · rw [rk _ (hdO j (by omega)) (fun e => hji (hinj j i (by omega) hi e))]; exact h5 j (by omega)

/-- **FL4's tree after a non-reset Retype, at the explicit ghost.** -/
theorem utRetype_treeXA (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hT : TreeA st OS G par s) (a : A) {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS)
    (hcs : capA st s src = .Untyped p sb fi dev) (nt us dcn off len base : U64) (device : Bool) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hfi : fi.val < 2 ^ sb.val) (hA : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    {Zq : S → Nat → Prop}
    (hCOZ : ∀ (s' : S) (a' : A) (j : Nat), j < len.val → Zq s' j →
      objects.create_object st ar s' a' nt (bjA base (zA nt.val us) j) us device ⦃ r =>
        r.1 = newCapA nt.val (bjA base (zA nt.val us) j) us device ∧ OSKeep st OS s' r.2.1 ∧ Zq r.2.1 (j + 1) ⦄)
    (hZW : ∀ (s1 s2 : S) (j : Nat), Zq s1 j → WritesIn st s1 s2 (W7.CapW T Ω Sg) → Zq s2 j)
    (hZ0 : ∀ s1 : S, WritesIn st s s1 (fun b => b = src ∨ b = wa src 8#u64) → Zq s1 0)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => r.1 = .Ok () ∧
      TreeA st OS (utGA src (djA dcn off) G len.val) (utPA src (djA dcn off) par len.val) r.2.1 ∧
      (∀ y ∈ OS, (∀ j, j < len.val → y ≠ djA dcn off j) → revA (L.mem r.2.1) y = revA (L.mem s) y) ∧
      (∀ j, j < len.val → revA (L.mem r.2.1) (djA dcn off j) = true) ⦄ := by
  have hU := hT.ut
  have hM := hT.lk
  set z := zA nt.val us with hzdef
  have hk1 : 1 ≤ 2 ^ z.val := Nat.one_le_two_pow
  obtain ⟨-, -, hpfit⟩ := ut_rangeA (capA_ut_b hcs) (by
    have := hU.reg src hsrc (by rw [hcs]; exact physA_ut _ _ _ _); rwa [hcs] at this)
  have hsb : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (capA_ut_b hcs)
  have hs0 : capA st s src ≠ .Null := by rw [hcs]; exact fun h => by cases h
  have hsG : src ∈ G.flatten := (hM.members src).2 ⟨hsrc, hs0⟩
  have hsn : ∀ j, j < len.val → src ≠ djA dcn off j := fun j hj e => hs0 (by rw [e]; exact hdn j hj)
  have hwf : ∀ j, j < len.val → CapRt.EncWf (newCapA nt.val (bjA base z j) us device) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) hus
  have hfit : base.val + len.val * 2 ^ z.val ≤ 2 ^ 64 := by omega
  have hdn1 : ∀ s1, RtSrc st s src p sb dev base.val (base.val + len.val * 2 ^ z.val) s1 →
      ∀ j, j < len.val → capA st s1 (djA dcn off j) = .Null := fun s1 h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts hO hsrc
    rw [hc1 _ (hdO j hj) (fun e => hsn j hj e.symm)]; exact hdn j hj
  refine WP.spec_mono (untyped.retype.genJK ar a hcs nt us dcn off len base device hn hz hfit
    (J := fun s1 s' i => UtLoopA st OS G par s1 src (djA dcn off)
      (fun j => newCapA nt.val (bjA base z j) us device) s' i ∧ Zq s' i)
    (K := fun s1 s' i => UtLoopA st OS G par s1 src (djA dcn off)
      (fun j => newCapA nt.val (bjA base z j) us device) s' i ∧ Zq s' (i + 1))
    (fun _ _ s' a' j hj h => WP.spec_mono (hCOZ s' a' j hj h.2) fun r hr =>
      ⟨hr.1, h.1.keep hO (fun l hl => hdO l (by omega)) hr.2.1, hr.2.2⟩)
    (fun s1 h1 s' i hi h => spec_andL
      (UtLoopA.step hO hi h.1 hdO (hdn1 s1 h1) hdc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (cdt.insert_new_cap.zqW hO hZW (hdO i hi)
        (by exact MdbLk.nxG hO h.1.1 h.1.2.2.1) h.2))
    (fun s1 h1 => ?_)) ?_
  · have L0 := h1.lk hO hsrc hM hs0
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      hZ0 s1 (by obtain ⟨-, -, -, -, -, hW⟩ := h1.facts hO hsrc; exact hW)⟩
    rw [utPA_zero]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  rintro r ⟨hok, s1, h1, ⟨hM', hT', -, hF2b, hF2a, hF3, hr1, hr2⟩, -⟩
  obtain ⟨nfi, hnv0, hcs1, hc1, hl, -⟩ := h1.facts hO hsrc
  have hnv : nfi.val = base.val + len.val * 2 ^ z.val - p.val := hnv0 (by omega) (by first | omega | (rw [← hzdef]; omega))
  refine ⟨hok, ⟨hM', hT', ?_⟩, fun y hy hne => ?_, fun j hj => ?_⟩
  swap
  · unfold revA
    rw [show (281474976710656#u64 : U64) = RVB from rfl, hr1 y hy hne, (hl y hy).2]
  swap
  · unfold revA
    rw [show (281474976710656#u64 : U64) = RVB from rfl, hr2 j hj]
    simp [RVB]
  have hbj : ∀ j, j < len.val → (bjA base z j).val = base.val + j * 2 ^ z.val := fun j hj => by
    have : (j + 1) * 2 ^ z.val ≤ len.val * 2 ^ z.val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this
    exact bjA_val (by omega)
  have dG : ∀ j, j < len.val → djA dcn off j ∉ G.flatten := fun j hj hm => ((hM.members _).1 hm).2 (hdn j hj)
  have hR : RetypeDeltaA st OS par (utPA src (djA dcn off) par len.val) s s1 r.2.1 src p sb fi nfi dev base.val
      (2 ^ z.val) len.val (djA dcn off) (fun j => newCapA nt.val (bjA base z j) us device) := by
    refine ⟨hT.parIn, hsrc, hcs, hcs1, hc1, hfi, hA, by rw [hnv]; omega, by omega, hk1,
      fun j _ => newCapA_phys _ _ _ _, fun j hj => ?_, fun j hj => ?_, fun j hj hu => ?_, hdn, hinj,
      fun j hj y => ⟨Fl4Proofs.P3.Mdb.not_desc_of_none ?_,
        Fl4Proofs.P3.Mdb.not_desc_of_no_child fun q e => dG j hj (hT.tree.par_mem q _ e).2⟩,
      hF2a, hF2b, hF3⟩
    · show baseA _ = _
      unfold baseA; rw [newCapA_ptr, hbj j hj]
    · have hjk : (j + 1) * 2 ^ z.val ≤ len.val * 2 ^ z.val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hjk
      have e1 := (newCapA_range hn (bjA base z j) us device hz
        (by rw [hbj j hj, ← hzdef]; omega)).2
      rw [← hzdef, hbj j hj] at e1
      rw [e1]
    · obtain ⟨h0, e⟩ := newCapA_ut hu
      refine ⟨us, device, e, ?_⟩
      rw [hzdef, h0]; simp [zA]
    · cases e : par (djA dcn off j) with
      | none => rfl
      | some q => exact absurd (hT.tree.par_mem _ q e).1 (dG j hj)
  exact hR.utinv hU

end

/-! ## `CdtRelA` -/

open Fl4SpecA64 Fl4Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool} {lo hi : Nat}
  {aligned nt us dest off win : U64}

/-- **A new CNode's or TCB's slot words are zero** (`CrtE.zero`, `DbgX`). -/
theorem utEnd_newSlotZeroA
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {th : TypedHeapA} (hn : nt.val < 15) (hus : us.val < 64) (hc47 : nt.val = 4 → us.val ≤ 47)
    (hal : aligned.val % 8 = 0) {y : U64} (hy : IsSlotA (utRtThA th dev nt us aligned win.val) y)
    (hold : ¬ IsSlotA th y) :
    L.mem s' y = 0#u64 ∧ L.mem s' (wa y 8#u64) = 0#u64 ∧ L.mem s' (wa y 24#u64) = 0#u64 := by
  obtain ⟨q, hq⟩ := hy
  -- the slot's object is new
  have isnew : ∀ k, utRtThA th dev nt us aligned win.val q = some k → th q ≠ some k →
      UtNewA dev nt us aligned win.val q ∧ k = utKindA nt us := fun k h ho => by
    rcases utRtTh_splitA h with ⟨-, o⟩ | n
    · exact absurd o ho
    · exact n
  -- a word of window `j` at offset `o`
  have word : ∀ j, j < win.val → ∀ i o : Nat, o = 32 * i ∨ o = 32 * i + 8 ∨ o = 32 * i + 24 →
      32 * i + 32 ≤ 2 ^ (zA nt.val us).val → (zA nt.val us).val ≤ 52 →
      ∀ w : U64, w.val = (bjA aligned (zA nt.val us) j).val + o → Aligned w ∧
        aligned.val ≤ w.val ∧ w.val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro j hj i o ho hle hz w hw
    obtain ⟨hv, -⟩ := utEnd_bjA U hj
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h8 : j * 2 ^ (zA nt.val us).val % 8 = 0 := by
      have : 8 ∣ 2 ^ (zA nt.val us).val := by
        have h32 : 3 ≤ (zA nt.val us).val := by
          have := U.A.z4
          omega
        exact (Nat.pow_dvd_pow 2 h32)
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left this _)
    rw [hv] at hw
    exact ⟨by show _ % 8 = 0; omega, by omega, by omega⟩
  -- the slot's address and its three words
  have addr : ∀ j, j < win.val → ∀ i : Nat, 32 * i + 32 ≤ 2 ^ (zA nt.val us).val → (zA nt.val us).val ≤ 52 →
      y = slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) →
      y.val = (bjA aligned (zA nt.val us) j).val + 32 * i ∧
        (wa y 8#u64).val = (bjA aligned (zA nt.val us) j).val + (32 * i + 8) ∧
        (wa y 24#u64).val = (bjA aligned (zA nt.val us) j).val + (32 * i + 24) := by
    intro j hj i hle hz ey
    obtain ⟨hv, -⟩ := utEnd_bjA U hj
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 := U.A.aw
    have h3 := U.A.pf
    have hX : 2 ^ (zA nt.val us).val ≤ 2 ^ 52 := Nat.pow_le_pow_right (by norm_num) hz
    have hfit : (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
    have e0 : y.val = (bjA aligned (zA nt.val us) j).val + 32 * i := by
      rw [ey, slotAddrA_sp]
      show ((bjA aligned (zA nt.val us) j).bv + BitVec.ofNat 64 i * 32#64).toNat = _
      have hb : (bjA aligned (zA nt.val us) j).bv.toNat = (bjA aligned (zA nt.val us) j).val := rfl
      have e1 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have e3 : (32#64 : BitVec 64).toNat = 32 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_mul, hb, e1, e3, Nat.mod_eq_of_lt (show i * 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have ewa : ∀ k : U64, k.val < 32 → (wa y k).val = y.val + k.val := fun k hk => by
      rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
    have k8 : (8#u64 : U64).val = 8 := by simp
    have k24 : (24#u64 : U64).val = 24 := by simp
    exact ⟨e0, by rw [ewa _ (by omega), e0, k8]; omega, by rw [ewa _ (by omega), e0, k24]; omega⟩
  rcases hq with ⟨r, hk, i, hi, ey⟩ | ⟨hk, i, hi, ey⟩
  · by_cases ho : th q = some (.cnode r)
    · exact absurd ⟨q, Or.inl ⟨r, ho, i, hi, ey⟩⟩ hold
    obtain ⟨⟨hd, h0, -, j, hj, eq⟩, ek⟩ := isnew _ hk ho
    unfold utKindA at ek
    split_ifs at ek with h1 h4
    cases ek
    have h47 := hc47 h4
    have ez : (zA nt.val us).val = us.val + 5 := by
      rw [zA_valA nt us hn hus]; simp [zOfA, h4, Nat.add_comm]
    have hle : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by
      rw [ez, pow_add]; omega
    rw [eq] at ey
    obtain ⟨a0, a8, a24⟩ := addr j hj i hle (by omega) ey
    have zr : ∀ (w : U64) (o : Nat), o = 32 * i ∨ o = 32 * i + 8 ∨ o = 32 * i + 24 →
        w.val = (bjA aligned (zA nt.val us) j).val + o → L.mem s' w = 0#u64 := fun w o ho hw => by
      obtain ⟨b1, b2, b3⟩ := word j hj i o ho hle (by omega) w hw
      exact U.E.zero hd (by unfold WKA; omega) w b1 b2 b3
    exact ⟨zr y _ (Or.inl rfl) a0, zr _ _ (Or.inr (Or.inl rfl)) a8, zr _ _ (Or.inr (Or.inr rfl)) a24⟩
  · by_cases ho : th q = some .tcb
    · exact absurd ⟨q, Or.inr ⟨ho, i, hi, ey⟩⟩ hold
    obtain ⟨⟨hd, h0, -, j, hj, eq⟩, ek⟩ := isnew _ hk ho
    have h1 : nt.val = 1 := by
      unfold utKindA at ek
      split_ifs at ek with h1 h4
      exact h1
    have ez : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    have hi7 : i < 7 := hi
    have hle : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by
      rw [ez]; omega
    rw [eq] at ey
    obtain ⟨a0, a8, a24⟩ := addr j hj i hle (by omega) ey
    have zr : ∀ (w : U64) (o : Nat), o < 224 → o % 8 = 0 → w.val = (bjA aligned (zA nt.val us) j).val + o →
        L.mem s' w = 0#u64 := fun w o ho h8 hw => by
      have ev : (⟨BitVec.ofNat 64 o⟩ : U64).val = o := by
        show (BitVec.ofNat 64 o).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have ew : w = wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 o⟩ := by
        apply UScalar.eq_of_val_eq
        rw [wa_val, ev, ← hw]
        exact (Nat.mod_eq_of_lt (by have := w.hBounds; simpa using this)).symm
      rw [ew]
      exact (U.X.2.2 j hj h1).2.2.2.2.2 _ (by rw [ev]; exact ho) (by rw [ev]; exact h8)
    exact ⟨zr y _ (by omega) (by omega) a0, zr _ _ (by omega) (by omega) a8, zr _ _ (by omega) (by omega) a24⟩

/-- **`CdtRelA` after the Retype.** -/
theorem utEnd_cdtRelA
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    {th : TypedHeapA} {ksb : U64} (P' : PlaceA (utRtThA th dev nt us aligned win.val) ksb)
    (P : PlaceA th ksb) (hfree : ∀ q, UtNewA dev nt us aligned win.val q → th q = none)
    (hn : nt.val < 15) (hus : us.val < 64) (hc47 : nt.val = 4 → us.val ≤ 47) (hal : aligned.val % 8 = 0)
    (hsub : ∀ y, IsSlotA th y → y ∈ OS1) (hsn : ∀ j, j < win.val → djA dest off j ≠ slot)
    (hnul : ∀ y ∈ OS1, ¬ IsSlotA th y → capA st s1 y = .Null)
    {σ : State Unit} {G : MdbGhostA} (C : CdtRelA st th s1 σ G)
    (hrev : revA (L.mem s1) slot = true)
    (htree : TreeA st OS1 (utGA slot (djA dest off) G.chains win.val) (utPA slot (djA dest off) G.par win.val) s')
    (hr1 : ∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) → revA (L.mem s') y = revA (L.mem s1) y)
    (hr2 : ∀ j, j < win.val → revA (L.mem s') (djA dest off j) = true)
    {srcSlot : CslotPtr} {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hsa : cslotAddrA srcSlot = slot) (habsS : AbsSlotA th srcSlot)
    (habsD : ∀ j (h : j < slots.length), cslotAddrA (slots[j]'h) = djA dest off j ∧ AbsSlotA th (slots[j]'h))
    {σ' : State Unit} (hcdt : ∀ x, σ'.cdt x = if x ∈ slots then some srcSlot else σ.cdt x)
    (horig : ∀ x, σ'.isOriginalCap x = if x ∈ slots then true else σ.isOriginalCap x)
    (hcdtfree : ∀ a, ¬ AbsSlotA th a → AbsSlotA (utRtThA th dev nt us aligned win.val) a → σ.cdt a = none)
    (horigfree : ∀ a, ¬ AbsSlotA th a → AbsSlotA (utRtThA th dev nt us aligned win.val) a →
      σ.isOriginalCap a = false) :
    CdtRelA st (utRtThA th dev nt us aligned win.val) s' σ'
      ⟨utGA slot (djA dest off) G.chains win.val, utPA slot (djA dest off) G.par win.val⟩ := by
  set th' := utRtThA th dev nt us aligned win.val with hth'
  have grow : ∀ q k, th q = some k → th' q = some k := fun q k h => utRtTh_growA hfree h
  have growS : ∀ y, IsSlotA th y → IsSlotA th' y := fun y h => utRt_isSlot_growA hfree h
  have growA : ∀ a, AbsSlotA th a → AbsSlotA th' a := fun a ⟨q, e, h⟩ =>
    ⟨q, e, h.imp (grow q _) (fun ⟨h1, h2⟩ => ⟨grow q _ h1, h2⟩)⟩
  have dstS : ∀ j, j < win.val → IsSlotA th (djA dest off j) := fun j hj => by
    have hj' : j < slots.length := by omega
    obtain ⟨e, ha⟩ := habsD j hj'
    rw [← e]; exact ha.isSlot P
  have dstN : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null := fun j hj =>
    (U.k1 _ (U.dO j hj) (hsn j hj)).trans (U.A.dn0 j hj)
  -- a slot of the new heap that is no old one is no destination, no old tree member
  have newPar : ∀ a, ¬ AbsSlotA th a → AbsSlotA th' a → G.par (cslotAddrA a) = none ∧
      (∀ j, j < win.val → cslotAddrA a ≠ djA dest off j) ∧ a ∉ slots := by
    intro a ho hn'
    have ns : a ∉ slots := fun m => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exact ho (e ▸ (habsD j hj).2)
    refine ⟨?_, fun j hj e => ?_, ns⟩
    · cases h : G.par (cslotAddrA a) with
      | none => rfl
      | some b =>
        obtain ⟨sl, hsl, e⟩ := C.par_slot _ _ h
        exact absurd (cslotAddrA_inj P' (growA _ hsl) hn' e ▸ hsl) ho
    · have hj' : j < slots.length := by omega
      obtain ⟨ed, ha⟩ := habsD j hj'
      exact ho (cslotAddrA_inj P' (growA _ ha) hn' (ed.trans e.symm) ▸ ha)
  -- membership of the destinations
  have memD : ∀ a, AbsSlotA th' a → (a ∈ slots ↔ ∃ j < win.val, cslotAddrA a = djA dest off j) := by
    intro a ha'
    constructor
    · intro m
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exact ⟨j, by omega, e ▸ (habsD j hj).1⟩
    · rintro ⟨j, hj, e⟩
      have hj' : j < slots.length := by omega
      obtain ⟨ed, ha⟩ := habsD j hj'
      have := cslotAddrA_inj P' ha' (growA _ ha) (e.trans ed.symm)
      exact this ▸ List.getElem_mem hj'
  have oldOS : ∀ a, AbsSlotA th a → cslotAddrA a ∈ OS1 := fun a h => hsub _ (h.isSlot P)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the tree over the new typed heap's slots
    have g := htree.grow (OS' := OS1 ∪ {y | IsSlotA th' y}) Set.subset_union_left fun y hy hn1 => by
      have hs : IsSlotA th' y := hy.resolve_left hn1
      have ho : ¬ IsSlotA th y := fun h => hn1 (hsub y h)
      obtain ⟨z0, z8, -⟩ := utEnd_newSlotZeroA U hn hus hc47 hal hs ho
      rw [← capAtA_eq]; exact ut_capAt_zeroA _ _ z0 z8
    refine g.sub (fun y hy => Or.inr hy) fun y hy hno => ?_
    have h1 : y ∈ OS1 := hy.resolve_right hno
    have ho : ¬ IsSlotA th y := fun h => hno (growS y h)
    have ys : y ≠ slot := fun e => ho (by rw [e, ← hsa]; exact habsS.isSlot P)
    have yd : ∀ j, j < win.val → y ≠ djA dest off j := fun j hj e => ho (e ▸ dstS j hj)
    rw [U.E.keep y h1 ys yd]; exact hnul y h1 ho
  · -- `cdt`
    intro a ha'
    show (σ'.cdt a).map cslotAddrA = utPA slot (djA dest off) G.par win.val (cslotAddrA a)
    rw [hcdt]
    unfold utPA
    by_cases m : a ∈ slots
    · rw [ite_eq_left m, ite_eq_left ((memD a ha').1 m), Option.map_some, hsa]
    · rw [ite_eq_right m, ite_eq_right (fun h => m ((memD a ha').2 h))]
      by_cases o : AbsSlotA th a
      · exact C.cdt a o
      · rw [hcdtfree a o ha', (newPar a o ha').1]; rfl
  · -- `cdt_slot`
    intro a q h
    rw [hcdt] at h
    split_ifs at h with m
    · cases h
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exact ⟨growA _ (e ▸ (habsD j hj).2), growA _ habsS⟩
    · obtain ⟨h1, h2⟩ := C.cdt_slot a q h
      exact ⟨growA _ h1, growA _ h2⟩
  · -- `orig`
    intro a ha'
    show σ'.isOriginalCap a = revA (L.mem s') (cslotAddrA a)
    rw [horig]
    by_cases m : a ∈ slots
    · rw [ite_eq_left m]
      obtain ⟨j, hj, e⟩ := (memD a ha').1 m
      rw [e, hr2 j hj]
    · rw [ite_eq_right m]
      by_cases o : AbsSlotA th a
      · rw [C.orig a o, hr1 _ (oldOS a o) fun j hj e => m ((memD a ha').2 ⟨j, hj, e⟩)]
      · have hs : IsSlotA th' (cslotAddrA a) := ha'.isSlot P'
        have ho : ¬ IsSlotA th (cslotAddrA a) := fun h => by
          obtain ⟨sl, hsl, e⟩ := h.absA P
          exact o (cslotAddrA_inj P' (growA _ hsl) ha' e ▸ hsl)
        obtain ⟨-, -, z24⟩ := utEnd_newSlotZeroA U hn hus hc47 hal hs ho
        rw [horigfree a o ha']
        unfold revA
        rw [z24]
        simp
  · -- `par_slot`
    intro a b h
    change utPA slot (djA dest off) G.par win.val a = some b at h
    unfold utPA at h
    split_ifs at h with m
    · obtain ⟨j, hj, e⟩ := m
      have hj' : j < slots.length := by omega
      exact ⟨slots[j]'hj', growA _ (habsD j hj').2, (habsD j hj').1.trans e.symm⟩
    · obtain ⟨sl, hsl, e⟩ := C.par_slot a b h
      exact ⟨sl, growA _ hsl, e⟩
  · -- `prev`
    intro a q h
    change utPA slot (djA dest off) G.par win.val a = some q at h
    unfold utPA at h
    split_ifs at h with m
    · cases h
      rw [hr1 slot U.src fun j hj e => hsn j hj e.symm]
      exact hrev
    · have hq := (C.tree.lk.members q).1 (C.tree.tree.par_mem a q h).2
      rw [hr1 q (hsub q hq.1) fun j hj e => hq.2 (by rw [e]; exact dstN j hj)]
      exact C.prev a q h

end

end

end Fl4ProofsA64.P3
