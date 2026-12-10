/-
P4 (DESIGN.md §9), confidentiality **C3x-B, `capInsert`** (l4v `cap_insert_reads_respects`).

`capInsert newCap src dest` on `State Unit` (`doExtendedOp` is a no-op there): read the source cap (`getCap`), check the destination is empty
(`assert`), maybe write the source slot (`setUntypedCapAsFull`), write the destination slot (`setCap`), update the CDT parent and the original
flag of the destination. `capInsert_decomp` gives the one-run shape (the data read, the two `setCap` results as memberships, the final state in
closed form `capInsertFin`); `setCap_rr` the two-run statement for one `setCap` at a readable object (the written object is a function
of the object read, `CapSlotUpd.det`); `capInsert_rr`: for a source and a destination slot of readable (subject) objects the two runs end
in `ReadsEquiv`/`AffectsEquiv` states.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfExtraTransfer
import Fl4ProofsA64.P4.AcIpcCn
import Fl4ProofsA64.P4.ConfSc
import Fl4ProofsA64.P4.ConfCdt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem tcbCnodeIndex_inj {i j : Nat} (hi : i < 7) (hj : j < 7) (h : tcbCnodeIndex i = tcbCnodeIndex j) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem CapSlotUpd.det {cref : CnodeIndex} {c : Cap} {ko ko1 ko2 : KernelObject} (h1 : CapSlotUpd cref c ko ko1)
    (h2 : CapSlotUpd cref c ko ko2) : ko1 = ko2 := by
  cases ko <;> cases ko1 <;> cases ko2 <;> simp only [CapSlotUpd] at h1 h2 <;> try contradiction
  · obtain ⟨a1, b1, -⟩ := h1
    obtain ⟨a2, b2, -⟩ := h2
    subst a1 a2 b1 b2
    rfl
  · obtain ⟨i, hi, e, rfl⟩ := h1
    obtain ⟨j, hj, e', rfl⟩ := h2
    have := tcbCnodeIndex_inj hi hj (e.symm.trans e')
    subst this
    rfl

theorem CapSlotUpd.nonArch {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko') : NonArch ko' := by
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at h <;> try contradiction
  · obtain ⟨rfl, rfl, -⟩ := h; exact NonArch.cnode _ _
  · obtain ⟨i, -, -, rfl⟩ := h; exact NonArch.tcb _

/-- Two runs of `setCap` at a readable object write the same object. -/
theorem setCap_rr {Z : Type} [StateExt Z] [ExtView Z] (aag : PASA L) (l : L) {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {c : Cap}
    {p : ObjRef} {cref : CnodeIndex} (hp : aag.canRead p) {x y : Unit × State Z}
    (hx : x ∈ ((setCap c (p, cref) : SMonad Z Unit) s).1) (hy : y ∈ ((setCap c (p, cref) : SMonad Z Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨ko, ko', hk, hup, ex⟩ := setCap_mem hx
  obtain ⟨ko2, ko2', hk2, hup2, ey⟩ := setCap_mem hy
  have e := kheap_eq_of_obs hI hA (Or.inl hp)
  rw [hk, hk2] at e
  obtain rfl : ko = ko2 := Option.some.inj e
  obtain rfl : ko2' = ko' := CapSlotUpd.det hup2 hup
  rw [ex, ey]
  exact ⟨hI.write_same p hup.nonArch, hA.write_same p hup.nonArch⟩

/-- The same for `setUntypedCapAsFull`. -/
theorem setUntypedCapAsFull_rr {Z : Type} [StateExt Z] [ExtView Z] (aag : PASA L) (l : L) {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (srcCap newCap : Cap) {p : ObjRef} {cref : CnodeIndex} (hp : aag.canRead p) {x y : Unit × State Z}
    (hx : x ∈ ((setUntypedCapAsFull srcCap newCap (p, cref) : SMonad Z Unit) s).1)
    (hy : y ∈ ((setUntypedCapAsFull srcCap newCap (p, cref) : SMonad Z Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold setUntypedCapAsFull at hx hy
  split at hx
  · rw [if_pos (by assumption)] at hy
    exact setCap_rr aag l hI hA hp hx hy
  · rw [if_neg (by assumption)] at hy
    have e1 := pure_mem hx
    have e2 := pure_mem hy
    rw [e1, e2]
    exact ⟨hI, hA⟩

/-- The state `capInsert` ends in, from the state after the two `setCap`s. -/
def capInsertFin (s6 : State Unit) (src dest : CslotPtr) (srcParent destOriginal : Bool) : State Unit :=
  { s6 with cdt := Function.update s6.cdt dest (if srcParent then some src else s6.cdt src),
            isOriginalCap := Function.update s6.isOriginalCap dest destOriginal }

/-- **One run of `capInsert`**: what it reads, the two `setCap` results (as memberships), the booleans it computes, and the final state. -/
theorem capInsert_decomp {σ : State Unit} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Unit}
    (h : x ∈ ((capInsert newCap src dest : SMonad Unit Unit) σ).1) :
    ∃ srcCap s5 s6 srcParent destOriginal, capsOfState σ src = some srcCap ∧ capsOfState σ dest = some .nullCap ∧
      ((), s5) ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad Unit Unit) σ).1 ∧
      ((), s6) ∈ ((setCap newCap dest : SMonad Unit Unit) s5).1 ∧
      destOriginal = decide (isCapRevocable newCap srcCap) ∧
      srcParent = decide (shouldBeParentOf srcCap (s6.isOriginalCap src) newCap destOriginal) ∧
      x.2 = capInsertFin s6 src dest srcParent destOriginal := by
  unfold capInsert at h
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsrc, e1⟩ := getCap_memC hy1
  simp only at hsrc e1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hold, e3⟩ := getCap_memC hy3
  simp only at hold e3
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have hnull : oldCap = .nullCap := hy4.1
  obtain rfl := hy4.2
  rw [hnull] at hold
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := (show y7 = (s6.isOriginalCap, s6) from hy7)
  subst e7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 := pure_mem hy8
  subst e8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (s6.cdt src, s6) from hy9)
  subst e9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s6.cdt dest, s6) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have e11 := updateCdt_mem hy11
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  obtain ⟨e12, e12'⟩ := doExtendedOp_mem hy12
  have e13 := setOriginal_mem h12
  refine ⟨srcCap, s5, s6, _, _, hsrc, hold, ?_, ?_, rfl, rfl, ?_⟩
  · have : u5 = () := rfl
    subst this; exact hy5
  · have : u6 = () := rfl
    subst this; exact hy6
  · have hs11 := (Prod.mk.inj e11).2
    have hs12 := (Prod.mk.inj e12').2
    have hx : x.2 = _ := congrArg Prod.snd e13
    rw [hx, hs12, hs11]
    cases e12
    rfl

/-- **`capInsert` at readable source and destination slots**: the two runs end in equivalent states. -/
theorem capInsert_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {newCap : Cap} {src dest : CslotPtr} (hsrc : aag.canRead src.1) (hdest : aag.canRead dest.1) {x y : Unit × State Unit}
    (hx : x ∈ ((capInsert newCap src dest : SMonad Unit Unit) s).1) (hy : y ∈ ((capInsert newCap src dest : SMonad Unit Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨p, cref⟩ := src
  obtain ⟨dp, dcref⟩ := dest
  obtain ⟨srcCap, s5, s6, sp, dO, hsc, hdc, h5, h6, hdo, hsp, ex⟩ := capInsert_decomp hx
  obtain ⟨srcCap', t5, t6, sp', dO', hsc', hdc', h5', h6', hdo', hsp', ey⟩ := capInsert_decomp hy
  have hkh : s.kheap p = t.kheap p := kheap_eq_of_obs hI hA (Or.inl hsrc)
  have hcaps : capsOfState s (p, cref) = capsOfState t (p, cref) := by
    unfold capsOfState; simp only [hkh]
  obtain rfl : srcCap = srcCap' := by
    rw [hcaps] at hsc
    exact Option.some.inj (hsc.symm.trans hsc')
  obtain ⟨I5, A5⟩ := setUntypedCapAsFull_rr aag l hI hA srcCap newCap hsrc h5 h5'
  obtain ⟨I6, A6⟩ := setCap_rr aag l I5 A5 hdest h6 h6'
  have eo : s6.isOriginalCap (p, cref) = t6.isOriginalCap (p, cref) := (I6.states _ hsrc).isOriginal (p, cref) rfl
  have ec : s6.cdt (p, cref) = t6.cdt (p, cref) := (I6.states _ hsrc).cdt (p, cref) rfl
  have hdd : dO = dO' := hdo.trans hdo'.symm
  subst hdd
  have hss : sp = sp' := by rw [hsp, hsp', eo]
  subst hss
  rw [ex, ey]
  unfold capInsertFin
  have hr := (I6.cdtUpd_same (dp, dcref) (if sp then some (p, cref) else s6.cdt (p, cref))).origUpd_same (dp, dcref) dO
  have ha := (A6.cdtUpd_same (dp, dcref) (if sp then some (p, cref) else s6.cdt (p, cref))).origUpd_same (dp, dcref) dO
  rw [← ec]
  exact ⟨hr, ha⟩

end

end Fl4ProofsA64.P4
