/-
P4 (DESIGN.md §9), confidentiality **C4, `capInsert` at `Z = DetExt`** (l4v `cap_insert_reads_respects`, with `cdt_list`).

`ConfCapInsert.capInsert_rr` is the `State Unit` statement (no child lists); here `doExtendedOp (capInsertExt ..)` rewrites the child lists of the source slot, the
destination slot and **both parents** (`insL`). `capInsert_rr` below: for source and destination in one readable label whose CDT parents are in that label
(`CdtParentSame`, from `cdt_same_label`), the two runs end in `ReadsEquiv`/`AffectsEquiv` states.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCNodeMove

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem setUntypedCapAsFull_cdt {σ σ' : State DetExt} {srcCap newCap : Cap} {slot : CslotPtr}
    (h : ((), σ') ∈ ((setUntypedCapAsFull srcCap newCap slot : SMonad DetExt Unit) σ).1) : σ'.cdt = σ.cdt ∧ σ'.exst = σ.exst := by
  unfold setUntypedCapAsFull at h
  split at h
  · exact setCap_cdt h
  · have := (Prod.mk.inj (pure_mem h)).2
    subst this
    exact ⟨rfl, rfl⟩

/-- The state `capInsert` ends in, from the state after the two `setCap`s. -/
def insFinD (s6 : State DetExt) (src dest : CslotPtr) (srcParent destOriginal : Bool) : State DetExt :=
  cdtLSet ({ s6 with cdt := Function.update s6.cdt dest (if srcParent then some src else s6.cdt src),
                     isOriginalCap := Function.update s6.isOriginalCap dest destOriginal } : State DetExt)
    (insL srcParent src dest (s6.cdt src) (s6.cdt dest) s6.exst.cdtListInternal)

/-- **One run of `capInsert`**: what it reads, the two `setCap` results (as memberships), the booleans it computes, and the final state. -/
theorem capInsert_decompD {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) σ).1) :
    ∃ srcCap s5 s6 srcParent destOriginal, capsOfState σ src = some srcCap ∧ capsOfState σ dest = some .nullCap ∧
      ((), s5) ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad DetExt Unit) σ).1 ∧
      ((), s6) ∈ ((setCap newCap dest : SMonad DetExt Unit) s5).1 ∧
      destOriginal = decide (isCapRevocable newCap srcCap) ∧
      srcParent = decide (shouldBeParentOf srcCap (s6.isOriginalCap src) newCap destOriginal) ∧
      x.2 = insFinD s6 src dest srcParent destOriginal := by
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
  have e12' := capInsertExt_mem hy12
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
    rfl

/-- `capInsert` of a cap between two slots of one label keeps the CDT labelled. -/
theorem capInsert_cdtLab {aag : PASA L} {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} (h : CdtLab aag σ)
    (hl : aag.objAbs src.1 = aag.objAbs dest.1) {x : Unit × State DetExt} (hx : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) σ).1) :
    CdtLab aag x.2 := by
  obtain ⟨srcCap, s5, s6, sp, dO, -, -, h5, h6, -, -, ex⟩ := capInsert_decompD hx
  obtain ⟨c5, -⟩ := setUntypedCapAsFull_cdt h5
  obtain ⟨c6, -⟩ := setCap_cdt h6
  have e6 : s6.cdt = σ.cdt := c6.trans c5
  rw [ex]
  intro a p hap
  change Function.update s6.cdt dest (if sp then some src else s6.cdt src) a = some p at hap
  by_cases ha : a = dest
  · subst ha
    simp only [Function.update_self] at hap
    split_ifs at hap with hs
    · cases hap; exact hl
    · rw [e6] at hap; rw [h src p hap, hl]
  · rw [Function.update_of_ne ha, e6] at hap
    exact h a p hap

/-- **`capInsert` at readable source and destination slots**: the two runs end in equivalent states. -/
theorem capInsert_rrD (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {newCap : Cap} {src dest : CslotPtr} (hsrc : aag.canRead src.1) (hdest : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hps : CdtParentSame aag s src) (hpd : CdtParentSame aag s dest) (hpts : CdtParentSame aag t src) (hptd : CdtParentSame aag t dest) {x y : Unit × State DetExt}
    (hx : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) s).1) (hy : y ∈ ((capInsert newCap src dest : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨p, cref⟩ := src
  obtain ⟨dp, dcref⟩ := dest
  obtain ⟨srcCap, s5, s6, sp, dO, hsc, hdc, h5, h6, hdo, hsp, ex⟩ := capInsert_decompD hx
  obtain ⟨srcCap', t5, t6, sp', dO', hsc', hdc', h5', h6', hdo', hsp', ey⟩ := capInsert_decompD hy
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
  unfold insFinD
  have hr := (I6.cdtUpd_same (dp, dcref) (if sp then some (p, cref) else s6.cdt (p, cref))).origUpd_same (dp, dcref) dO
  have ha := (A6.cdtUpd_same (dp, dcref) (if sp then some (p, cref) else s6.cdt (p, cref))).origUpd_same (dp, dcref) dO
  rw [show (if sp = true then some (p, cref) else t6.cdt (p, cref)) = (if sp = true then some (p, cref) else s6.cdt (p, cref)) by rw [ec]]
  obtain ⟨c5, -⟩ := setUntypedCapAsFull_cdt h5
  obtain ⟨c6, -⟩ := setCap_cdt h6
  obtain ⟨c5', -⟩ := setUntypedCapAsFull_cdt h5'
  obtain ⟨c6', -⟩ := setCap_cdt h6'
  have e6 : s6.cdt = s.cdt := c6.trans c5
  have e6' : t6.cdt = t.cdt := c6'.trans c5'
  refine ⟨hr.cdtLSet' _ _ fun d hd x hx => ?_, ha.cdtLSet' _ _ fun hc x hx => ?_⟩
  · exact (I6.states d hd).insL_eq sp (iso_of_label (Pl := fun l' => l' = d) hlab (hps.of_cdt e6) (hpd.of_cdt e6) (hpts.of_cdt e6') (hptd.of_cdt e6')) x hx
  · exact (A6 hc).insL_eq sp (iso_of_label (Pl := fun l' => SubjectReads aag.policy l l') hlab (hps.of_cdt e6) (hpd.of_cdt e6) (hpts.of_cdt e6') (hptd.of_cdt e6')) x hx

end

end Fl4ProofsA64.P4
