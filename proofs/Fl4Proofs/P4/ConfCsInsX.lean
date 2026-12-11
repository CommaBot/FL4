/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, `capInsert`** (l4v `cap_insert_reads_respects`, `cap_insert_ev`).

Two runs of `capInsert` on states that agree on what is observed give equal results and again agreeing states, when the two slots are
observed (`canRead`) and share a label, and the CDT parents of both slots in either run share it too (`CdtParentSame`, from `CdtLab`).
The steps: the source and destination caps are equal (`getCap_pair`), `setUntypedCapAsFull` / `setCap` write the same cap, the CDT
and original flag are written at the observed destination, and the child-list rewrite agrees by `insL_eq`.
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsLabX
import Fl4Proofs.P4.ConfBaseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Cap writes -/

theorem CapSlotUpd.nonArch {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko') : NonArchObj ko' := by
  cases ko <;> cases ko' <;> first | exact False.elim h | simp [NonArchObj]

theorem CapSlotUpd.unique {cref : CnodeIndex} {c : Cap} {ko ko' ko'' : KernelObject} (h : CapSlotUpd cref c ko ko')
    (h' : CapSlotUpd cref c ko ko'') : ko' = ko'' := by
  cases ko <;> cases ko' <;> cases ko'' <;> first | exact False.elim h | exact False.elim h' | skip
  · obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨rfl, rfl, -⟩ := h'
    rfl
  · obtain ⟨i, hi, hc, rfl⟩ := h
    obtain ⟨j, hj, hc', rfl⟩ := h'
    have heq : tcbCnodeIndex i = tcbCnodeIndex j := hc.symm.trans hc'
    have : i = j := by
      interval_cases i <;> interval_cases j <;> first | rfl | exact absurd heq (by decide)
    subst this
    rfl

/-- `setCap` at an observed object: the same cap gives agreeing states. -/
theorem xci_setCap {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {c : Cap}
    {slot : CslotPtr} (hp : aag.canRead slot.1) {x y : Unit × State DetExt} (hx : x ∈ ((setCap c slot : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setCap c slot : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨p, cr⟩ := slot
  obtain ⟨ko, ko', hk, hu, rfl⟩ := setCap_mem hx
  obtain ⟨kt, kt', hkt, hut, rfl⟩ := setCap_mem hy
  have e : s.kheap p = t.kheap p := xcl_kheap hI hA (Or.inl hp)
  have hko : ko = kt := Option.some.inj (hk.symm.trans (e.trans hkt))
  subst hko
  have hq : ko' = kt' := CapSlotUpd.unique hu hut
  subst hq
  exact ⟨xcb_reads_write hI hu.nonArch hu.nonArch (fun _ => rfl), xcb_affects_write hA hu.nonArch hu.nonArch (fun _ => rfl)⟩

theorem setCap_cdt' {σ σ' : State DetExt} {c : Cap} {slot : CslotPtr} (h : ((), σ') ∈ ((setCap c slot : SMonad DetExt Unit) σ).1) :
    σ'.cdt = σ.cdt := by
  obtain ⟨p, cr⟩ := slot
  obtain ⟨ko, ko', -, -, e⟩ := setCap_mem h
  have := (Prod.mk.inj e).2
  subst this
  rfl

theorem xci_setUC {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {srcCap newCap : Cap} {src : CslotPtr} (hp : aag.canRead src.1) {x y : Unit × State DetExt}
    (hx : x ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold setUntypedCapAsFull at hx hy
  by_cases hc : isUntypedCap srcCap ∧ isUntypedCap newCap ∧ objRefOf srcCap = objRefOf newCap ∧ capBitsUntyped srcCap = capBitsUntyped newCap
  · rw [if_pos hc] at hx hy
    exact xci_setCap hI hA hp hx hy
  · rw [if_neg hc] at hx hy
    have ex : x = ((), s) := hx
    have ey : y = ((), t) := hy
    subst ex ey
    exact ⟨hI, hA⟩

theorem setUC_cdt {σ σ' : State DetExt} {srcCap newCap : Cap} {src : CslotPtr}
    (h : ((), σ') ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad DetExt Unit) σ).1) : σ'.cdt = σ.cdt := by
  unfold setUntypedCapAsFull at h
  by_cases hc : isUntypedCap srcCap ∧ isUntypedCap newCap ∧ objRefOf srcCap = objRefOf newCap ∧ capBitsUntyped srcCap = capBitsUntyped newCap
  · rw [if_pos hc] at h
    exact setCap_cdt' h
  · rw [if_neg hc] at h
    have e : ((), σ') = ((), σ) := h
    exact (congrArg (fun z => z.2.cdt) e)

/-! ### The outcome of `capInsert` -/

/-- Whether the source becomes the parent. -/
def ciSp (c newCap : Cap) (o : Bool) : Bool := decide (shouldBeParentOf c o newCap (decide (isCapRevocable newCap c)))

/-- The state `capInsert` ends in, from the state `σ` after the cap writes. -/
def ciOut (σ : State DetExt) (src dest : CslotPtr) (c newCap : Cap) : State DetExt :=
  origUpd (cdtLSet (cdtUpd σ dest (if ciSp c newCap (σ.isOriginalCap src) = true then some src else σ.cdt src))
    (insL (ciSp c newCap (σ.isOriginalCap src)) src dest (σ.cdt src) (σ.cdt dest) σ.exst.cdtListInternal))
    dest (decide (isCapRevocable newCap c))

theorem capInsert_run {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) σ).1) :
    ∃ c s5 s6, capsOfState σ src = some c ∧ ((), s5) ∈ ((setUntypedCapAsFull c newCap src : SMonad DetExt Unit) σ).1 ∧
      ((), s6) ∈ ((setCap newCap dest : SMonad DetExt Unit) s5).1 ∧ x = ((), ciOut s6 src dest c newCap) := by
  unfold capInsert at h
  obtain ⟨⟨c, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsrc, e1⟩ := getCap_memC hy1
  simp only at hsrc e1
  have e1' := e1.symm
  subst e1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨-, e3⟩ := getCap_memC hy3
  simp only at e3
  have e3' := e3.symm
  subst e3'
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  cases u5
  cases u6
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
  have hs11 : s11 = { s6 with cdt := _ } := (Prod.mk.inj e11).2
  subst hs11
  have e12 := capInsertExt_mem hy12
  have hs12 : s12 = cdtLSet _ _ := (Prod.mk.inj e12).2
  subst hs12
  have e13 := setOriginal_mem h12
  refine ⟨c, s5, s6, hsrc, hy5, hy6, ?_⟩
  rw [e13]
  rfl

/-! ### Two runs -/

theorem ciOut_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hsa : CdtParentSame aag s src) (hsb : CdtParentSame aag s dest) (hta : CdtParentSame aag t src) (htb : CdtParentSame aag t dest)
    (c newCap : Cap) :
    ReadsEquivX aag (ciOut s src dest c newCap) (ciOut t src dest c newCap) ∧
      AffectsEquivX aag l (ciOut s src dest c newCap) (ciOut t src dest c newCap) := by
  have ho : s.isOriginalCap src = t.isOriginalCap src := (hI.states (aag.objAbs src.1) hs).isOriginal src rfl
  have hc : s.cdt src = t.cdt src := (hI.states (aag.objAbs src.1) hs).cdt src rfl
  unfold ciOut
  rw [ho]
  generalize ciSp c newCap (t.isOriginalCap src) = sp
  have lR : ∀ x : CslotPtr, aag.canRead x.1 → insL sp src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      insL sp src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.insL_eq (hI.states (aag.objAbs x.1) hx) sp
      (iso_of_label (Pl := fun d => d = aag.objAbs x.1) hlab hsa hsb hta htb) x rfl
  have lA : ∀ x : CslotPtr, aag.canAffect l x.1 → insL sp src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      insL sp src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.insL_eq (hA hx.1) sp
      (iso_of_label (Pl := fun d => SubjectReads aag.policy l d) hlab hsa hsb hta htb) x hx.2
  exact ⟨xcs_reads_orig (xcs_reads_cdtL (xcs_reads_cdt hI fun _ => by rw [hc]) lR) fun _ => rfl,
    xcs_affects_orig (xcs_affects_cdtL (xcs_affects_cdt hA fun _ => by rw [hc]) lA) fun _ => rfl⟩

/-- **`reads_respects` of `capInsert`** (module docstring). -/
theorem capInsert_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (newCap : Cap) {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hsa : CdtParentSame aag s src) (hsb : CdtParentSame aag s dest) (hta : CdtParentSame aag t src) (htb : CdtParentSame aag t dest)
    {x y : Unit × State DetExt} (hx : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capInsert newCap src dest : SMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, s5, s6, hc, hu5, hs6, ex⟩ := capInsert_run hx
  obtain ⟨c', t5, t6, hc', ht5, ht6, ey⟩ := capInsert_run hy
  have hk : s.kheap src.1 = t.kheap src.1 := xcl_kheap hI hA (Or.inl hs)
  have hcaps : capsOfState s src = capsOfState t src := by unfold capsOfState; rw [hk]
  rw [hcaps] at hc
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  obtain ⟨hI5, hA5⟩ := xci_setUC hI hA hs hu5 ht5
  obtain ⟨hI6, hA6⟩ := xci_setCap hI5 hA5 hd hs6 ht6
  have d5 := setUC_cdt hu5
  have d5' := setUC_cdt ht5
  have d6 := setCap_cdt' hs6
  have d6' := setCap_cdt' ht6
  have h1 : s6.cdt = s.cdt := d6.trans d5
  have h2 : t6.cdt = t.cdt := d6'.trans d5'
  have := ciOut_equiv hI6 hA6 hs hd hlab (hsa.of_cdt h1) (hsb.of_cdt h1) (hta.of_cdt h2) (htb.of_cdt h2) c newCap
  rw [ex, ey]
  exact ⟨rfl, this⟩

end

end Fl4Proofs.P4
