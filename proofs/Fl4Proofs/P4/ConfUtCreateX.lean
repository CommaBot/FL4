/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, `createCap`** (l4v `create_cap_reads_respects`; port of the AArch64 `ConfInvUntyped`
part up to `createCapLoop_rr`).

One run of `createCap` is the CDT parent and original-flag write at the destination slot, the child-list rewrite `createL` (`createCapExt`),
and `setCap` of the default cap. Two runs agree when the destination is observed (`canRead`) and shares the untyped slot's label, and the
CDT parents of the destination are labelled (`CdtLab`). `xci_setCap` is reused for the cap write: no `capInsert` is rebuilt.
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `createCapExt`'s list rewrite. -/
def createL (untyped dest : CslotPtr) (destP : Option CslotPtr) (list : CdtList) : CdtList :=
  Function.update (mv1 dest destP list) untyped ([dest] ++ mv1 dest destP list untyped)

theorem createL_agree {P : ObjRef → Prop} {a b : CdtList} (hab : Ag P a b) {untyped dest : CslotPtr} (hu : P untyped.1)
    {destP : Option CslotPtr} (hdp : ∀ p, destP = some p → P p.1) :
    Ag P (createL untyped dest destP a) (createL untyped dest destP b) := by
  have h1 := mv1_agree hab (dest := dest) hdp
  unfold createL
  exact h1.upd untyped _ _ (fun _ => by rw [h1.at hu])

theorem createL_ne {untyped dest x : CslotPtr} {destP : Option CslotPtr} (l : CdtList) (h1 : x ≠ untyped) (h4 : destP ≠ some x) :
    createL untyped dest destP l x = l x := by
  unfold createL mv1
  cases destP <;> simp_all [Function.update_apply, eq_comm]

theorem createCapExt_mem {σ : State DetExt} {untyped dest : CslotPtr} {destP : Option CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (createCapExt untyped dest destP) : SMonad DetExt Unit) σ).1) :
    x = ((), cdtLSet σ (createL untyped dest destP σ.exst.cdtListInternal)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  unfold createCapExt at h1
  obtain ⟨⟨u, s1⟩, hy1, h2⟩ := h1
  have e1 := updateCdtList_run hy1
  have hs1 : s1 = cdtListUpdate (fun _ => _) σ := (Prod.mk.inj e1).2
  subst hs1
  have e2 := updateCdtList_run h2
  have hs2 : σ'' = cdtListUpdate (fun _ => _) _ := (Prod.mk.inj e2).2
  subst hs2
  rw [ex]; unfold createL; rfl

namespace StatesEquivForX

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop} {s t : State DetExt}

/-- `createCap`: the untyped slot is `u`, the new slot `dest`. -/
theorem createL_eq (h : StatesEquivForX P Q R S T s t) {u dest : CslotPtr} (hI : Iso P s t u dest) :
    ∀ x : CslotPtr, P x.1 → createL u dest (s.cdt dest) s.exst.cdtListInternal x =
      createL u dest (t.cdt dest) t.exst.cdtListInternal x := by
  intro x hx
  rcases hI with hin | hout
  · have hs := hin u (Or.inl rfl)
    have hd := hin dest (Or.inr (Or.inl rfl))
    have e2 : s.cdt dest = t.cdt dest := h.cdt dest hd
    rw [← e2]
    exact createL_agree (fun y hy => h.cdtList y hy) hs (fun p hp => hin p (Or.inr (Or.inr (Or.inr (Or.inl hp))))) x hx
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Near.not fun hn => hout x hn hx
    rw [createL_ne _ a1 a4, createL_ne _ a1 a6]
    exact h.cdtList x hx

end StatesEquivForX

/-- The state after `createCap`'s CDT, child-list and original-flag writes (before `setCap`). -/
def crSD (σ : State DetExt) (dest untyped : CslotPtr) : State DetExt :=
  origUpd (cdtLSet (cdtUpd σ dest (some untyped)) (createL untyped dest (σ.cdt dest) σ.exst.cdtListInternal)) dest true

/-- One run of `createCap`: the writes, then `setCap` of the default cap. -/
theorem createCap_decomp {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool} {dest : CslotPtr} {oref : ObjRef}
    {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) σ).1) :
    ((), x.2) ∈ ((setCap (defaultCap type oref bits isDev) dest : SMonad DetExt Unit) (crSD σ dest untyped)).1 := by
  unfold createCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.cdt dest, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.cdt, σ) := hy2
  subst e2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  have e3 := setCdt_mem hy3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  have e4 := createCapExt_mem hy4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  have e5 := setOriginal_mem hy5
  have hs3 := (Prod.mk.inj e3).2
  have hs4 := (Prod.mk.inj e4).2
  have hs5 := (Prod.mk.inj e5).2
  have hstate : s5 = crSD σ dest untyped := by
    rw [hs5, hs4, hs3]
    rfl
  rw [hstate] at h5
  have hx : ((), x.2) = x := Prod.ext rfl rfl
  rw [hx]
  exact h5

theorem CdtLab.crSD {aag : PASX L} {σ : State DetExt} (h : CdtLab aag σ) {untyped dest : CslotPtr}
    (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) : CdtLab aag (crSD σ dest untyped) := by
  intro a p hap
  change Function.update σ.cdt dest (some untyped) a = some p at hap
  by_cases ha : a = dest
  · subst ha
    simp only [Function.update_self] at hap
    cases hap; exact hl
  · rw [Function.update_of_ne ha] at hap
    exact h a p hap

/-- `createCap` into a slot of the untyped's label keeps the CDT labelled. -/
theorem createCap_cdtLab {aag : PASX L} {σ : State DetExt} {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool}
    {dest : CslotPtr} {oref : ObjRef} (h : CdtLab aag σ) (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) {x : Unit × State DetExt}
    (hx : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  have h1 := createCap_decomp hx
  obtain ⟨c1, -⟩ := setCap_cdt h1
  intro a p hap
  rw [c1] at hap
  exact (h.crSD hl) a p hap

/-- **`createCap` at an observed destination slot respects the equivalence** (the destination and the untyped are in one label). -/
theorem createCap_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool} {dest : CslotPtr} {oref : ObjRef}
    (hd : aag.canRead dest.1) (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have lR : ∀ z : CslotPtr, aag.canRead z.1 → createL untyped dest (s.cdt dest) s.exst.cdtListInternal z =
      createL untyped dest (t.cdt dest) t.exst.cdtListInternal z := fun z hz =>
    (hI.states (aag.objAbs z.1) hz).createL_eq
      (iso_of_label (Pl := fun d => d = aag.objAbs z.1) hl (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _)) z rfl
  have lA : ∀ z : CslotPtr, aag.canAffect l z.1 → createL untyped dest (s.cdt dest) s.exst.cdtListInternal z =
      createL untyped dest (t.cdt dest) t.exst.cdtListInternal z := fun z hz =>
    (hA hz.1).createL_eq
      (iso_of_label (Pl := fun d => SubjectReads aag.policy l d) hl (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _)) z hz.2
  have I1 : ReadsEquivX aag (crSD s dest untyped) (crSD t dest untyped) :=
    xcs_reads_orig (xcs_reads_cdtL (xcs_reads_cdt hI fun _ => rfl) lR) fun _ => rfl
  have A1 : AffectsEquivX aag l (crSD s dest untyped) (crSD t dest untyped) :=
    xcs_affects_orig (xcs_affects_cdtL (xcs_affects_cdt hA fun _ => rfl) lA) fun _ => rfl
  exact xci_setCap I1 A1 hd (createCap_decomp hx) (createCap_decomp hy)

/-- **The `createCap` loop** over the destination slots and the new objects. -/
theorem createCapLoop_rr {aag : PASX L} {l : L} {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool} :
    ∀ (zs : List (CslotPtr × ObjRef)) {s t : State DetExt}, ReadsEquivX aag s t → AffectsEquivX aag l s t →
    CdtLab aag s → CdtLab aag t → (∀ z ∈ zs, aag.canRead z.1.1 ∧ aag.objAbs untyped.1 = aag.objAbs z.1.1) →
    ∀ {x y : Unit × State DetExt}, x ∈ ((NonDet.mapMx (createCap type bits untyped isDev) zs : SMonad DetExt Unit) s).1 →
    y ∈ ((NonDet.mapMx (createCap type bits untyped isDev) zs : SMonad DetExt Unit) t).1 →
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2
  | [], s, t, hI, hA, _, _, _, x, y, hx, hy => by
    unfold NonDet.mapMx at hx hy
    have e1 : x = ((), s) := hx
    have e2 : y = ((), t) := hy
    rw [e1, e2]; exact ⟨hI, hA⟩
  | z :: zs, s, t, hI, hA, cs, ct, hd, x, y, hx, hy => by
    unfold NonDet.mapMx at hx hy
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    obtain ⟨z1, hz1, g1⟩ := bind_mem hy
    obtain ⟨hdz, hlz⟩ := hd z (List.mem_cons_self ..)
    obtain ⟨hI1, hA1⟩ := createCap_rr hI hA hdz hlz cs ct hy1 hz1
    exact createCapLoop_rr zs hI1 hA1 (createCap_cdtLab cs hlz hy1) (createCap_cdtLab ct hlz hz1)
      (fun w hw => hd w (List.mem_cons_of_mem _ hw)) h1 g1

end

end Fl4Proofs.P4
