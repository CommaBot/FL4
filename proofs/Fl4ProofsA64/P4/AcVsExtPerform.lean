/-
P4 (DESIGN.md §9), S4c, AArch64: **the unmap invocations of FL4's roots** (`performExtVSpace .pageUnmap` /
`.tableUnmap`): the unmap of the frame / table (`extUnmapPage` / `extUnmapTable` of the cap's ASID, when it is mapped),
then `setCap` of the slot to the unmapped cap (`extUnmappedFrame cap`, `updateMapData cap none`: the same object and
rights with no ASID, so `AuthDerived`; the slot is in a subject-owned object, `setCap_step`). The cap's ASID is the
subject's: the cap sits in the subject's slot and `StateAsidsToPolicy.asid` makes the ASID's label that slot owner's
(`control` edges preserve labels). The cap shapes are the decoder's (a plain or Stage-2 frame cap; a page table cap).
No premises.
-/
import Fl4ProofsA64.P4.AcVsExtUnmap
import Fl4ProofsA64.P4.AcVsOps2
import Fl4ProofsA64.P4.AcCsPrim
import Fl4ProofsA64.P4.AcCsDerive
import Fl4ProofsA64.P4.AcIpcPush

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- **The ASID of a cap in a subject-owned slot is the subject's.** -/
theorem asid_of_cap {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr} {cap : ArchCap} {asid : Asid}
    (hown : aag.objAbs slot.1 = aag.subject) (hcap : capsOfState σ slot = some (.archObjectCap cap))
    (ha : asid ∈ acapAsid cap) : aag.asidAbs asid = aag.subject := by
  have h := hp.asids _ _ _ (StateAsidsToPolicy.asid slot cap asid hcap ha)
  rw [hown] at h
  exact (hp.wf.1 _ h).symm

theorem derived_unmapped_frame (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool) (m : Option (Asid × VSpaceRef)) :
    AuthDerived (.archObjectCap (.frameCap p R sz d none)) (.archObjectCap (.frameCap p R sz d m)) :=
  AuthDerived.of_parts (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun r r' h => by cases h)
    (fun a asid h ha => by
      cases h
      obtain ⟨v, hv⟩ := ha
      cases hv)
    (fun _ h => h)

theorem derived_unmapped_s2frame (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool)
    (m : Option (Asid × VSpaceRef)) :
    AuthDerived (.archObjectCap (.frameCap p R sz d none)) (.archObjectCap (.ext (.stage2FrameCap p R sz d m))) :=
  AuthDerived.of_parts (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun r r' h => by cases h)
    (fun a asid h ha => by
      cases h
      obtain ⟨v, hv⟩ := ha
      cases hv)
    (fun _ h => h)

theorem derived_unmapped_pt (p : ObjRef) (t : PtType) (m : Option (Asid × VSpaceRef)) :
    AuthDerived (.archObjectCap (.pageTableCap p t none)) (.archObjectCap (.pageTableCap p t m)) :=
  AuthDerived.of_parts (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun r r' h => by cases h)
    (fun a asid h ha => by
      cases h
      obtain ⟨v, hv⟩ := ha
      cases hv)
    (fun _ h => h)

/-- The common tail: the slot's cap becomes the derived one. -/
theorem setCap_derived_tail {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr} {old new : Cap}
    (hown : aag.objAbs slot.1 = aag.subject) (hcap : capsOfState σ slot = some old) (hd : AuthDerived new old)
    {y : Unit × State Z} (h : y ∈ ((setCap new slot : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨i, p, -⟩ := setCap_step hp hown
    (CapPolicyOk.of_derived (CapPolicyOk.of_slot hp hcap) hd (fun _ _ h => h)) (cref := slot.2) (x := y)
    (by obtain ⟨a, b⟩ := slot; exact h)
  exact ⟨i, p⟩

/-- The shared shape of an unmap invocation: an unmap action `m` (keeps the triple), then `setCap` of the derived cap. -/
theorem unmapTail {σ : State Z} (hp : PasRefined aag σ) {m : SMonad Z Unit} {slot : CslotPtr} {old new : Cap}
    (hm : ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvEq σ y.2)
    (hown : aag.objAbs slot.1 = aag.subject) (hcap : capsOfState σ slot = some old) (hd : AuthDerived new old)
    {x : List Data × State Z}
    (h : x ∈ ((m >>= fun _ => (setCap new slot >>= fun _ => (pure ([] : List Data) : SMonad Z (List Data)))
      : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨i1, p1, n1⟩ := hm _ h1
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  have hcap1 : capsOfState s1 slot = some old := by rw [n1.caps]; exact hcap
  obtain ⟨i2, p2⟩ := setCap_derived_tail p1 hown hcap1 hd h3
  have e4 : x = ([], s2) := pure_mem h4
  rw [e4]
  exact ⟨Integrity.trans i1 i2, p2⟩

theorem tailOnly {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr} {old new : Cap}
    (hown : aag.objAbs slot.1 = aag.subject) (hcap : capsOfState σ slot = some old) (hd : AuthDerived new old)
    {x : List Data × State Z}
    (h : x ∈ ((setCap new slot >>= fun _ => (pure ([] : List Data) : SMonad Z (List Data)) : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h
  obtain ⟨i, p⟩ := setCap_derived_tail hp hown hcap hd h3
  have e4 : x = ([], s2) := pure_mem h4
  rw [e4]
  exact ⟨i, p⟩

theorem triple_pure {σ : State Z} (hp : PasRefined aag σ) :
    ∀ y ∈ ((pure () : SMonad Z Unit) σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvEq σ y.2 := fun y hy => by
  rw [(Prod.mk.inj (pure_mem hy)).2]
  exact ⟨Integrity.refl _ _, hp, fun _ _ _ => Iff.rfl⟩

theorem triple_when {σ : State Z} (hp : PasRefined aag σ) {c : Prop} {d : Decidable c} {m : SMonad Z Unit}
    (hm : c → ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvEq σ y.2) :
    ∀ y ∈ ((@NonDet.when _ c d m : SMonad Z Unit) σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvEq σ y.2 :=
  fun y hy => by
    rcases when_memS hy with ⟨hc, h1⟩ | ⟨-, h1⟩
    · exact hm hc y h1
    · rw [(Prod.mk.inj h1).2]; exact ⟨Integrity.refl _ _, hp, fun _ _ _ => Iff.rfl⟩

/-! ### The invocations' equations (the `match` and the `do` join point reduced) -/

theorem perform_pageUnmap_frame_none (k : ExtRootKind) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool)
    (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.pageUnmap k (.frameCap p R sz d none) slot)) =
      (setCap (.archObjectCap (extUnmappedFrame (.frameCap p R sz d none))) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

theorem perform_pageUnmap_frame_some (k : ExtRootKind) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool)
    (asid : Asid) (va : VSpaceRef) (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.pageUnmap k (.frameCap p R sz d (some (asid, va))) slot)) =
      ((NonDet.when (k = .high) (extUnmapPage .high sz asid va p) : SMonad Z Unit) >>= fun _ =>
        (setCap (.archObjectCap (extUnmappedFrame (.frameCap p R sz d (some (asid, va))))) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data)))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

theorem perform_pageUnmap_s2_none (k : ExtRootKind) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool)
    (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.pageUnmap k (.ext (.stage2FrameCap p R sz d none)) slot)) =
      (setCap (.archObjectCap (extUnmappedFrame (.ext (.stage2FrameCap p R sz d none)))) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

theorem perform_pageUnmap_s2_some (k : ExtRootKind) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (d : Bool)
    (asid : Asid) (va : VSpaceRef) (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.pageUnmap k (.ext (.stage2FrameCap p R sz d (some (asid, va)))) slot)) =
      ((extUnmapPage .stage2 sz asid va p : SMonad Z Unit) >>= fun _ =>
        (setCap (.archObjectCap (extUnmappedFrame (.ext (.stage2FrameCap p R sz d (some (asid, va)))))) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data)))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

theorem perform_tableUnmap_none (k : ExtRootKind) (p : ObjRef) (t : PtType) (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.tableUnmap k (.pageTableCap p t none) slot)) =
      (setCap (.archObjectCap (updateMapData (.pageTableCap p t none) none)) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

theorem perform_tableUnmap_some (k : ExtRootKind) (p : ObjRef) (t : PtType) (asid : Asid) (va : VSpaceRef)
    (slot : CslotPtr) :
    (performExtVSpace (Z := Z) (.tableUnmap k (.pageTableCap p t (some (asid, va))) slot)) =
      ((extUnmapTable k asid va p : SMonad Z Unit) >>= fun _ =>
        (NonDet.mapMx (fun sl => storePte t sl .invalidPTE)
          (uptoEnumStep p (p + ((1 : Word) <<< pteBits)) (p + mask (ptBits t))) : SMonad Z Unit) >>= fun _ =>
        (setCap (.archObjectCap (updateMapData (.pageTableCap p t (some (asid, va))) none)) slot >>=
        fun _ => (pure ([] : List Data) : SMonad Z (List Data)))) := by first | rfl | simp only [performExtVSpace] | (simp only [performExtVSpace]; rfl) | (unfold performExtVSpace; rfl) | simp [performExtVSpace]

/-- **`performExtVSpace .pageUnmap`** of a frame the subject holds. -/
theorem performExtPageUnmap_step {σ : State Z} (hp : PasRefined aag σ) {k : ExtRootKind} {cap : ArchCap}
    {slot : CslotPtr}
    (hshape : (∃ p R sz d m, cap = .frameCap p R sz d m) ∨ (∃ p R sz d m, cap = .ext (.stage2FrameCap p R sz d m)))
    (hown : aag.objAbs slot.1 = aag.subject) (hcap : capsOfState σ slot = some (.archObjectCap cap))
    {x : List Data × State Z} (h : x ∈ ((performExtVSpace (.pageUnmap k cap slot) : SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  rcases hshape with ⟨p, R, sz, d, m, rfl⟩ | ⟨p, R, sz, d, m, rfl⟩
  · cases m with
    | none =>
      rw [perform_pageUnmap_frame_none] at h
      exact tailOnly hp hown hcap (derived_unmapped_frame p R sz d none) h
    | some av =>
      obtain ⟨asid, va⟩ := av
      rw [perform_pageUnmap_frame_some] at h
      exact unmapTail hp (triple_when hp fun _ => fun y hy =>
        (let t := extUnmapPage_step (aag := aag) hp (by decide) _ asid va p (asid_of_cap hp hown hcap ⟨va, rfl⟩) hy; ⟨t.1, t.2.1, t.2.2.1⟩))
        hown hcap (derived_unmapped_frame p R sz d _) h
  · cases m with
    | none =>
      rw [perform_pageUnmap_s2_none] at h
      exact tailOnly hp hown hcap (derived_unmapped_s2frame p R sz d none) h
    | some av =>
      obtain ⟨asid, va⟩ := av
      rw [perform_pageUnmap_s2_some] at h
      exact unmapTail hp (fun y hy =>
        (let t := extUnmapPage_step (aag := aag) hp (by decide) _ asid va p (asid_of_cap hp hown hcap ⟨va, rfl⟩) hy; ⟨t.1, t.2.1, t.2.2.1⟩))
        hown hcap (derived_unmapped_s2frame p R sz d _) h

theorem NvEq.trans' {σ σ' σ'' : State Z} (h1 : NvEq σ σ') (h2 : NvEq σ' σ'') : NvEq σ σ'' :=
  fun q ko hv => (h2 q ko hv).trans (h1 q ko hv)

/-- Writing `invalidPTE` into a table of the subject's label keeps the triple. -/
theorem storePte_clear_triple {σ : State Z} (hp : PasRefined aag σ) {ptT : PtType} {a : ObjRef}
    (hown : aag.objAbs (tableBase ptT a) = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((storePte ptT a .invalidPTE : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvEq σ x.2 := by
  obtain ⟨i1, p1⟩ := storePte_invalid_step hp hown h
  obtain ⟨pt, hk, rfl⟩ := storePte_mem h
  exact ⟨i1, p1, NvEq.of_vsUpd hk (by simp [IsVsObj]) (by simp [IsVsObj])⟩

/-- **Clearing every slot of a list** of subject-owned tables. -/
theorem mapMx_clear {ptT : PtType} :
    ∀ (l : List Word) (σ : State Z) {x : Unit × State Z}, PasRefined aag σ →
      (∀ a ∈ l, aag.objAbs (tableBase ptT a) = aag.subject) →
      x ∈ ((NonDet.mapMx (fun sl => storePte ptT sl .invalidPTE) l : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvEq σ x.2
  | [], σ, x, hp, _, h => by
    have e : x = ((), σ) := h
    rw [e]
    exact ⟨Integrity.refl _ _, hp, fun _ _ _ => Iff.rfl⟩
  | a :: rest, σ, x, hp, hall, h => by
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show x ∈ ((storePte ptT a .invalidPTE >>= fun _ =>
      NonDet.mapMx (fun sl => storePte ptT sl .invalidPTE) rest : SMonad Z Unit) σ).1 from h)
    obtain ⟨i1, p1, n1⟩ := storePte_clear_triple hp (hall a (List.mem_cons_self ..)) h1
    obtain ⟨i2, p2, n2⟩ := mapMx_clear rest s1 p1 (fun s hs => hall s (List.mem_cons_of_mem _ hs)) h2
    exact ⟨Integrity.trans i1 i2, p2, NvEq.trans' n1 n2⟩

/-- **`performExtVSpace .tableUnmap`** of a page table the subject holds. `hcal`: the table is aligned
(S4a's `performPtInvUnmap_step` premise; its slots are then in it, and it is the subject's: the cap confers `control`). -/
theorem performExtTableUnmap_step {σ : State Z} (hp : PasRefined aag σ) {k : ExtRootKind} {p : ObjRef} {t : PtType}
    {m : Option (Asid × VSpaceRef)} {slot : CslotPtr}
    (hk : k ≠ .stage1) (hown : aag.objAbs slot.1 = aag.subject)
    (hcap : capsOfState σ slot = some (.archObjectCap (.pageTableCap p t m)))
    (hcal : isAligned p (ptBits t))
    {x : List Data × State Z} (h : x ∈ ((performExtVSpace (.tableUnmap k (.pageTableCap p t m) slot) :
      SMonad Z (List Data)) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases m with
  | none =>
    rw [perform_tableUnmap_none] at h
    exact tailOnly hp hown hcap (derived_unmapped_pt p t none) h
  | some av =>
    obtain ⟨asid, va⟩ := av
    rw [perform_tableUnmap_some] at h
    obtain ⟨⟨u1, s1⟩, hA, hB⟩ := bind_mem h
    obtain ⟨i1, p1, n1, -⟩ := extUnmapTable_step hp hk asid va p (asid_of_cap hp hown hcap ⟨va, rfl⟩) hA
    obtain ⟨⟨u2, s2⟩, hC, hD⟩ := bind_mem hB
    have hpobj : aag.objAbs p = aag.subject := by
      have hobj : p ∈ objRefsAc (.archObjectCap (.pageTableCap p t (some (asid, va)))) := by
        show aobjRef (ArchCap.pageTableCap p t (some (asid, va))) = some p
        rfl
      have hau : Auth.control ∈ capAuthConferred (.archObjectCap (.pageTableCap p t (some (asid, va)))) := by
        simp [capAuthConferred, archCapAuthConferred]
      have := (CapPolicyOk.of_slot hp hcap).objs _ _ hobj hau
      rw [hown] at this
      exact (hp.wf.1 _ this).symm
    obtain ⟨i2, p2, n2⟩ := mapMx_clear (ptT := t) _ s1 p1 (fun s hs => by rw [slots_tableBase hcal hs]; exact hpobj) hC
    have hcap2 : capsOfState s2 slot = some (.archObjectCap (.pageTableCap p t (some (asid, va)))) := by
      rw [(NvEq.trans' n1 n2).caps]; exact hcap
    obtain ⟨i3, p3⟩ := tailOnly p2 hown hcap2 (derived_unmapped_pt p t _) hD
    exact ⟨Integrity.trans i1 (Integrity.trans i2 i3), p3⟩

end

end Fl4ProofsA64.P4
