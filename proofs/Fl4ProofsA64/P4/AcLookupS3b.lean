/-
P4 (DESIGN.md §9), S3b, AArch64: **the lookups of a system call stay in the subject's objects** (l4v
`lookup_cap_and_slot_authorised`, `lookup_extra_caps_authorised`, `lookup_slot_for_thread_authorised`).

The current thread is the subject's (S1's entry fact `[J]`). Its CSpace root `tcbCtable` is a cap in a slot of its own TCB, so
a CNode root names an object of the subject's label (`cap_ref_owned`: a CNode cap confers `control`); the S2a walk
(`resolveAddressBits'_owned`) then keeps every CNode on the path owned, and so
* `lookupSlotForThread_owned`: the slot returned lies in an object of the subject's label;
* `lookupCapAndSlot_owned`: ... and holds the cap returned (the lookup reads, it does not change the state);
* `lookupExtraCaps_owned`: every extra cap (with its slot) the message names is in a slot of the subject's objects;
* `PasRefined.invoked_target_owned`: a cap in such a slot that confers `control` names objects of the subject's label.
This discharges the **root premises** of S2a/S2b/S2c (the invoked CNode, thread, scheduling context, Untyped, Domain cap and
the source / extra-cap slots belong to the subject). No premises beyond `objAbs curThread = subject` and `PasRefined`.
-/
import Fl4ProofsA64.P4.AcScYield
import Fl4ProofsA64.P4.AcTcbFl4
import Fl4ProofsA64.P4.AcInvA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem capFault_ok_mem {α : Type} {cptr : ObjRef} {rp : Bool} {m : LFMonad Z α} {σ : State Z} {a : α} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((capFaultOnFailure cptr rp m : FMonad Z α) σ).1) : (Except.ok a, s') ∈ (m σ).1 := by
  unfold capFaultOnFailure at h
  rcases handleE_ok_mem h with h1 | ⟨e, s0, h1, h2⟩
  · exact h1
  · have := throwE_mem h2
    simp at this

theorem tcbCnodeMap_ctableB (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 0) = some x.tcbCtable := by
  have h1 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  have h3 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 4 := by decide
  have h4 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 3 := by decide
  have h5 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 2 := by decide
  have h6 : ¬ tcbCnodeIndex 0 = tcbCnodeIndex 1 := by decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2, h3, h4, h5, h6]

/-- **`lookupSlotForThread` stays in the subject's objects.** -/
theorem lookupSlotForThread_owned {σ : State Z} (hp : PasRefined aag σ) {thread : ObjRef}
    (hown : aag.objAbs thread = aag.subject) {cref : CapRef} {slot : CslotPtr} {rem : CapRef} {s' : State Z}
    (h : (Except.ok (slot, rem), s') ∈ ((lookupSlotForThread thread cref : LFMonad Z (CslotPtr × CapRef)) σ).1) :
    s' = σ ∧ aag.objAbs slot.1 = aag.subject := by
  unfold lookupSlotForThread at h
  rcases bindE_mem h with ⟨tcb, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a, s2, ha, e2⟩ := liftE_mem h1
    obtain ⟨hx, es⟩ := getsThe_mem' ha
    simp only at hx es
    obtain ⟨he, hs12⟩ := Prod.mk.inj (show (Except.ok tcb, s1) = (Except.ok a, s2) from e2)
    have hta : tcb = a := Except.ok.inj he
    subst hta
    have hk := getTcb_some hx
    have hcaps : capsOfState σ (thread, tcbCnodeIndex 0) = some tcb.tcbCtable := by
      simp [capsOfState, hk, capOf, tcbCnodeMap_ctableB]
    unfold resolveAddressBits at h2
    rw [hs12, es] at h2
    cases hct : tcb.tcbCtable with
    | cnodeCap o r g =>
      rw [hct] at hcaps
      have ho : aag.objAbs o = aag.subject := hp.cnodeCap_owned (ptr := (thread, tcbCnodeIndex 0)) hown hcaps
      rw [hct] at h2
      exact resolveAddressBits'_owned hp _ (.cnodeCap o r g) cref le_rfl ⟨o, r, g, rfl, ho⟩ _ h2 slot rem rfl
    | _ =>
      rw [hct] at h2
      all_goals (unfold resolveAddressBits' at h2; have := throwE_mem h2; simp at this)
  · simp at h2

/-- A successful `getCap` reads a slot of a TCB or a well-formed CNode (`HolderOkA`; the monadic `getCap` asserts
`wellFormedCnodeN`). -/
theorem getCap_holderB {σ : State Z} {ptr : CslotPtr} {y : Cap × State Z}
    (h : y ∈ ((getCap ptr : SMonad Z Cap) σ).1) : HolderOkA σ ptr.1 := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, -⟩ := bind_mem h1
    exact Or.inr ⟨sz, cn, hk, hy2.1⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, -⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- **`lookupCapAndSlot` stays in the subject's objects** and returns the cap of that slot. -/
theorem lookupCapAndSlot_owned {σ : State Z} (hp : PasRefined aag σ) {thread : ObjRef}
    (hown : aag.objAbs thread = aag.subject) {cptr : CapRef} {cap : Cap} {slot : CslotPtr} {s' : State Z}
    (h : (Except.ok (cap, slot), s') ∈ ((lookupCapAndSlot thread cptr : LFMonad Z (Cap × CslotPtr)) σ).1) :
    s' = σ ∧ aag.objAbs slot.1 = aag.subject ∧ capsOfState σ slot = some cap ∧ HolderOkA σ slot.1 := by
  unfold lookupCapAndSlot at h
  rcases bindE_mem h with ⟨⟨sl, cr⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨hs1, hsl⟩ := lookupSlotForThread_owned hp hown h1
    subst hs1
    rcases bindE_mem h2 with ⟨c, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
    · obtain ⟨a, s3, ha, e3⟩ := liftE_mem h3
      obtain ⟨hc, es⟩ := getCap_memC ha
      simp only at hc es
      obtain ⟨hca, hs23⟩ := Prod.mk.inj (show (Except.ok c, s2) = (Except.ok a, s3) from e3)
      have hac : c = a := Except.ok.inj hca
      have e4 := returnOkE_mem h4
      simp only [Prod.mk.injEq, Except.ok.injEq] at e4
      obtain ⟨⟨hc1, hc2⟩, hs'⟩ := e4
      subst hc1
      subst hc2
      refine ⟨hs'.trans (hs23.trans es), hsl, ?_, getCap_holderB ha⟩
      rw [hac]
      exact hc
    · simp at h4
  · simp at h2


/-! ## Extra caps -/

theorem loadWordOffs_MOnly {ptr : ObjRef} {offs : Nat} {σ : State Z} {y : Word × State Z}
    (h : y ∈ ((loadWordOffs ptr offs : SMonad Z Word) σ).1) : MOnly σ y.2 :=
  doMachineOp_MOnly (fun ms a ms' h => loadWord_mkp _ ms (a, ms') h) h

theorem mapM_MOnly {α β : Type} {f : α → SMonad Z β} (hf : ∀ a σ (y : β × State Z), y ∈ (f a σ).1 → MOnly σ y.2) :
    ∀ (l : List α) {σ : State Z} {y : List β × State Z}, y ∈ ((NonDet.mapM f l : SMonad Z (List β)) σ).1 → MOnly σ y.2
  | [], σ, y, h => by
    have : y = ([], σ) := h
    subst this
    exact MOnly.refl _
  | a :: tl, σ, y, h => by
    obtain ⟨⟨b, s1⟩, hb, h1⟩ := nbind_mem h
    obtain ⟨⟨bs, s2⟩, hbs, h2⟩ := nbind_mem h1
    have e : y = (b :: bs, s2) := h2
    subst e
    exact (hf a σ _ hb).trans (mapM_MOnly hf tl (y := (bs, s2)) hbs)

set_option maxRecDepth 100000 in
theorem getExtraCptrs_MOnly {buffer : Option ObjRef} {mi : MessageInfo} {σ : State Z} {y : List CapRef × State Z}
    (h : y ∈ ((getExtraCptrs buffer mi : SMonad Z (List CapRef)) σ).1) : MOnly σ y.2 := by
  cases buffer with
  | none =>
    have : y = ([], σ) := h
    subst this
    exact MOnly.refl _
  | some buf =>
    unfold getExtraCptrs NonDet.liftM at h
    obtain ⟨⟨ws, s1⟩, hws, h1⟩ := nbind_mem h
    have e : y = (List.map dataToCptr ws, s1) := h1
    subst e
    generalize (List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex)) = l at hws
    exact mapM_MOnly (f := loadWordOffs buf) (fun a σ y hy => loadWordOffs_MOnly hy) l (y := (ws, s1)) hws

set_option maxRecDepth 20000 in
theorem mapME_lookup_owned {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) :
    ∀ (l : List CapRef) {σ : State Z}, PasRefined aag σ → ∀ {caps : List (Cap × CslotPtr)} {s' : State Z},
    (Except.ok caps, s') ∈ ((NonDetE.mapME (fun cptr => capFaultOnFailure (ofBl cptr) false (lookupCapAndSlot thread cptr))
      l : FMonad Z (List (Cap × CslotPtr))) σ).1 →
    s' = σ ∧ ∀ c ∈ caps, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1 ∧ HolderOkA σ c.2.1
  | [], σ, hp, caps, s', h => by
    have e : (Except.ok caps, s') = (Except.ok [], σ) := h
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, by simp⟩
  | cptr :: tl, σ, hp, caps, s', h => by
    unfold NonDetE.mapME at h
    rcases bindE_mem h with ⟨b, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · obtain ⟨hs1, hb1, hb2, hb3⟩ := lookupCapAndSlot_owned hp hown (capFault_ok_mem h1)
      subst hs1
      rcases bindE_mem h2 with ⟨bs, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
      · obtain ⟨hs2, hall⟩ := mapME_lookup_owned hown tl hp h3
        subst hs2
        have e4 : (Except.ok caps, s') = (Except.ok (b :: bs), s2) := h4
        simp only [Prod.mk.injEq, Except.ok.injEq] at e4
        obtain ⟨rfl, rfl⟩ := e4
        refine ⟨rfl, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨hb1, hb2, hb3⟩
        · exact hall c hc
      · simp at h4
    · simp at h2

/-- **`lookupExtraCaps` stays in the subject's objects**: every extra cap with its slot is in a slot of the subject's objects. -/
theorem lookupExtraCaps_owned {σ : State Z} (hp : PasRefined aag σ) {thread : ObjRef}
    (hown : aag.objAbs thread = aag.subject) {buffer : Option Data} {mi : MessageInfo} {caps : List (Cap × CslotPtr)}
    {s' : State Z} (h : (Except.ok caps, s') ∈ ((lookupExtraCaps thread buffer mi : FMonad Z (List (Cap × CslotPtr))) σ).1) :
    MOnly σ s' ∧ ∀ c ∈ caps, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1 ∧ HolderOkA σ c.2.1 := by
  unfold lookupExtraCaps at h
  rcases bindE_mem h with ⟨cptrs, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a, s2, ha, e2⟩ := liftE_mem h1
    obtain ⟨hc, hs12⟩ := Prod.mk.inj (show (Except.ok cptrs, s1) = (Except.ok a, s2) from e2)
    have hM := getExtraCptrs_MOnly (y := (a, s2)) ha
    subst hs12
    obtain ⟨hs', hall⟩ := mapME_lookup_owned hown cptrs (MOnly.step hp hM).2.1 h2
    subst hs'
    refine ⟨hM, fun c hc => ?_⟩
    obtain ⟨ho, hcs, hho⟩ := hall c hc
    obtain ⟨ms, rfl, -⟩ := hM
    exact ⟨ho, hcs, hho⟩
  · simp at h2

/-! ## Invoked targets -/

theorem PasRefined.threadCap_target_owned {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr} {t : ObjRef}
    (hs : aag.objAbs slot.1 = aag.subject) (hc : capsOfState σ slot = some (.threadCap t)) : aag.objAbs t = aag.subject :=
  hp.cap_ref_owned hs hc (by simp [capAuthConferred]) (o := t) (by simp [objRefsAc, objRefs])

theorem PasRefined.schedContextCap_target_owned {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr} {sc : ObjRef}
    {sz : Nat} (hs : aag.objAbs slot.1 = aag.subject) (hc : capsOfState σ slot = some (.schedContextCap sc sz)) :
    aag.objAbs sc = aag.subject :=
  hp.cap_ref_owned hs hc (by simp [capAuthConferred]) (o := sc) (by simp [objRefsAc, objRefs])

/-- A Domain cap in a slot of the subject's objects: every object is the subject's (`objRefsAc` of the Domain cap is the
whole object space, `PolicyWf`'s first clause), which is what makes `invokeDomain` reachable. -/
theorem PasRefined.domainCap_target_owned {σ : State Z} (hp : PasRefined aag σ) {slot : CslotPtr}
    (hs : aag.objAbs slot.1 = aag.subject) (hc : capsOfState σ slot = some .domainCap) (o : ObjRef) :
    aag.objAbs o = aag.subject :=
  hp.cap_ref_owned hs hc (by simp [capAuthConferred]) (o := o) (by simp [objRefsAc])

end

end Fl4ProofsA64.P4
