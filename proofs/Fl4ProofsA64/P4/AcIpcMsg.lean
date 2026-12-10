/-
P4 (DESIGN.md §9), S3a, AArch64: **whole message transfers** (l4v `do_normal_transfer` / `do_fault_transfer` integrity),
on top of `P4/AcIpcXfer`.

* `doNormalTransfer_noGrant`: without `grant` the transfer stays inside `XferA` (receiver registers and IPC buffer),
  for any receiver.
* `doNormalTransfer_own`: subject sender and receiver (the only case with `grant` on an endpoint): `Integrity` and
  `PasRefined`.
* `fl4DoFaultTransfer_xfer`: a scheduling-context charge frame (the timeout message resets the consumed time) followed
  by `XferA`.

Hypotheses: the receive buffer does not wrap and (subject receiver) the subject may write it. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcIpcXfer
import Fl4ProofsA64.P4.AcSched2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ### Reading registers -/

/-- A user-context computation that leaves the context alone. -/
def UserRO {α : Type} (f : UserMonad α) : Prop := ∀ uc, ∀ y ∈ (f uc).1, y.2 = uc

theorem UserRO.getRegister (r : Register) : UserRO (getRegister r) := fun uc y hy => by
  have : y = (uc.userRegs r, uc) := hy
  rw [this]

theorem UserRO.mapM {α β : Type} (f : α → UserMonad β) (h : ∀ a, UserRO (f a)) :
    ∀ l : List α, UserRO (NonDet.mapM f l)
  | [] => fun uc y hy => by
    have : y = ([], uc) := hy
    rw [this]
  | a :: rest => fun uc y hy => by
    unfold NonDet.mapM at hy
    obtain ⟨y1, hy1, h1⟩ := hy
    obtain ⟨y2, hy2, h2⟩ := h1
    have e1 := h a uc y1 hy1
    have e2 := UserRO.mapM f h rest y1.2 y2 hy2
    have e3 : y = (y1.1 :: y2.1, y2.2) := h2
    rw [e3]
    show y2.2 = uc
    rw [e2, e1]

theorem asUser_ro (t : ObjRef) {α : Type} (f : UserMonad α) (hf : UserRO f) : IsRO (asUser t f : SMonad Z α) :=
  ⟨fun σ x hx => by
    obtain ⟨tcb, uc', hk, hm, hh, he⟩ := asUser_memX hx
    have e : uc' = archTcbContextGet tcb.tcbArch := hf _ _ hm
    have e' : Function.update σ.kheap t (some (.tcb { tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch })) =
        σ.kheap := by
      rw [e]
      exact Function.update_eq_self_iff.mpr hk.symm
    rw [he, hh, e']⟩

instance roGetMessageInfo (t : ObjRef) : IsRO (getMessageInfo t : SMonad Z MessageInfo) := by
  unfold getMessageInfo
  exact roBind _ _ (h1 := asUser_ro t _ (UserRO.getRegister _)) (h2 := fun _ => roPure _)

theorem getMessageInfo_length {σ : State Z} {t : ObjRef} {x : MessageInfo × State Z}
    (h : x ∈ ((getMessageInfo t : SMonad Z MessageInfo) σ).1) :
    unat x.1.miLength ≤ msgMaxLength ∧ unat x.1.miExtraCaps ≤ msgMaxExtraCaps := by
  unfold getMessageInfo at h
  obtain ⟨y, _, h1⟩ := bind_mem h
  have e := pure_mem h1
  rw [e]
  have h120 : msgMaxLength = 120 := rfl
  have h3 : msgMaxExtraCaps = 3 := rfl
  refine ⟨?_, ?_⟩
  · rw [h120]
    show BitVec.toNat (dataToMessageInfo y.1).miLength ≤ 120
    unfold dataToMessageInfo
    dsimp only
    split
    · decide
    · rename_i hc
      exact BitVec.le_def.mp (BitVec.not_lt.mp hc)
  · rw [h3]
    show BitVec.toNat (dataToMessageInfo y.1).miExtraCaps ≤ 3
    unfold dataToMessageInfo
    dsimp only
    have hm : (mask 2 : Data).toNat = 3 := by decide
    rw [BitVec.toNat_and, hm]
    exact Nat.and_le_right

/-! ### `setMrs` and the receiver's registers -/

theorem setMessageInfo_xfer (recv : ObjRef) (B : Set ObjRef) {σ : State Z} {mi : MessageInfo} {x : Unit × State Z}
    (h : x ∈ ((setMessageInfo recv mi : SMonad Z Unit) σ).1) : XferA recv B σ x.2 :=
  asUser_setRegister_xfer recv B h

theorem zipWithMx_rel {α β γ : Type} {R : State Z → State Z → Prop} (hr : ∀ σ, R σ σ)
    (ht : ∀ a b c, R a b → R b c → R a c) (f : α → β → SMonad Z γ) :
    ∀ (l : List α) (m : List β), (∀ a ∈ l, ∀ b, ∀ σ, ∀ x ∈ (f a b σ).1, R σ x.2) →
      ∀ σ, ∀ x ∈ (NonDet.zipWithMx f l m σ).1, R σ x.2
  | [], _, _, σ, x, hx => by
    have : x = ((), σ) := by
      unfold NonDet.zipWithMx at hx; exact hx
    rw [this]; exact hr σ
  | _ :: _, [], _, σ, x, hx => by
    have : x = ((), σ) := by
      unfold NonDet.zipWithMx at hx; exact hx
    rw [this]; exact hr σ
  | a :: as_, b :: bs, h, σ, x, hx => by
    unfold NonDet.zipWithMx at hx
    obtain ⟨y, hy, h1⟩ := hx
    exact ht _ _ _ (h a (List.mem_cons_self ..) b σ y hy)
      (zipWithMx_rel hr ht f as_ bs (fun c hc => h c (List.mem_cons_of_mem _ hc)) y.2 x h1)

theorem setMrs_xfer {σ : State Z} {recv : ObjRef} {buf : Option ObjRef} {msgs : List Message} {B : Set ObjRef}
    {x : LengthType × State Z}
    (hbuf : ∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    (h : x ∈ ((setMrs recv buf msgs : SMonad Z LengthType) σ).1) : XferA recv B σ x.2 := by
  unfold setMrs at h
  obtain ⟨⟨tcb, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := (inferInstance : IsRO (NonDet.getsThe (getTcb (Z := Z) recv))).ro σ _ h1
  have hk : getTcb recv σ = some tcb := by
    unfold NonDet.getsThe at h1
    cases hg : getTcb (Z := Z) recv σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at h1
    | some a =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rw [h1.1]
  subst s1
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h4⟩ := bind_mem h3
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨⟨u, s4⟩, hy4, h5⟩ := bind_mem h4
  obtain ⟨old, _, e4⟩ := setObject_memC hy4
  have e4' := (Prod.mk.inj e4).2
  have X1 : XferA recv B σ s4 := by
    rw [e4']
    exact
      { heap := Or.inr ⟨tcb, _, getTcb_eq.mp hk, rfl⟩
        cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, rq := rfl, relq := rfl, arch := rfl
        mach := MemOnly.refl _, mem := fun _ _ => rfl }
  refine X1.trans ?_
  obtain ⟨y5, hy5, h6⟩ := bind_mem h5
  have e5 := pure_mem hy5
  subst e5
  cases buf with
  | none =>
    exact XferA.of_eq (by rw [pure_mem h6])
  | some b =>
    obtain ⟨y7, hy7, h8⟩ := bind_mem h6
    have X2 : XferA recv B s4 y7.2 := by
      refine zipWithMx_rel (R := XferA recv B) XferA.refl (fun _ _ _ => XferA.trans) _ _ _
        (fun off hoff v s z hz => ?_) s4 y7 hy7
      have hlt : off < 128 := by
        rw [List.mem_range'_1] at hoff
        have h120 : msgMaxLength = 120 := rfl
        omega
      exact storeWordOffs_xfer recv (hbuf b rfl).1 (hbuf b rfl).2 hlt hz
    rw [pure_mem h8]
    exact X2

/-! ### The normal transfer -/

/-- **`doNormalTransfer` without `grant`**: only the receiver's registers and IPC buffer change. -/
theorem doNormalTransfer_noGrant {σ : State Z} {sender recv : ObjRef} {sbuf ep rbuf : Option ObjRef} {badge : Data}
    {B : Set ObjRef} {x : Unit × State Z}
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    (h : x ∈ ((doNormalTransfer sender sbuf ep badge false recv rbuf : SMonad Z Unit) σ).1) :
    XferA recv B σ x.2 := by
  unfold doNormalTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roGetMessageInfo (Z := Z) sender).ro σ y1 hy1
  have hlen := (getMessageInfo_length hy1).1
  simp only [Bool.false_eq_true, if_false] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have X1 := copyMrs_xfer hbuf hlen hy3
  rw [e1] at X1
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := transferCaps_nil hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := setMessageInfo_xfer recv B hy5
  rw [e4] at X2
  exact (X1.trans X2).trans (asUser_setRegister_xfer recv B h5)

/-! ### Extra caps of a subject sender -/

theorem lookupCapAndSlot_own {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {ref : CapRef} {c : Cap} {sl : CslotPtr} {s' : State Z}
    (h : (Except.ok (c, sl), s') ∈ ((lookupCapAndSlot t ref : LFMonad Z (Cap × CslotPtr)) σ).1) :
    s' = σ ∧ aag.objAbs sl.1 = aag.subject ∧ capsOfState σ sl = some c := by
  unfold lookupCapAndSlot at h
  rcases bindE_mem h with ⟨p, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  swap
  · simp at h2
  have e1 : s1 = σ := (roLookupSlot (Z := Z) t ref).ro σ _ h1
  rw [e1] at h1 h2
  obtain ⟨slot, rem⟩ := p
  have hslot : aag.objAbs slot.1 = aag.subject := lookupSlotForThread_own hp hown h1
  rcases bindE_mem h2 with ⟨a, s2, h3, h4⟩ | ⟨e, s2, _, h4⟩
  swap
  · simp at h4
  obtain ⟨a', s3, ha, e3⟩ := liftE_mem h3
  obtain ⟨hc, es⟩ := getCap_memC ha
  have e4 := returnOkE_mem h4
  obtain ⟨e5, e6⟩ := Prod.mk.inj e3
  have ea : a = a' := by simpa using e5
  obtain ⟨e7, e8⟩ := Prod.mk.inj e4
  have e9 : (c, sl) = (a, slot) := by simpa using e7
  obtain ⟨ec, esl⟩ := Prod.mk.inj e9
  simp only at es
  refine ⟨?_, ?_, ?_⟩
  · rw [e8, e6, es]
  · rw [esl]; exact hslot
  · rw [esl, ec, ea]; exact hc

theorem lookupExtraCaps_own {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {f : CapRef → FMonad Z (Cap × CslotPtr)}
    (hf : ∀ cptr, ∀ y ∈ ((f cptr) σ).1, y.2 = σ ∧ ∀ c sl, y.1 = Except.ok (c, sl) →
      aag.objAbs sl.1 = aag.subject ∧ capsOfState σ sl = some c) :
    ∀ (l : List CapRef), ∀ y ∈ ((NonDetE.mapME f l : FMonad Z (List (Cap × CslotPtr))) σ).1,
      y.2 = σ ∧ ∀ cs, y.1 = Except.ok cs → cs.length = l.length ∧
        ∀ e ∈ cs, aag.objAbs e.2.1 = aag.subject ∧ capsOfState σ e.2 = some e.1
  | [], y, hy => by
    have e : y = (Except.ok [], σ) := hy
    rw [e]
    refine ⟨rfl, fun cs h => ?_⟩
    have : cs = [] := by simpa using h.symm
    rw [this]
    exact ⟨rfl, fun _ h => by cases h⟩
  | a :: rest, y, hy => by
    unfold NonDetE.mapME at hy
    rcases bindE_mem hy with ⟨b, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
    swap
    · have := hf a _ h1
      rw [h2]
      exact ⟨this.1, fun cs h => by simp at h⟩
    have F := hf a _ h1
    have e1 : s1 = σ := F.1
    rw [e1] at h2
    rcases bindE_mem h2 with ⟨bs, s2, h3, h4⟩ | ⟨er, s2, h3, h4⟩
    swap
    · have := lookupExtraCaps_own hp hown hf rest _ h3
      rw [h4]
      exact ⟨this.1, fun cs h => by simp at h⟩
    have R := lookupExtraCaps_own hp hown hf rest _ h3
    have e2 : s2 = σ := R.1
    have e3 : y = (Except.ok (b :: bs), s2) := h4
    rw [e3]
    refine ⟨e2, fun cs h => ?_⟩
    have ecs : cs = b :: bs := by simpa using h.symm
    rw [ecs]
    obtain ⟨hl, hm⟩ := R.2 bs rfl
    refine ⟨by simp [hl], fun e he => ?_⟩
    rcases List.mem_cons.mp he with h0 | h0
    · rw [h0]; exact F.2 b.1 b.2 rfl
    · exact hm e h0

set_option maxRecDepth 8000 in
/-- The caps a subject sender names: from subject slots, at most `msgMaxExtraCaps`, and reading them changes nothing. -/
theorem extraCaps_own {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {buf : Option ObjRef} {mi : MessageInfo} (hmi : unat mi.miExtraCaps ≤ msgMaxExtraCaps)
    {x : List (Cap × CslotPtr) × State Z}
    (h : x ∈ ((NonDetE.catch (lookupExtraCaps t buf mi) (fun _ => pure []) :
      SMonad Z (List (Cap × CslotPtr))) σ).1) :
    x.2 = σ ∧ x.1.length ≤ msgMaxExtraCaps ∧ CapsFromSubjectA aag σ x.1 := by
  have nil : CapsFromSubjectA aag σ [] := fun _ h => by cases h
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem h
  unfold lookupExtraCaps at h1
  have ptrs : ∀ (τ : State Z), ∀ z ∈ ((getExtraCptrs buf mi : SMonad Z (List CapRef)) τ).1,
      z.2 = τ ∧ z.1.length ≤ msgMaxExtraCaps := by
    intro τ z hz
    cases buf with
    | none =>
      unfold getExtraCptrs at hz
      have e : z = ([], τ) := hz
      rw [e]; exact ⟨rfl, Nat.zero_le _⟩
    | some b =>
      unfold getExtraCptrs at hz
      unfold NonDet.liftM at hz
      obtain ⟨w, hw, h3⟩ := hz
      have len : ∀ (l : List Nat) (τ : State Z), ∀ w ∈ (NonDet.mapM (loadWordOffs (Z := Z) b) l τ).1,
          w.2 = τ ∧ w.1.length = l.length := by
        intro l
        induction l with
        | nil =>
          intro τ w hw
          have e : w = ([], τ) := hw
          rw [e]; exact ⟨rfl, rfl⟩
        | cons a rest ih =>
          intro τ w hw
          unfold NonDet.mapM at hw
          obtain ⟨y1, hy1, g1⟩ := bind_mem hw
          obtain ⟨y2, hy2, g2⟩ := bind_mem g1
          have e1 := (roLoadWordOffs (Z := Z) b a).ro τ y1 hy1
          obtain ⟨e2, l2⟩ := ih y1.2 y2 hy2
          have e3 := pure_mem g2
          rw [e3]
          exact ⟨by show y2.2 = τ; rw [e2, e1], by simp [l2]⟩
      generalize hidx : List.range' bufferCptrIndex (bufferCptrIndex + unat mi.miExtraCaps - bufferCptrIndex) = idx at hw
      have hil : idx.length ≤ msgMaxExtraCaps := by
        rw [← hidx, List.length_range', Nat.add_sub_cancel_left]; exact hmi
      obtain ⟨e1, l1⟩ := len idx τ w hw
      have e3 : z = (w.1.map dataToCptr, w.2) := h3
      rw [e3]
      refine ⟨e1, ?_⟩
      show (w.1.map dataToCptr).length ≤ msgMaxExtraCaps
      rw [List.length_map, l1]
      exact hil
  have main : s1 = σ ∧ ∀ cs, r = Except.ok cs → cs.length ≤ msgMaxExtraCaps ∧ CapsFromSubjectA aag σ cs := by
    rcases bindE_mem h1 with ⟨cptrs, s2, g1, g2⟩ | ⟨er, s2, g1, g2⟩
    swap
    · obtain ⟨a, s', ha, e⟩ := liftE_mem g1
      simp at e
    obtain ⟨a, s', ha, e⟩ := liftE_mem g1
    obtain ⟨e5, e6⟩ := Prod.mk.inj e
    have ec : cptrs = a := by simpa using e5
    obtain ⟨es, ln⟩ := ptrs σ _ ha
    have e2 : s2 = σ := e6.trans es
    rw [e2] at g2
    have M := lookupExtraCaps_own (f := fun cptr => capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot t cptr)
      hp hown (fun cptr y hy => by
        unfold capFaultOnFailure NonDetE.handleE at hy
        obtain ⟨⟨r, s3⟩, k1, k2⟩ := bind_mem hy
        have e3 : s3 = σ := by
          have : IsRO (lookupCapAndSlot t cptr : LFMonad Z (Cap × CslotPtr)) := by
            unfold lookupCapAndSlot
            exact roBindE (roLookupSlot _ _) fun _ => roBindE (roLiftE _) fun _ => roReturnOk _
          exact this.ro σ _ k1
        cases r with
        | ok v =>
          have k3 : y = (Except.ok v, s3) := k2
          rw [k3]
          refine ⟨e3, fun c sl h => ?_⟩
          have ev : v = (c, sl) := by simpa using h
          rw [ev] at k1
          exact (lookupCapAndSlot_own hp hown k1).2
        | error er =>
          have k3 := throwE_mem k2
          rw [k3]
          exact ⟨e3, fun c sl h => by simp at h⟩) cptrs _ g2
    refine ⟨M.1, fun cs hcs => ?_⟩
    obtain ⟨hl, hm⟩ := M.2 cs hcs
    refine ⟨by rw [hl, ec]; exact ln, fun e he => ?_⟩
    obtain ⟨a1, a2⟩ := hm e he
    refine ⟨a1, fun c0 h0 => ?_⟩
    rw [a2] at h0
    cases h0
    exact AuthDerived.refl _
  obtain ⟨es, hm⟩ := main
  cases r with
  | ok cs =>
    have e : x = (cs, s1) := h2
    rw [e]; exact ⟨es, hm cs rfl⟩
  | error er =>
    have e : x = ([], s1) := h2
    rw [e]; exact ⟨es, Nat.zero_le _, nil⟩

/-- **`doNormalTransfer` between a subject sender and a subject receiver** (every endpoint transfer with `grant`). -/
theorem doNormalTransfer_own {σ : State Z} (hp : PasRefined aag σ) {sender recv : ObjRef}
    (hs : aag.objAbs sender = aag.subject) (hr : aag.objAbs recv = aag.subject)
    {sbuf ep rbuf : Option ObjRef} {badge : Data} {grant : Bool}
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, aag.objAbs a = aag.subject ∨ aag.hasAuthTo {aag.subject} .write a)
    {x : Unit × State Z}
    (h : x ∈ ((doNormalTransfer sender sbuf ep badge grant recv rbuf : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  let B : Set ObjRef := {a | ∃ b, rbuf = some b ∧ a ∈ ptrRange b msgAlignBits}
  have hB : ∀ a ∈ B, aag.objAbs a = aag.subject ∨ aag.hasAuthTo {aag.subject} .write a := by
    rintro a ⟨b, hb, ha⟩
    exact (hbuf b hb).2 a ha
  have hbuf' : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B :=
    fun b hb => ⟨(hbuf b hb).1, fun a ha => ⟨b, hb, ha⟩⟩
  unfold doNormalTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roGetMessageInfo (Z := Z) sender).ro σ y1 hy1
  obtain ⟨hlen, hextra⟩ := getMessageInfo_length hy1
  rw [e1] at h1
  have split : ∃ y2 : List (Cap × CslotPtr) × State Z,
      (y2.2 = σ ∧ y2.1.length ≤ msgMaxExtraCaps ∧ CapsFromSubjectA aag σ y2.1) ∧
      x ∈ ((do
        let mrs ← copyMrs sender sbuf recv rbuf y1.1.miLength
        let mi' ← transferCaps y1.1 y2.1 ep recv rbuf
        setMessageInfo recv ⟨mrs, mi'.miExtraCaps, mi'.miCapsUnwrapped, y1.1.miLabel⟩
        asUser recv <| setRegister badge_register badge : SMonad Z Unit) y2.2).1 := by
    cases grant with
    | true =>
      dsimp only [letFun] at h1
      simp only [if_true] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      exact ⟨y2, extraCaps_own hp hs hextra hy2, h2⟩
    | false =>
      dsimp only [letFun] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      refine ⟨y2, ?_, h2⟩
      rw [pure_mem hy2]
      exact ⟨rfl, Nat.zero_le _, fun _ h => by cases h⟩
  obtain ⟨y2, ⟨e2, hcl, hcs⟩, h2⟩ := split
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have X1 := copyMrs_xfer hbuf' hlen hy3
  rw [e2] at X1
  have hcaps : capsOfState y3.2 = capsOfState σ := by
    rcases X1.heap with e | ⟨t, regs, k, e⟩
    · exact capsOfState_of_kheap e
    · exact capsOfState_update_same (new := .tcb { t with tcbArch := setRegs t.tcbArch regs }) k e rfl
  have P3 := X1.pas hp
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have T := transferCaps_own P3 hr hcl
    (fun e he => ⟨(hcs e he).1, fun c0 h0 => (hcs e he).2 c0 (by rwa [hcaps] at h0)⟩) hbuf hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := (setMessageInfo_xfer recv B hy5).trans (asUser_setRegister_xfer recv B h5)
  exact ⟨Integrity.trans (X1.integrity_own hr hB) (Integrity.trans T.1 (X2.integrity_own hr hB)), X2.pas T.2⟩

/-! ### The fault transfer -/

theorem makeArchFaultMsg_ro (f : ArchFault) (t : ObjRef) : IsRO (makeArchFaultMsg f t : SMonad Z (Data × List Data)) := by
  cases f <;> unfold makeArchFaultMsg
  case vmFault v d => exact roBind _ _ (h1 := asUser_ro t _ (UserRO.getRegister _)) (h2 := fun _ => roPure _)
  all_goals first
    | exact roPure _
    | exact roBind _ _ (h1 := roPure _) (h2 := fun _ => roPure _)

theorem fl4MakeFaultMsg_fc (f : Fault) (t : ObjRef) : FCOp (fl4MakeFaultMsg f t : SMonad Z (Data × List Data)) := by
  have ofRO : ∀ {α : Type} {m : SMonad Z α}, IsRO m → FCOp m := by
    intro α m h σ x hx
    rw [h.ro σ x hx]
    exact FrameC.refl _
  have reg : ∀ (l : List Register), FCOp (asUser t (NonDet.mapM getRegister l) : SMonad Z (List Word)) :=
    fun l => ofRO (asUser_ro t _ (UserRO.mapM _ UserRO.getRegister l))
  cases f with
  | timeout badge =>
    unfold fl4MakeFaultMsg
    refine FCOp.bind (FCOp.getsThe _) fun tcb => ?_
    cases tcb.tcbSchedContext with
    | none => exact FCOp.pure _
    | some sc =>
      refine FCOp.bind ?_ fun _ => FCOp.pure _
      unfold fl4SchedContextUpdateConsumed schedContextUpdateConsumedWith
      refine FCOp.bind (inferInstance : IsFC (getSchedContext (Z := Z) sc)).fc fun s => ?_
      refine FCOp.bind (FCOp.pure _) fun c => ?_
      refine FCOp.ite _ ?_ ?_ <;>
        exact FCOp.bind (FCOp.updateSchedContext _ _ (Fact.out)) fun _ => FCOp.pure _
  | capFault c rp lf =>
    unfold fl4MakeFaultMsg makeFaultMsg
    exact FCOp.bind (ofRO (asUser_ro t _ (UserRO.getRegister _))) fun _ => FCOp.pure _
  | unknownSyscallException n =>
    unfold fl4MakeFaultMsg makeFaultMsg
    exact FCOp.bind (reg _) fun _ => FCOp.pure _
  | userException e c =>
    unfold fl4MakeFaultMsg makeFaultMsg
    exact FCOp.bind (reg _) fun _ => FCOp.pure _
  | archFault af =>
    unfold fl4MakeFaultMsg makeFaultMsg
    exact ofRO (makeArchFaultMsg_ro af t)

/-- **`fl4DoFaultTransfer`**: a charge frame (timeout message), then only the receiver's registers and buffer. -/
theorem fl4DoFaultTransfer_xfer {σ : State Z} {badge : Data} {sender recv : ObjRef} {buf : Option ObjRef}
    {B : Set ObjRef} {x : Unit × State Z}
    (hbuf : ∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    (h : x ∈ ((fl4DoFaultTransfer badge sender recv buf : SMonad Z Unit) σ).1) :
    ∃ σ1, FrameC σ σ1 ∧ XferA recv B σ1 x.2 := by
  unfold fl4DoFaultTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro σ y1 hy1
  rw [e1] at h1
  have split : ∃ f, x ∈ ((do
        let r ← fl4MakeFaultMsg f sender
        match r with
        | (label, msg) => do
          let sent ← setMrs recv buf msg
          setMessageInfo recv ⟨sent, 0, 0, label⟩
          asUser recv <| setRegister badge_register badge : SMonad Z Unit) σ).1 := by
    cases hf : y1.1 with
    | none =>
      rw [hf] at h1
      dsimp only [letFun] at h1
      obtain ⟨y2, hy2, _⟩ := bind_mem h1
      simp [NonDet.fail] at hy2
    | some f =>
      rw [hf] at h1
      dsimp only [letFun] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      rw [pure_mem hy2] at h2
      exact ⟨f, h2⟩
  obtain ⟨f, h2⟩ := split
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have F := fl4MakeFaultMsg_fc f sender σ y3 hy3
  obtain ⟨⟨label, msg⟩, s3⟩ := y3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have X1 := setMrs_xfer hbuf hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := setMessageInfo_xfer recv B hy5
  exact ⟨s3, F, (X1.trans X2).trans (asUser_setRegister_xfer recv B h5)⟩

end

end Fl4ProofsA64.P4
