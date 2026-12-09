/-
P4 (DESIGN.md §9), S3b L2, AArch64: **the Ext map decoders and `Fl4ArchInvOk` of every non-`spec`, non-VCPU outcome of
`fl4ArchDecodeInvocation`** (`fl4ArchDecode_ext_ok`).

* `extLookupSlot_ok`: the slot `extLookupSlot` stops at, from the root the subject's ASID names, is in a table of the subject
  reached with the position's shift (the Ext twin of `lookupSlot_owned`).
* `decodeS2PageMap_ok`, `decodeHighPageMap_ok`, `decodeS2PageTableMap_ok`, `decodeHighPageTableMap_ok`: `ExtInvOk` of `.map`.
* `fl4ArchDecode_ext_ok`: with `decodeDeriveSubframe_ok`, `decodeExtAsidPoolAssign_ok`, the unmaps and the flushes.

Premises (arguments): [P] `hI` (`s2IpaBits = 40`). New module.
-/
import Fl4ProofsA64.P4.AcExtDec1
import Fl4ProofsA64.P4.AcArchSpecS3b
import Fl4ProofsA64.P4.AcVsExtWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem bindE_ro {ε α β : Type} {σ s' : State Unit} {m : NonDetE (State Unit) ε α} [IsROE m]
    {f : α → NonDetE (State Unit) ε β} {b : β} (h : (Except.ok b, s') ∈ ((m >>= f : NonDetE (State Unit) ε β) σ).1) :
    ∃ a, (Except.ok a, σ) ∈ (m σ).1 ∧ (Except.ok b, s') ∈ ((f a) σ).1 := by
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  have e : s1 = σ := IsROE.ro (m := m) σ _ h1
  rw [e] at h1 h2
  exact ⟨a, h1, h2⟩

theorem findExtRoot_ok {k : ExtRootKind} {asid : Asid} {σ s' : State Unit} {r : ObjRef}
    (h : (Except.ok r, s') ∈ ((findExtRoot k asid : LFMonad Unit ObjRef) σ).1) :
    vspaceForAsid asid σ = some r ∧ rootKindAt σ r = k := by
  unfold findExtRoot findAnyRootForAsid at h
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨o, s2, h3, h4⟩ := bindE_ok h1
  obtain ⟨ho, hs2⟩ := Prod.mk.inj (show (o, s2) = (vspaceForAsid asid σ, σ) from liftE_ok h3)
  rw [hs2] at h4
  subst ho
  cases hv : vspaceForAsid asid σ with
  | none =>
    rw [hv] at h4
    exact (throwE_mem' h4).elim
  | some q =>
    rw [hv] at h4
    obtain ⟨ea, es⟩ := returnOk_ok (show (Except.ok a, s1) ∈ ((NonDetE.returnOk q : LFMonad Unit ObjRef) σ).1 from h4)
    rw [es] at h2
    obtain ⟨kd, s3, h5, h6⟩ := bindE_ok h2
    obtain ⟨hk, hs3⟩ := Prod.mk.inj (show (kd, s3) = (rootKindAt σ a, σ) from liftE_ok h5)
    rw [hs3] at h6
    obtain ⟨hkd, h7⟩ := unlessE_ok h6
    have er := (returnOk_ok h7).1
    refine ⟨?_, by rw [er, ← hk]; exact hkd⟩
    rw [er, ea]
    try exact hv

theorem checkExtRoot_ok {k : ExtRootKind} {vcap : Cap} {n : Nat} {σ s' : State Unit} {r : ObjRef × Asid}
    (h : (Except.ok r, s') ∈ ((checkExtRoot k vcap n : SEMonad Unit (ObjRef × Asid)) σ).1) :
    ∃ c : ExtArchCap, vcap = .archObjectCap (.ext c) ∧ c.mapData = some r.2 ∧ r.1 = c.objRef ∧
      vspaceForAsid r.2 σ = some r.1 ∧ rootKindAt σ r.1 = k := by
  unfold checkExtRoot at h
  obtain ⟨c, rfl⟩ : ∃ c, vcap = .archObjectCap (.ext c) := by
    cases vcap with
    | archObjectCap ac =>
      cases ac with
      | ext c => exact ⟨c, rfl⟩
      | _ => exact (throwE_mem' h).elim
    | _ => exact (throwE_mem' h).elim
  try dsimp only at h
  cases hmd : c.mapData with
  | none => rw [hmd] at h; exact (throwE_mem' h).elim
  | some asid =>
  rw [hmd] at h
  try dsimp only at h
  by_cases hkk : c.rootKind = k
  swap
  · rw [if_neg hkk] at h; exact (throwE_mem' h).elim
  rw [if_pos hkk] at h
  obtain ⟨q, s1, h1, h2⟩ := bindE_ok h
  have hfind : vspaceForAsid asid σ = some q ∧ rootKindAt σ q = k := by
    unfold lookupErrorOnFailure at h1
    rcases handleE_ok_mem h1 with h3 | ⟨e, s0, -, h4⟩
    · exact findExtRoot_ok h3
    · exact (throwE_mem' h4).elim
  obtain ⟨hne, h3⟩ := whenE_ok h2
  have er := (returnOk_ok h3).1
  have e := not_not.1 hne
  subst er
  rw [e] at hfind
  exact ⟨c, rfl, hmd, rfl, hfind.1, hfind.2⟩

/-- The held root cap the check accepts: its ASID is the subject's and names a root of kind `k`. -/
theorem extRoot_held {k : ExtRootKind} {vcap : Cap} {n : Nat} {σ s' : State Unit} {r : ObjRef × Asid} {sl : CslotPtr}
    (hp : PasRefined aag σ) (hv : HeldAt aag σ sl vcap)
    (h : (Except.ok r, s') ∈ ((checkExtRoot k vcap n : SEMonad Unit (ObjRef × Asid)) σ).1) :
    aag.asidAbs r.2 = aag.subject ∧ vspaceForAsid r.2 σ = some r.1 ∧ rootKindAt σ r.1 = k := by
  obtain ⟨c, hc, hmd, hr, hvs, hk⟩ := checkExtRoot_ok h
  have hcap := hv.cap
  rw [hc] at hcap
  have hm : r.2 ∈ acapAsid (.ext c) := by
    cases c <;> simp [ExtArchCap.mapData] at hmd <;> exact hmd
  exact ⟨cap_asid_owned hp hcap hv.own hm, hvs, hk⟩

theorem extLookupSlot_ok {σ : State Unit} (hp : PasRefined aag σ) {k : ExtRootKind} (hk : k ≠ .stage1) {asid : Asid}
    {r : ObjRef} (hv : vspaceForAsid asid σ = some r) (hkd : rootKindAt σ r = k) (hasid : aag.asidAbs asid = aag.subject)
    (va : Word) : ExtPosOK σ (fun q => aag.objAbs q = aag.subject) (extLookupSlot σ k.geom r va) := by
  have hr := (vspaceForAsid_reach hv).1
  rw [rootShift_of_kind hk hkd] at hr
  exact extWalkN_ok (fun q sh ko e h1 h2 h3 h4 h5 h6 => owned_child hp h4 h1 h2 h3 h5 h6) va _ _
    (extTopPos_ok _ va hr (vspaceForAsid_owned hp hv hasid))

/-! ## Frame maps -/

/-- The new mapped cap of a held frame (plain or Stage-2) is `CapPolicyOk`. -/
theorem CapPolicyOk.mapFrameCap {σ : State Unit} {x p : ObjRef} {R : CapRights} {sz : VMPageSize} {d : Bool}
    {held new : ArchCap} {asid : Asid} {v : VSpaceRef} (hp : PasRefined aag σ)
    (h : CapPolicyOk aag σ x (.archObjectCap held)) (hx : aag.objAbs x = aag.subject)
    (ha : aag.asidAbs asid = aag.subject)
    (hheld : (∃ m, held = .frameCap p R sz d m) ∨ ∃ m, held = .ext (.stage2FrameCap p R sz d m))
    (hnew : new = .frameCap p R sz d (some (asid, v)) ∨ new = .ext (.stage2FrameCap p R sz d (some (asid, v)))) :
    CapPolicyOk aag σ x (.archObjectCap new) := by
  have robj : objRefsAc (.archObjectCap new) = objRefsAc (.archObjectCap held) := by
    rcases hheld with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hnew with rfl | rfl <;> rfl
  have rauth : capAuthConferred (.archObjectCap new) = capAuthConferred (.archObjectCap held) := by
    rcases hheld with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hnew with rfl | rfl <;> rfl
  exact
  { objs := fun a o ho hau => h.objs a o (robj ▸ ho) (rauth ▸ hau)
    untyped := fun o ho => by simp [untypedRange] at ho
    reply := fun r r' _ _ _ hc => by cases hc
    replyLbl := fun r r' hc => by cases hc
    replyGrantOk := fun r r' hc => by cases hc
    asid := fun a asid' hc hm => by
      cases hc
      have e : asid' = asid := by
        rcases hnew with rfl | rfl <;>
        · obtain ⟨v', hv'⟩ := hm
          exact ((Prod.mk.inj (Option.some.inj hv')).1).symm
      rw [e, hx, ha]
      exact hp.wf.2.1 _
    irq := fun i hi => by simp [capIrqsControlled] at hi }

theorem mapPre_invalid {σ : State Unit} (Q : ObjRef) : MapPre aag σ Q .invalidPTE where
  edges sh x _ hx := by
    obtain ⟨-, ⟨pa, sm, ab, rt, he, -⟩ | ⟨ht, -⟩⟩ := hx
    · cases he
    · simp [PTE.isPageTablePTE] at ht
  newTbl h := by simp [PTE.isPageTablePTE] at h

theorem mapPre_user {σ : State Unit}
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    {Q p : ObjRef} {R : CapRights} {sz : VMPageSize} {rm : Data} {at' : VMAttributes}
    (hQ : aag.objAbs Q = aag.subject) (hQr : VsReach σ Q (pageBitsForSize sz))
    (hobj : ∀ o a, o ∈ ptrRange p (pageBitsForSize sz) → a ∈ vspaceCapRightsToAuth R →
      (aag.subject, a, aag.objAbs o) ∈ aag.policy) :
    MapPre aag σ Q (makeUserPte (addrFromPPtr p) at' (maskVmRights R (dataToRights rm)) R sz) where
  edges sh x hr hx := by
    obtain ⟨-, hx | ⟨hpt, -⟩⟩ := hx
    · obtain ⟨pa, sm, ab, rt, he, hxr, hxa⟩ := hx
      simp only [makeUserPte, PTE.pagePTE.injEq] at he
      obtain ⟨rfl, -, rfl, rfl⟩ := he
      have hsh : sh = pageBitsForSize sz := lvUniq _ _ _ hr hQr
      subst hsh
      rw [ptrFromPAddr_addrFromPPtr] at hxr
      rw [hQ]
      exact hobj _ _ hxr (pteAuth_mask hxa)
    · simp [makeUserPte, PTE.isPageTablePTE] at hpt
  newTbl hpt := by simp [makeUserPte, PTE.isPageTablePTE] at hpt

theorem held_frame_objs {σ : State Unit} (hp : PasRefined aag σ) {cte : CslotPtr} {held : ArchCap} {p : ObjRef}
    {R : CapRights} {sz : VMPageSize} {d : Bool} (hc : HeldAt aag σ cte (.archObjectCap held))
    (hheld : (∃ m, held = .frameCap p R sz d m) ∨ ∃ m, held = .ext (.stage2FrameCap p R sz d m)) :
    ∀ o a, o ∈ ptrRange p (pageBitsForSize sz) → a ∈ vspaceCapRightsToAuth R →
      (aag.subject, a, aag.objAbs o) ∈ aag.policy := by
  intro o a ho ha
  have h := CapPolicyOk.of_slot hp hc.cap
  rw [← hc.own]
  rcases hheld with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> exact h.objs a o ho ha

theorem decodeS2PageMapAt_ok {σ : State Unit} (hp : PasRefined aag σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    {cte : CslotPtr} {held : ArchCap} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {d : Bool}
    {md : Option (Asid × VSpaceRef)} {r : ObjRef} {asid : Asid} {vaddr rm attr : Data} {s' : State Unit}
    {inv : ExtVSpaceInvocation} (hc : HeldAt aag σ cte (.archObjectCap held))
    (hheld : (∃ m, held = .frameCap p R sz d m) ∨ ∃ m, held = .ext (.stage2FrameCap p R sz d m))
    (hasid : aag.asidAbs asid = aag.subject) (hvs : vspaceForAsid asid σ = some r) (hk : rootKindAt σ r = .stage2)
    (h : (Except.ok inv, s') ∈ ((decodeS2PageMapAt cte p R sz d md r asid vaddr rm attr :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  unfold decodeS2PageMapAt at h
  obtain ⟨-, -, h⟩ := bindE_ro h
  try dsimp only at h
  have key : ∀ {s'}, (Except.ok inv, s') ∈ ((do
      let pos ← NonDetE.liftE <| NonDet.gets fun s : State Unit => extLookupSlot s s2Geom r vaddr
      NonDetE.unlessE (pos.shift = pageBitsForSize sz) <|
        NonDetE.throwError (.failedLookup false (.missingCapability pos.shift))
      let vm := maskVmRights R (dataToRights rm)
      if vm = ∅ then
        NonDetE.returnOk <| .map (.frameCap p R sz d none) cte .invalidPTE pos.slot
      else
        NonDetE.returnOk <| .map (.ext (.stage2FrameCap p R sz d (some (asid, vaddr)))) cte
          (makeUserPte (addrFromPPtr p) (attribsFromWord attr) vm R sz) pos.slot :
      SEMonad Unit ExtVSpaceInvocation) σ).1 → ExtInvOk aag σ inv := by
    intro s' h
    obtain ⟨pos, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨hpos, hs1⟩ := Prod.mk.inj (show (pos, s1) = (extLookupSlot σ s2Geom r vaddr, σ) from liftE_ok h1)
    rw [hs1] at h2
    obtain ⟨hsh, h3⟩ := unlessE_ok h2
    have hok := extLookupSlot_ok hp (k := .stage2) (by decide) hvs hk hasid vaddr
    rw [show ExtRootKind.stage2.geom = s2Geom from rfl, ← hpos] at hok
    obtain ⟨hr, hQ⟩ := hok
    rw [hsh] at hr
    try dsimp only at h3
    split at h3
    · have ei := (returnOk_ok h3).1
      subst ei
      refine ⟨hc.own, ?_, hQ, mapPre_invalid _⟩
      refine CapPolicyOk.of_derived (CapPolicyOk.of_slot hp hc.cap) ?_ (fun _ _ h => h)
      rcases hheld with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact derived_unmapped_frame _ _ _ _ _
      · exact derived_unmapped_s2frame _ _ _ _ _
    · have ei := (returnOk_ok h3).1
      subst ei
      exact ⟨hc.own, CapPolicyOk.mapFrameCap hp (CapPolicyOk.of_slot hp hc.cap) hc.own hasid hheld (Or.inr rfl), hQ,
        mapPre_user lvUniq hQ hr (held_frame_objs hp hc hheld)⟩
  cases md with
  | none =>
    try dsimp only at h
    obtain ⟨-, h⟩ := whenE_ok h
    exact key h
  | some av =>
    obtain ⟨a', v'⟩ := av
    try dsimp only at h
    obtain ⟨-, h⟩ := whenE_ok h
    obtain ⟨-, h⟩ := whenE_ok h
    exact key h

theorem decodeS2PageMap_ok {σ : State Unit} (hp : PasRefined aag σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    {cte vsl : CslotPtr} {frame : ArchCap} {vcap : Cap} {vaddr rm attr : Data} {s' : State Unit}
    {inv : ExtVSpaceInvocation} (hc : HeldAt aag σ cte (.archObjectCap frame)) (hv : HeldAt aag σ vsl vcap)
    (h : (Except.ok inv, s') ∈ ((decodeS2PageMap cte frame vcap vaddr rm attr :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  have no : (Except.ok inv, s') ∈ ((NonDetE.liftE NonDet.fail : SEMonad Unit ExtVSpaceInvocation) σ).1 → False :=
    fun h => fail_no (liftE_ok h)
  unfold decodeS2PageMap at h
  split at h
  · obtain ⟨⟨r, asid⟩, h1, h⟩ := bindE_ro h
    obtain ⟨ha, hvs, hk⟩ := extRoot_held hp hv h1
    try dsimp only at h
    obtain ⟨-, h⟩ := whenE_ok h
    exact decodeS2PageMapAt_ok hp lvUniq hc (Or.inl ⟨_, rfl⟩) ha hvs hk h
  · obtain ⟨⟨r, asid⟩, h1, h⟩ := bindE_ro h
    obtain ⟨ha, hvs, hk⟩ := extRoot_held hp hv h1
    try dsimp only at h
    exact decodeS2PageMapAt_ok hp lvUniq hc (Or.inr ⟨_, rfl⟩) ha hvs hk h
  · exact (no h).elim

theorem decodeHighPageMap_ok {σ : State Unit} (hp : PasRefined aag σ)
    (lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh')
    {cte vsl : CslotPtr} {frame : ArchCap} {vcap : Cap} {vaddr rm attr : Data} {s' : State Unit}
    {inv : ExtVSpaceInvocation} (hc : HeldAt aag σ cte (.archObjectCap frame)) (hv : HeldAt aag σ vsl vcap)
    (h : (Except.ok inv, s') ∈ ((decodeHighPageMap cte frame vcap vaddr rm attr :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  have no : (Except.ok inv, s') ∈ ((NonDetE.liftE NonDet.fail : SEMonad Unit ExtVSpaceInvocation) σ).1 → False :=
    fun h => fail_no (liftE_ok h)
  unfold decodeHighPageMap at h
  split at h
  case h_2 => exact (no h).elim
  rename_i p R sz d md
  obtain ⟨⟨r, asid⟩, h1, h⟩ := bindE_ro h
  obtain ⟨hasid, hvs, hk⟩ := extRoot_held hp hv h1
  try dsimp only at h
  obtain ⟨-, -, h⟩ := bindE_ro h
  have key : ∀ {s'}, (Except.ok inv, s') ∈ ((do
      let last := vaddr + mask (pageBitsForSize sz)
      NonDetE.whenE (vaddr < highVSpaceBase ∨ last ≥ highVSpaceTop ∨ last < vaddr) <|
        NonDetE.throwError (.invalidArgument 0)
      let pos ← NonDetE.liftE <| NonDet.gets fun s : State Unit => extLookupSlot s highGeom r vaddr
      NonDetE.unlessE (pos.shift = pageBitsForSize sz) <|
        NonDetE.throwError (.failedLookup false (.missingCapability pos.shift))
      let vm := maskVmRights R (dataToRights rm)
      NonDetE.returnOk <| .map (.frameCap p R sz d (some (asid, vaddr))) cte
        (makeUserPte (addrFromPPtr p) (attribsFromWord attr) vm R sz) pos.slot :
      SEMonad Unit ExtVSpaceInvocation) σ).1 → ExtInvOk aag σ inv := by
    intro s' h
    try dsimp only at h
    obtain ⟨-, h⟩ := whenE_ok h
    obtain ⟨pos, s1, h1, h2⟩ := bindE_ok h
    obtain ⟨hpos, hs1⟩ := Prod.mk.inj (show (pos, s1) = (extLookupSlot σ highGeom r vaddr, σ) from liftE_ok h1)
    rw [hs1] at h2
    obtain ⟨hsh, h3⟩ := unlessE_ok h2
    have hok := extLookupSlot_ok hp (k := .high) (by decide) hvs hk hasid vaddr
    rw [show ExtRootKind.high.geom = highGeom from rfl, ← hpos] at hok
    obtain ⟨hr, hQ⟩ := hok
    rw [hsh] at hr
    try dsimp only at h3
    have ei := (returnOk_ok h3).1
    subst ei
    have hheld : (∃ m, ArchCap.frameCap p R sz d md = .frameCap p R sz d m) ∨
        ∃ m, ArchCap.frameCap p R sz d md = .ext (.stage2FrameCap p R sz d m) := Or.inl ⟨_, rfl⟩
    exact ⟨hc.own, CapPolicyOk.mapFrameCap hp (CapPolicyOk.of_slot hp hc.cap) hc.own hasid hheld (Or.inl rfl), hQ,
      mapPre_user lvUniq hQ hr (held_frame_objs hp hc hheld)⟩
  cases md with
  | none =>
    try dsimp only at h
    first
      | exact key h
      | (obtain ⟨-, -, h⟩ := bindE_ro h; exact key h)
  | some av =>
    obtain ⟨a', v'⟩ := av
    try dsimp only at h
    obtain ⟨-, h⟩ := whenE_ok h
    obtain ⟨-, h⟩ := whenE_ok h
    exact key h

/-! ## Table maps -/

theorem tableMap_inv {σ : State Unit} (hp : PasRefined aag σ)
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    {k : ExtRootKind} (hk : k ≠ .stage1) {cte : CslotPtr} {p r : ObjRef} {asid : Asid} {vaddr va' : Word}
    (hc : HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)))
    (hasid : aag.asidAbs asid = aag.subject) (hvs : vspaceForAsid asid σ = some r) (hkd : rootKindAt σ r = k) :
    ExtInvOk aag σ (.map (.pageTableCap p .normalPtT (some (asid, va'))) cte (.pageTablePTE (ppnFromPptr p))
      (extLookupSlot σ k.geom r vaddr).slot) := by
  obtain ⟨hr, hQ⟩ := extLookupSlot_ok hp hk hvs hkd hasid vaddr
  obtain ⟨hpp, ⟨pt0, hk0, hemp⟩, hnr⟩ := hunm cte p hc
  have hpol := (CapPolicyOk.of_slot hp hc.cap).setPtMap hp hc.own hasid va'
  refine ⟨hc.own, hpol, hQ, ⟨fun sh x _ hx => ?_, fun _ => ?_⟩⟩
  · obtain ⟨-, hx | ⟨-, hx⟩⟩ := hx
    · obtain ⟨pa, sm, ab, rt, he, -⟩ := hx
      cases he
    · subst hx
      rw [hpp, hQ, ← hc.own]
      exact hpol.objs .control p (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
        (by simp [capAuthConferred, archCapAuthConferred])
  · exact ⟨pt0, by rw [hpp]; exact hk0, hemp, by rw [hpp]; exact fun e => hnr _ _ hr e.symm⟩

theorem decodeS2PageTableMap_ok {σ : State Unit} (hp : PasRefined aag σ)
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    {cte vsl : CslotPtr} {p : ObjRef} {vcap : Cap} {vaddr : Data} {s' : State Unit} {inv : ExtVSpaceInvocation}
    (hc : HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none))) (hv : HeldAt aag σ vsl vcap)
    (h : (Except.ok inv, s') ∈ ((decodeS2PageTableMap cte (.pageTableCap p .normalPtT none) vcap vaddr :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  unfold decodeS2PageTableMap at h
  try dsimp only at h
  obtain ⟨⟨r, asid⟩, h1, h⟩ := bindE_ro h
  obtain ⟨hasid, hvs, hk⟩ := extRoot_held hp hv h1
  try dsimp only at h
  obtain ⟨-, h⟩ := whenE_ok h
  obtain ⟨pos, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨hpos, hs1⟩ := Prod.mk.inj (show (pos, s1) = (extLookupSlot σ s2Geom r vaddr, σ) from liftE_ok h1)
  rw [hs1] at h2
  obtain ⟨old, -, h2⟩ := bindE_ro h2
  obtain ⟨-, h3⟩ := whenE_ok h2
  have ei := (returnOk_ok h3).1
  rw [ei, hpos]
  exact tableMap_inv hp hunm (k := .stage2) (by decide) hc hasid hvs hk

theorem decodeHighPageTableMap_ok {σ : State Unit} (hp : PasRefined aag σ)
    (hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p)
    {cte vsl : CslotPtr} {p : ObjRef} {vcap : Cap} {vaddr : Data} {s' : State Unit} {inv : ExtVSpaceInvocation}
    (hc : HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none))) (hv : HeldAt aag σ vsl vcap)
    (h : (Except.ok inv, s') ∈ ((decodeHighPageTableMap cte (.pageTableCap p .normalPtT none) vcap vaddr :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  unfold decodeHighPageTableMap at h
  try dsimp only at h
  obtain ⟨⟨r, asid⟩, h1, h⟩ := bindE_ro h
  obtain ⟨hasid, hvs, hk⟩ := extRoot_held hp hv h1
  try dsimp only at h
  obtain ⟨-, h⟩ := whenE_ok h
  obtain ⟨pos, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨hpos, hs1⟩ := Prod.mk.inj (show (pos, s1) = (extLookupSlot σ highGeom r vaddr, σ) from liftE_ok h1)
  rw [hs1] at h2
  obtain ⟨old, -, h2⟩ := bindE_ro h2
  obtain ⟨-, h3⟩ := whenE_ok h2
  have ei := (returnOk_ok h3).1
  rw [ei, hpos]
  exact tableMap_inv hp hunm (k := .high) (by decide) hc hasid hvs hk

/-! ## The dispatcher -/

theorem extKindOfAsid_ne {asid : Asid} {σ s' : State Unit} {k : ExtRootKind}
    (h : (some k, s') ∈ ((extKindOfAsid asid : SMonad Unit (Option ExtRootKind)) σ).1) : k ≠ .stage1 := by
  unfold extKindOfAsid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e := congrArg Prod.fst (pure_mem h1)
  rintro rfl
  dsimp only at e
  split at e
  · cases e
  · rename_i hne
    exact hne e.symm

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {nA : U64}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState} {Lb : Type} {aag : PASA Lb}

set_option maxHeartbeats 4000000 in
/-- **`Fl4ArchInvOk` of every decoded arch invocation outside the `spec` and VCPU arms.** -/
theorem fl4ArchDecode_ext_ok
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hI : fl4A64Platform.s2IpaBits = 40) (hp : PasRefined aag σ)
    {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {inv : Fl4ArchInvocation} {s' : State Unit}
    (hc : HeldAt aag σ cte (.archObjectCap cap)) (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hns : ∀ i, inv ≠ .spec i) (hnv : ∀ i, inv ≠ .vcpu i)
    (h : (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex :
      SEMonad Unit Fl4ArchInvocation) σ).1) :
    Fl4ArchInvOk aag σ inv := by
  have lvUniq : ∀ q sh sh', VsReach σ q sh → VsReach σ q sh' → sh = sh' := fun q sh sh' => lvUniq_of_entry X hI
  have hunm : ∀ cte p, HeldAt aag σ cte (.archObjectCap (.pageTableCap p .normalPtT none)) → UnmTblOk σ p :=
    fun cte p hh => unmTbl_of_entry X hI hh.holder hh.cap
  have spec : ∀ {m : SEMonad Unit ArchInvocation} {s'},
      (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.spec m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      Fl4ArchInvOk aag σ inv := by
    intro m s' h
    obtain ⟨a, hb, -⟩ := liftME_ok h
    exact absurd hb (hns a)
  have vc : ∀ {m : SEMonad Unit Fl4VcpuInvocation} {s'},
      (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.vcpu m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      Fl4ArchInvOk aag σ inv := by
    intro m s' h
    obtain ⟨a, hb, -⟩ := liftME_ok h
    exact absurd hb (hnv a)
  have tc : ∀ {m : SEMonad Unit ObjRef} {s'},
      (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.testAndClearAccessed m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      Fl4ArchInvOk aag σ inv := by
    intro m s' h
    obtain ⟨a, hb, -⟩ := liftME_ok h
    rw [hb]; trivial
  have ext : ∀ {m : SEMonad Unit ExtVSpaceInvocation} {s'},
      (∀ {i s'}, (Except.ok i, s') ∈ (m σ).1 → ExtInvOk aag σ i) →
      (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.extVSpace m : SEMonad Unit Fl4ArchInvocation) σ).1 →
      Fl4ArchInvOk aag σ inv := by
    intro m s' hm h
    obtain ⟨a, hb, h'⟩ := liftME_ok h
    rw [hb]; exact hm h'
  have der : ∀ {p R sz d md s'}, (cap = .frameCap p R sz d md ∨ cap = .ext (.stage2FrameCap p R sz d md)) →
      (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.deriveSubframe
        (decodeDeriveSubframe args cte (.frameCap p R sz d md) ex) : SEMonad Unit Fl4ArchInvocation) σ).1 →
      Fl4ArchInvOk aag σ inv := by
    intro p R sz d md s' hheld h
    obtain ⟨a, hb, h'⟩ := liftME_ok h
    rw [hb]; exact decodeDeriveSubframe_ok X.toJStage3A hp hheld hc hex h'
  have thr : ∀ {e : SyscallError} {s'},
      (Except.ok inv, s') ∈ ((NonDetE.throwError e : SEMonad Unit Fl4ArchInvocation) σ).1 → Fl4ArchInvOk aag σ inv :=
    fun h => (throwE_mem' h).elim
  have vsHeld : 0 < ex.length → HeldAt aag σ (the ex[0]?).2 (the ex[0]?).1 :=
    fun hl => hex _ (the_getElem0_mem hl)
  have flushE : ∀ {c : ArchCap} {s'}, (Except.ok inv, s') ∈ ((NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeExtPageFlush (specLabelWord l) args c) : SEMonad Unit Fl4ArchInvocation) σ).1 → Fl4ArchInvOk aag σ inv := by
    intro c s' h
    refine ext (fun h' => ?_) h
    obtain ⟨j, e⟩ := decodeExtPageFlush_shape h'
    rw [e]; trivial
  unfold fl4ArchDecodeInvocation at h
  try dsimp only at h
  cases cap with
  | ext e =>
    cases e with
    | stage2VSpaceCap a b =>
      try dsimp only at h
      refine ext (fun h' => ?_) h
      obtain ⟨j, e⟩ := decodeS2Flush_shape h'
      rw [e]; trivial
    | highVSpaceCap a b =>
      try dsimp only at h
      exact thr h
    | stage2FrameCap p R sz d md =>
      try dsimp only at h
      by_cases c1 : l = .ext .armPageDeriveSubframe
      · rw [if_pos c1] at h; exact der (Or.inr rfl) h
      rw [if_neg c1] at h
      by_cases c2 : l = .ext .armPageTestAndClearAccessed
      · rw [if_pos c2] at h; exact tc h
      rw [if_neg c2] at h
      by_cases c3 : isPageFlushLabel (invocationType (specLabelWord l))
      · rw [if_pos c3] at h; exact flushE h
      rw [if_neg c3] at h
      by_cases c4 : l = archL .armPageMap ∧ args.length > 2 ∧ ex.length > 0
      · rw [if_pos c4] at h
        have hv := vsHeld c4.2.2
        generalize (the ex[0]?).1 = vcap at h hv
        split at h
        · exact ext (fun h' => decodeS2PageMap_ok hp lvUniq hc hv h') h
        · exact thr h
      rw [if_neg c4] at h
      by_cases c5 : l = archL .armPageUnmap
      · rw [if_pos c5] at h
        rw [(returnOk_ok h).1]
        exact ⟨Or.inr ⟨_, _, _, _, _, rfl⟩, hc.own, hc.cap⟩
      rw [if_neg c5] at h
      exact spec h
  | frameCap p R sz d md =>
    try dsimp only at h
    by_cases c1 : l = .ext .armPageDeriveSubframe
    · rw [if_pos c1] at h; exact der (Or.inl rfl) h
    rw [if_neg c1] at h
    by_cases c2 : l = .ext .armPageTestAndClearAccessed
    · rw [if_pos c2] at h
      cases md with
      | none =>
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e : s1 = σ := (returnOk_ok hk).2
        subst e
        cases k <;> exact tc h2
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k <;> exact tc h2
    rw [if_neg c2] at h
    by_cases c3 : isPageFlushLabel (invocationType (specLabelWord l))
    · rw [if_pos c3] at h
      cases md with
      | none =>
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := (returnOk_ok hk).2; subst e
        cases k with
        | some _ => exact flushE h2
        | none => exact spec h2
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k with
        | some _ => exact flushE h2
        | none => exact spec h2
    rw [if_neg c3] at h
    by_cases c4 : l = archL .armPageMap ∧ args.length > 2 ∧ ex.length > 0
    · rw [if_pos c4] at h
      have hv := vsHeld c4.2.2
      generalize (the ex[0]?).1 = vcap at h hv
      split at h
      · exact ext (fun h' => decodeS2PageMap_ok hp lvUniq hc hv h') h
      · exact ext (fun h' => decodeHighPageMap_ok hp lvUniq hc hv h') h
      · exact spec h
    rw [if_neg c4] at h
    by_cases c5 : l = archL .armPageUnmap
    · rw [if_pos c5] at h
      cases md with
      | some av =>
        obtain ⟨asid, v⟩ := av
        obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
        have e := extKindOfAsid_state (liftE_ok hk); subst e
        cases k with
        | some _ =>
          rw [(returnOk_ok h2).1]
          exact ⟨Or.inl ⟨_, _, _, _, _, rfl⟩, hc.own, hc.cap⟩
        | none => exact spec h2
      | none => exact spec h
    rw [if_neg c5] at h
    exact spec h
  | pageTableCap p t md =>
    cases t with
    | vsRootPtT =>
      try dsimp only at h
      by_cases c1 : isVSpaceFlushLabel (invocationType (specLabelWord l))
      · rw [if_pos c1] at h; exact spec h
      rw [if_neg c1] at h; exact spec h
    | normalPtT =>
      try dsimp only at h
      by_cases c1 : l = archL .armPageTableMap ∧ args.length > 1 ∧ ex.length > 0
      · rw [if_pos c1] at h
        have hv := vsHeld c1.2.2
        generalize (the ex[0]?).1 = vcap at h hv
        split at h
        · obtain ⟨hm, h2⟩ := whenE_ok h
          have hm' : md = none := not_not.1 hm
          subst hm'
          split at h2
          · exact ext (fun h' => decodeS2PageTableMap_ok hp hunm hc hv h') h2
          · exact ext (fun h' => decodeHighPageTableMap_ok hp hunm hc hv h') h2
          · exact spec h2
        · exact spec h
      rw [if_neg c1] at h
      by_cases c2 : l = archL .armPageTableUnmap
      · rw [if_pos c2] at h
        cases md with
        | some av =>
          obtain ⟨asid, v⟩ := av
          obtain ⟨k, s1, hk, h2⟩ := bindE_ok h
          have hk' := liftE_ok hk
          have e := extKindOfAsid_state hk'; subst e
          cases k with
          | some k =>
            obtain ⟨f, s2, -, h3⟩ := bindE_ok h2
            obtain ⟨-, h4⟩ := unlessE_ok h3
            rw [(returnOk_ok h4).1]
            exact ⟨_, _, _, rfl, extKindOfAsid_ne hk', hc.own, hc.cap, ptCapAligned_of_entry X hc.holder hc.cap⟩
          | none => exact spec h2
        | none => exact spec h
      rw [if_neg c2] at h
      exact spec h
  | asidPoolCap p b =>
    try dsimp only at h
    split at h
    · by_cases c1 : l = archL .armASIDPoolAssign
      · rw [if_pos c1] at h
        exact ext (fun h' => decodeExtAsidPoolAssign_ok X hp hc hex h') h
      rw [if_neg c1] at h; exact spec h
    · exact spec h
  | vcpuCap v =>
    try dsimp only at h
    by_cases c1 : l = .ext .armVCPUReadState
    · rw [if_pos c1] at h; exact vc h
    rw [if_neg c1] at h
    by_cases c2 : l = .ext .armVCPUWriteState
    · rw [if_pos c2] at h; exact vc h
    rw [if_neg c2] at h
    by_cases c3 : l = .ext .armVCPURun
    · rw [if_pos c3] at h; exact vc h
    rw [if_neg c3] at h
    by_cases c4 : l = archL .armVCPUReadReg
    · rw [if_pos c4] at h; exact vc h
    rw [if_neg c4] at h
    by_cases c5 : l = archL .armVCPUWriteReg
    · rw [if_pos c5] at h; exact vc h
    rw [if_neg c5] at h
    by_cases c6 : l = archL .armVCPUInjectIRQ
    · rw [if_pos c6] at h; exact vc h
    rw [if_neg c6] at h
    by_cases c7 : l = archL .armVCPUAckVPPI
    · rw [if_pos c7] at h; exact vc h
    rw [if_neg c7] at h
    by_cases c8 : l = archL .armVCPUSetTCB
    · rw [if_pos c8] at h
      obtain ⟨j, s1, hj, h2⟩ := bindE_ok h
      split at h2
      · exact absurd (returnOk_ok h2).1 (hnv _)
      · exact absurd (returnOk_ok h2).1 (hns _)
    rw [if_neg c8] at h
    exact spec h
  | _ =>
    try dsimp only at h
    exact spec h

end

end

end Fl4ProofsA64.P4
