/-
P4 (DESIGN.md §9), S3b L2, AArch64: **the decode facts of `ARMPageDeriveSubframe` and of the Ext `ARMASIDPoolAssign`**, and the
flush decoders' shapes.

* `decodeDeriveSubframe_ok`: the source slot is the invoked frame cap's (plain or Stage-2), the destinations are in a held
  CNode, and every derived 4 KiB cap (index below the count) is `AuthDerived` from it.
* `unmExtRoot_empty_of_entry`: an unassigned Stage-2 root / high window cap's object has no valid entry (J9, `unmPt.s2` / `.hv`).
* `decodeExtAsidPoolAssign_ok`: `ExtInvOk` of the Ext assign (`PoolPreE`).
No premises. New module.
-/
import Fl4ProofsA64.P4.AcArchInvS3b
import Fl4ProofsA64.P4.AcInvFrA
import Fl4ProofsA64.P4.AcUtDecode
import Fl4ProofsA64.P4.AcDecodeRoS3b

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-! ## The flush decoders return `.flush` -/

theorem decodeS2Flush_shape {label : Data} {args : List Data} {cap : Cap} {σ s' : State Unit} {i : ExtVSpaceInvocation}
    (h : (Except.ok i, s') ∈ ((decodeS2Flush label args cap : SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ∃ j, i = .flush j := by
  unfold decodeS2Flush at h
  repeat' (first
    | exact ⟨_, (returnOk_ok h).1⟩
    | exact (throwE_mem' h).elim
    | obtain ⟨_, _, -, h⟩ := bindE_ok h
    | split at h
    | dsimp only at h)

theorem decodeExtPageFlush_shape {label : Data} {args : List Data} {cap : ArchCap} {σ s' : State Unit}
    {i : ExtVSpaceInvocation}
    (h : (Except.ok i, s') ∈ ((decodeExtPageFlush label args cap : SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ∃ j, i = .flush j := by
  have at' : ∀ {k p sz dev md}, (Except.ok i, s') ∈ ((decodeExtPageFlushAt k label args p sz dev md :
      SEMonad Unit ExtVSpaceInvocation) σ).1 → ∃ j, i = .flush j := by
    intro k p sz dev md h
    unfold decodeExtPageFlushAt at h
    repeat' (first
      | exact ⟨_, (returnOk_ok h).1⟩
      | exact (throwE_mem' h).elim
      | obtain ⟨_, _, -, h⟩ := bindE_ok h
      | split at h
      | dsimp only at h)
  have no : (Except.ok i, s') ∈ ((NonDetE.liftE NonDet.fail : SEMonad Unit ExtVSpaceInvocation) σ).1 → False :=
    fun h => fail_no (liftE_ok h)
  unfold decodeExtPageFlush at h
  split at h
  · exact at' h
  · exact at' h
  · exact (no h).elim

/-! ## `ARMPageDeriveSubframe` -/

theorem vspaceAuth_mask (r R : CapRights) : ∀ a ∈ vspaceCapRightsToAuth (maskVmRights r R), a ∈ vspaceCapRightsToAuth r := by
  intro a ha
  have key : ∀ x, x ∈ maskVmRights r R → x ∈ r := by
    intro x hx
    unfold maskVmRights validateVmRights at hx
    split_ifs at hx with h1 h2
    · rcases (show x = .allowRead ∨ x = .allowWrite by simpa [vmReadWrite] using hx) with rfl | rfl
      · exact h1.1
      · exact h2.1
    · have e : x = .allowRead := by simpa [vmReadOnly] using hx
      subst e; exact h1.1
    · simp [vmKernelOnly] at hx
  rcases ha with ⟨e, h⟩ | ⟨e, h⟩
  · exact Or.inl ⟨e, key _ h⟩
  · exact Or.inr ⟨e, key _ h⟩

/-- The `i`-th 4 KiB cap of a large frame is `AuthDerived` from the large frame cap (plain or Stage-2). -/
theorem derived_subframe {p off : ObjRef} {r R : CapRights} {src : ArchCap} {n : Nat}
    (hsrc : (∃ d md, src = .frameCap p r .armLargePage d md) ∨ ∃ d md, src = .ext (.stage2FrameCap p r .armLargePage d md))
    (hw : p.toNat + 2 ^ pageBitsForSize .armLargePage ≤ 2 ^ 64) (hn : off.toNat + n * 4096 + 4096 ≤ 2 ^ 21) :
    AuthDerived (.archObjectCap (.frameCap (p + off + BitVec.ofNat 64 (n * 4096)) (maskVmRights r R) .armSmallPage false none))
      (.archObjectCap src) := by
  have h21 : pageBitsForSize .armLargePage = 21 := rfl
  have h12 : pageBitsForSize .armSmallPage = 12 := rfl
  rw [h21] at hw
  have hq : (p + off + BitVec.ofNat 64 (n * 4096)).toNat = p.toNat + off.toNat + n * 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := p.isLt
    omega
  have refs : ∀ o, o ∈ ptrRange (p + off + BitVec.ofNat 64 (n * 4096)) (pageBitsForSize .armSmallPage) →
      o ∈ ptrRange p (pageBitsForSize .armLargePage) := by
    intro o ho
    obtain ⟨h1, h2⟩ := ho
    rw [hq] at h1 h2
    rw [h12] at h2
    rw [h21]
    exact ⟨by omega, by omega⟩
  rcases hsrc with ⟨d, md, rfl⟩ | ⟨d, md, rfl⟩ <;>
    exact AuthDerived.of_parts refs (fun a h => vspaceAuth_mask r R a h) (fun _ h => h) (fun _ _ h => by cases h)
      (fun a asid h ha => by
        cases h
        obtain ⟨v, hv⟩ := ha
        cases hv)
      (fun _ h => h)

theorem subframeNode_owned {σ s' : State Unit} (hp : PasRefined aag σ) {nodeCap nc : Cap} {index depth : Data}
    (hh : HeldOwned aag σ nodeCap)
    (h : (Except.ok nc, s') ∈ ((subframeNode nodeCap index depth : SEMonad Unit Cap) σ).1) :
    ∀ o b g, nc = .cnodeCap o b g → aag.objAbs o = aag.subject := by
  intro o b g e
  unfold subframeNode at h
  split at h
  · rw [(returnOk_ok h).1] at e
    rw [e] at hh
    exact hh.cnodeCap hp
  · unfold lookupTargetSlot at h
    obtain ⟨slot, hso, h⟩ := bindE_lookup hp (fun o' r' g' e' => by rw [e'] at hh; exact hh.cnodeCap hp) h
    have h3 := liftE_ok h
    obtain ⟨hc, -⟩ := getCap_memC h3
    have hc' : capsOfState σ slot = some nc := hc
    rw [e] at hc'
    exact hp.cnodeCap_owned hso hc'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- No Stage-2 frame cap in a spec slot wraps (`frameNoWrap_of_entry`'s Stage-2 twin). -/
theorem s2FrameNoWrap_of_entry
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {p : ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool} {md : Option (Asid × VSpaceRef)}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.archObjectCap (.ext (.stage2FrameCap p R sz dev md)))) :
    p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := by
  obtain ⟨b, -, hw, he⟩ := slotCapRel X hh hc
  have key : ∀ c : capability.Cap, CapWfA c →
      (Cap.archObjectCap (.ext (.stage2FrameCap p R sz dev md)) = absCapA c) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := by
    intro c hwc h
    cases c <;> simp [absCapA] at h
    rename_i p' sz' r' dev' m' ept asid va
    cases ept <;> simp [absFrameE] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    have hno := hwc.2.2.2
    exact noWrap_toNat _ (by cases sz' <;> decide) hno
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · exact key _ hw h
  · cases h

theorem decodeDeriveSubframe_ok
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hp : PasRefined aag σ) {args : List Data} {cte : CslotPtr} {held : ArchCap} {p : ObjRef} {R : CapRights}
    {sz : VMPageSize} {dev : Bool} {md : Option (Asid × VSpaceRef)}
    (hheld : held = .frameCap p R sz dev md ∨ held = .ext (.stage2FrameCap p R sz dev md))
    {ex : List (Cap × CslotPtr)} {iv : Fl4SubframeInvocation} {s' : State Unit}
    (hc : HeldAt aag σ cte (.archObjectCap held)) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok iv, s') ∈ ((decodeDeriveSubframe args cte (.frameCap p R sz dev md) ex :
      SEMonad Unit Fl4SubframeInvocation) σ).1) :
    Fl4ArchInvOk aag σ (.deriveSubframe iv) := by
  unfold decodeDeriveSubframe at h
  by_cases hlen : ex.length = 0 ∨ args.length < 6
  · rw [if_pos hlen] at h; exact (throwE_mem' h).elim
  rw [if_neg hlen] at h
  cases sz with
  | armSmallPage => exact (throwE_mem' h).elim
  | armHugePage => exact (throwE_mem' h).elim
  | armLargePage =>
    cases dev with
    | true => exact (throwE_mem' h).elim
    | false =>
      dsimp only at h
      obtain ⟨c1, h⟩ := whenE_ok h
      obtain ⟨c2, h⟩ := whenE_ok h
      obtain ⟨nc, s1, hn, h⟩ := bindE_ok h
      have hs1 : s1 = σ := IsROE.ro (m := (subframeNode _ _ _ : SEMonad Unit Cap)) σ _ hn
      rw [hs1] at h
      have hnode : HeldOwned aag σ (the ex[0]?).1 := by
        have hm : the ex[0]? ∈ ex := the_getElem0_mem (by omega)
        exact ⟨_, (hx _ hm).own, (hx _ hm).cap⟩
      have hown := subframeNode_owned hp hnode hn
      cases nc with
      | cnodeCap ptr bits g =>
        dsimp only at h
        obtain ⟨-, h⟩ := whenE_ok h
        obtain ⟨-, h⟩ := whenE_ok h
        have h := bindE_mapMEx_ensureEmpty h
        have hiv := (returnOk_ok h).1
        subst hiv
        have hw : p.toNat + 2 ^ pageBitsForSize .armLargePage ≤ 2 ^ 64 := by
          rcases hheld with rfl | rfl
          · exact frameNoWrap_of_entry X _ _ _ _ _ _ hc.holder hc.cap
          · exact s2FrameNoWrap_of_entry X hc.holder hc.cap
        refine ⟨_, hc.own, hc.cap, fun k hk => ?_, fun d hd => ?_⟩
        · simp only [List.length_map, List.length_range'] at hk
          refine derived_subframe ?_ hw ?_
          · rcases hheld with rfl | rfl
            · exact Or.inl ⟨_, _, rfl⟩
            · exact Or.inr ⟨_, _, rfl⟩
          · simp only [unat] at c1 c2 hk
            omega
        · simp only [List.mem_map] at hd
          obtain ⟨j, -, rfl⟩ := hd
          exact hown _ _ _ rfl
      | _ => exact (throwE_mem' h).elim

end

/-! ## `ARMASIDPoolAssign` of an FL4 root -/

theorem decodeExtAsidPoolAssign_facts {σ : State Unit} {pool : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : ExtVSpaceInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeExtAsidPoolAssign pool ex : SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ∃ c vslot rest, ∃ offset : AsidLowIndex,
      ex = (.archObjectCap (.ext c), vslot) :: rest ∧ c.isRoot = true ∧ c.mapData = none ∧
      asidTable σ (asidHighBitsOf pool.acapAsidBase) = some pool.acapObj ∧
      (ucast asidRepLen offset : Asid) + pool.acapAsidBase ≠ 0 ∧
      inv = .assign ((ucast asidRepLen offset : Asid) + pool.acapAsidBase) pool.acapObj vslot := by
  unfold decodeExtAsidPoolAssign at h
  rcases ex with _ | ⟨⟨vcap, vslot⟩, rest⟩
  · exact (throwE_mem' h).elim
  dsimp only at h
  split at h
  case h_2 => exact (throwE_mem' h).elim
  rename_i c
  by_cases hr : c.isRoot = true ∧ c.mapData = none
  swap
  · rw [if_neg hr] at h; exact (throwE_mem' h).elim
  rw [if_pos hr] at h
  obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
  have e1 : (a1, s1) = (asidTable σ, σ) := liftE_ok h1
  obtain ⟨ha1, hs1⟩ := Prod.mk.inj e1
  rw [hs1] at h2
  subst ha1
  obtain ⟨hne1, h4⟩ := whenE_ok h2
  obtain ⟨hne2, h5⟩ := whenE_ok h4
  obtain ⟨a6, s6, h6, h7⟩ := bindE_ok h5
  have hs6 : s6 = σ := (getAsidPool_mem (liftE_ok h6)).2
  rw [hs6] at h7
  obtain ⟨hne3, h9⟩ := whenE_ok h7
  obtain ⟨a10, s10, h10, h11⟩ := bindE_ok h9
  have e10 := selectExt_inv (liftE_ok h10)
  have hs10 : s10 = σ := e10.2
  rw [hs10] at h11
  obtain ⟨ei, -⟩ := returnOk_ok h11
  refine ⟨c, vslot, rest, a10, rfl, hr.1, hr.2, ?_, e10.1.2, by rw [ei]⟩
  cases hq : asidTable σ (asidHighBitsOf pool.acapAsidBase) with
  | none => exact absurd hq hne1
  | some q =>
    rw [hq] at hne2
    have e := not_not.1 hne2
    simp only [the] at e
    rw [e]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- An unassigned FL4 root cap's object has no valid entry. -/
theorem unmExtRoot_empty_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {c : ExtArchCap} (hr : c.isRoot = true) (hm : c.mapData = none) (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.archObjectCap (.ext c))) :
    ∃ o0, σ.kheap c.objRef = some (.archObj (.ext o0)) ∧ ∀ e, PteIn (.archObj (.ext o0)) e → e = .invalidPTE := by
  obtain ⟨b, hb, hw, he⟩ := slotCapRel X.toJStage3A hh hc
  have hOS : b ∈ OS := X.toJStage3A.j5.2.1 b hb
  generalize hcA : capAtA (L.mem s) b = c0 at hw he
  have he' : absCapA c0 = .archObjectCap (.ext c) := by
    rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
    · exact h.symm
    · cases h
  cases c0 with
  | Ept p0 lvl m0 asid0 va0 =>
    have e : c = .stage2VSpaceCap (specPtr p0) (asidDataA m0 asid0) := by
      simp [absCapA] at he'; exact he'.symm
    subst e
    cases m0 with
    | true => simp [ExtArchCap.mapData, asidDataA] at hm
    | false =>
      have hl : lvl = 0#u64 := by
        have := hw.1
        scalar_tac
      have hcap : capA st s b = .Ept p0 0#u64 false asid0 va0 := by rw [← hl]; exact hcA
      obtain ⟨es, hk, hall⟩ := (X.unmPt.s2 b hOS p0 asid0 va0 hcap).spec
      refine ⟨.stage2Root es, hk, fun x hx => ?_⟩
      obtain ⟨i, rfl⟩ := hx
      exact hall i
  | HighVSpace p0 m0 asid0 =>
    have e : c = .highVSpaceCap (specPtr p0) (asidDataA m0 asid0) := by
      simp [absCapA] at he'; exact he'.symm
    subst e
    cases m0 with
    | true => simp [ExtArchCap.mapData, asidDataA] at hm
    | false =>
      have hcap : capA st s b = .HighVSpace p0 false asid0 := hcA
      obtain ⟨l1, hk, hall⟩ := (X.unmPt.hv b hOS p0 asid0 hcap).spec
      refine ⟨.highVSpace l1, hk, fun x hx => ?_⟩
      obtain ⟨i, rfl⟩ := hx
      exact hall i
  | Frame p0 sz r dev m0 ept asid0 va0 =>
    cases ept <;> simp [absCapA, absFrameE] at he'
    subst he'
    cases hr
  | _ => simp [absCapA] at he'

theorem decodeExtAsidPoolAssign_ok
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hp : PasRefined aag σ) {cte : CslotPtr} {pl : ObjRef} {base : Asid}
    {ex : List (Cap × CslotPtr)} {inv : ExtVSpaceInvocation} {s' : State Unit}
    (hc : HeldAt aag σ cte (.archObjectCap (.asidPoolCap pl base))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((decodeExtAsidPoolAssign (.asidPoolCap pl base) ex :
      SEMonad Unit ExtVSpaceInvocation) σ).1) :
    ExtInvOk aag σ inv := by
  obtain ⟨c, vslot, rest, off, hex, hroot, hmd, htab0, hne0, hinv⟩ := decodeExtAsidPoolAssign_facts h
  have htab : σ.archState.armAsidTable (asidHighBitsOf base) = some pl := htab0
  have hne : (ucast asidRepLen off : Asid) + base ≠ 0 := hne0
  have hv : HeldAt aag σ vslot (.archObjectCap (.ext c)) := hx _ (by rw [hex]; exact List.mem_cons_self)
  obtain ⟨hh, hlow⟩ := asid_off_base (poolBase_of_entry X.toJStage3A hc.holder hc.cap) off
  have hpc := CapPolicyOk.of_slot hp hc.cap
  have hvc := CapPolicyOk.of_slot hp hv.cap
  have hpl : aag.objAbs pl = aag.subject := by
    have := hpc.objs .control pl (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
      (by simp [capAuthConferred, archCapAuthConferred])
    rw [hc.own] at this
    exact (hp.wf.1 _ this).symm
  have hasid : aag.asidAbs ((ucast asidRepLen off : Asid) + base) = aag.subject := by
    have := hpc.asid _ ((ucast asidRepLen off : Asid) + base) rfl ⟨hh, hne⟩
    rw [hc.own] at this
    exact (hp.wf.1 _ this).symm
  have hedge : (aag.subject, Auth.control, aag.objAbs c.objRef) ∈ aag.policy := by
    have := hvc.objs .control c.objRef
      (by cases c <;> first | (simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj, ExtArchCap.objRef]; done) | (simp [ExtArchCap.isRoot] at hroot; done))
      (by cases c <;> first | (simp [capAuthConferred, archCapAuthConferred]; done) | (simp [ExtArchCap.isRoot] at hroot; done))
    rw [hv.own] at this
    exact this
  have hpol : CapPolicyOk aag σ vslot.1
      (.archObjectCap (.ext (c.withMapData (some ((ucast asidRepLen off : Asid) + base))))) := by
    exact
    { objs := fun a' o ho ha => by
        have e : o = c.objRef := by
          cases c <;> first
            | (simpa [ExtArchCap.withMapData, objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj, ExtArchCap.objRef] using ho)
            | (simp [ExtArchCap.isRoot] at hroot; done)
        have e2 : a' = .control := by
          cases c <;> first
            | (simpa [ExtArchCap.withMapData, capAuthConferred, archCapAuthConferred] using ha)
            | (simp [ExtArchCap.isRoot] at hroot; done)
        subst e; subst e2
        rw [hv.own]
        exact hedge
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a' hc' => by cases hc'
      replyLbl := fun r r' hc' => by cases hc'
      replyGrantOk := fun r r' hc' => by cases hc'
      asid := fun a' asid hc' hm => by
        cases hc'
        have e : asid = (ucast asidRepLen off : Asid) + base := by
          cases c <;> first
            | (simp [ExtArchCap.withMapData, acapAsid] at hm; first | exact hm | exact hm.symm)
            | (simp [ExtArchCap.isRoot] at hroot; done)
        rw [hv.own, e, hasid]
        exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi }
  rw [hinv]
  show ExtInvOk aag σ (.assign ((ucast asidRepLen off : Asid) + base) pl vslot)
  refine ⟨c, hv.own, hv.cap, hpol, ?_⟩
  exact { own := hpl
          edge := by show (aag.objAbs pl, Auth.control, aag.objAbs c.objRef) ∈ aag.policy; rw [hpl]; exact hedge
          lookup := fun a' hl1 ht1 => by
            have hi : asidHighBitsOf a' = asidHighBitsOf base := X.tabInj _ _ _ ht1 htab
            have e : a' = (ucast asidRepLen off : Asid) + base := asid_ext (by rw [hi, hh]) (by simpa [ArchCap.acapAsidBase] using hl1)
            rw [e, hasid]
            exact hedge
          root := unmExtRoot_empty_of_entry X hroot hmd hv.holder hv.cap }

end

end

end Fl4ProofsA64.P4
