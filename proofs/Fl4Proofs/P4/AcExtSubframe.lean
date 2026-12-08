/-
P4 (DESIGN.md §9), S2f, x86 Batch 2: **`Page_DeriveSubframe`** (FL4 extension, l4h 0029): the 4 KiB frame caps of a held 2 MiB frame cap go into empty slots of a
held CNode (`performDeriveSubframe`: one `capInsert` per destination).

The policy edges of the new caps are the held large frame's (`CapPolicyOk.objs`: the subframe's range is inside the frame's, the rights are masked from the
frame's), which are in the fixed graph `aag.policy`: so the loop's invariant is `PasRefined` alone (`performDeriveSubframe_step`). The decode
(`decodeDeriveSubframe_facts`) gives that range and rights, the destination slots in the held CNode's object (owned), and read-only state.
**`hnw`** (the held large frame's range does not wrap the address space) is derived from `VsCapsA.pageLarge`, i.e. from P3's `PaM p (frameMaskOf .Large)`; no premise.
-/
import Fl4Proofs.P4.AcExtVs
import Fl4Proofs.P4.AcVsDecTab
import Fl4Proofs.P4.AcUtDecode
import Fl4Proofs.P4.AcDecodeRoS3b
import Fl4Proofs.P4.AcCsDecodeInv
import Fl4Proofs.P4.AcDecodeIrq

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-- **`performDeriveSubframe` keeps `Integrity` and `PasRefined`**: premises, the source and destination slots are the subject's and every subframe's
edges are in the policy (`hpol`). -/
theorem performDeriveSubframe_step {σ : State Unit} (hp : PasRefined aag σ) (iv : Fl4SubframeInvocation)
    (hs : aag.objAbs iv.src.1 = aag.subject) (hd : ∀ d ∈ iv.dests, aag.objAbs d.1 = aag.subject)
    (hpol : ∀ i, i < iv.dests.length → ∀ o ∈ ptrRange (iv.base + BitVec.ofNat 64 (i * 4096)) 12,
      ∀ a ∈ vspaceCapRightsToAuth iv.rights, (aag.subject, a, aag.objAbs o) ∈ aag.policy)
    {x : Unit × State Unit} (h : x ∈ ((performDeriveSubframe iv : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performDeriveSubframe at h
  refine mapMx_rel (P := fun d : Nat × CslotPtr => d.2 ∈ iv.dests ∧ d.1 < iv.dests.length)
    (R := fun s s' => PasRefined aag s → Integrity aag s s' ∧ PasRefined aag s') (fun s hp => ⟨Integrity.refl _ _, hp⟩)
    (fun a b c h1 h2 hp => ⟨Integrity.trans (h1 hp).1 (h2 (h1 hp).2).1, (h2 (h1 hp).2).2⟩) ?_ _ ?_ σ x h hp
  · rintro ⟨i, dest⟩ ⟨hdm, hi⟩ s y hy hps
    refine capInsert_step_gen hps hs (hd _ hdm) (fun srcCap s5 hc hrk => ?_) hy
    exact
      { objs := fun a o ho ha => by
          have ho' : o ∈ ptrRange (iv.base + BitVec.ofNat 64 (i * 4096)) 12 := by
            simpa [objRefsAc, archObjRefsAc, pageBitsForSize, pageBits] using ho
          have ha' : a ∈ vspaceCapRightsToAuth iv.rights := by
            simpa [capAuthConferred, archCapAuthConferred] using ha
          rw [hd _ hdm]
          exact hpol i hi o ho' a ha'
        untyped := fun o ho => by simp [untypedRange] at ho
        reply := fun r r' rep t a hc => by cases hc
        replyLbl := fun r r' hc => by cases hc
        replyGrantOk := fun r r' hc => by cases hc
        asid := fun a asid hc ha => by
          cases hc
          simp [acapAsid] at ha
        irq := fun i hi => by simp [capIrqsControlled] at hi
        io := fun f l o q hc => (by cases hc), ioCtl := fun hc => by cases hc }
  · intro d hd'
    obtain ⟨h1, h2⟩ := List.of_mem_zip hd'
    exact ⟨h2, by simpa using h1⟩

/-- The tail of `decodeDeriveSubframe`, once the CNode cap `nc` is known: the destination slots are in its object. -/
theorem subframeTail {σ s' : State Unit} {nc : Cap}
    (hown : ∀ ptr bits g, nc = .cnodeCap ptr bits g → aag.objAbs ptr = aag.subject)
    {cte : CslotPtr} {p : ObjRef} {r : CapRights} {nOff count off depth rm : Data} {iv : Fl4SubframeInvocation}
    (h : (Except.ok iv, s') ∈ ((match nc with
      | .cnodeCap ptr bits _ => (do
          let size := 2 ^ bits
          NonDetE.whenE (size - 1 < unat nOff) <| NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (size - 1)))
          NonDetE.whenE (size - unat nOff < unat count) <| NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 (size - unat nOff)))
          let dests := (List.range' (unat nOff) (unat count)).map fun i => (ptr, natToCref bits i)
          NonDetE.mapMEx ensureEmpty dests
          NonDetE.returnOk ⟨cte, p + off, maskVmRights r (dataToRights rm), dests⟩ : SEMonad Unit Fl4SubframeInvocation)
      | _ => NonDetE.throwError (.failedLookup false (.missingCapability (unat depth)))) σ).1) :
    ∃ ptr bits, aag.objAbs ptr = aag.subject ∧
      iv = ⟨cte, p + off, maskVmRights r (dataToRights rm), (List.range' (unat nOff) (unat count)).map fun i => (ptr, natToCref bits i)⟩ := by
  cases nc with
  | cnodeCap ptr bits g =>
    simp only at h
    dW h
    dW h
    have h' := bindE_mapMEx_ensureEmpty h
    obtain ⟨ei, -⟩ := returnOkE_ok h'
    exact ⟨ptr, bits, hown ptr bits g rfl, ei⟩
  | _ => thr h

/-- **The subframe range**: with the held large frame not wrapping, the `i`-th 4 KiB page `p + off + 4096 i` of a checked `(off, count)` lies in
the frame. -/
theorem subframe_in_range {p off : ObjRef} {count i : Nat} (hnw : p.toNat + 2 ^ 21 ≤ 2 ^ 64) (hoff : off.toNat < 2 ^ 21)
    (hcnt : count ≤ (2 ^ 21 - off.toNat) / 4096) (hi : i < count) {o : ObjRef}
    (ho : o ∈ ptrRange (p + off + BitVec.ofNat 64 (i * 4096)) 12) : o ∈ ptrRange p 21 := by
  have h1 : i * 4096 < 2 ^ 21 := by
    have : (i + 1) * 4096 ≤ count * 4096 := Nat.mul_le_mul_right _ hi
    have h2 : count * 4096 ≤ 2 ^ 21 - off.toNat := by
      have := Nat.div_mul_le_self (2 ^ 21 - off.toNat) 4096
      exact le_trans (Nat.mul_le_mul_right _ hcnt) this
    omega
  have hb : (p + off).toNat = p.toNat + off.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hn2 : (BitVec.ofNat 64 (i * 4096)).toNat = i * 4096 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : (p + off + BitVec.ofNat 64 (i * 4096)).toNat = p.toNat + off.toNat + i * 4096 := by
    rw [BitVec.toNat_add, hb, hn2]
    exact Nat.mod_eq_of_lt (by
      have : (i + 1) * 4096 ≤ count * 4096 := Nat.mul_le_mul_right _ hi
      have h2 : count * 4096 ≤ 2 ^ 21 - off.toNat := le_trans (Nat.mul_le_mul_right _ hcnt) (Nat.div_mul_le_self _ _)
      omega)
  obtain ⟨ho1, ho2⟩ := ho
  rw [e] at ho1 ho2
  refine ⟨by omega, ?_⟩
  have : (i + 1) * 4096 ≤ count * 4096 := Nat.mul_le_mul_right _ hi
  have h2 : count * 4096 ≤ 2 ^ 21 - off.toNat := le_trans (Nat.mul_le_mul_right _ hcnt) (Nat.div_mul_le_self _ _)
  omega

theorem decodeDeriveSubframe_facts {σ s' : State Unit} (hp : PasRefined aag σ) {args : List Data} {cte : CslotPtr} {dev : Bool} {p : ObjRef}
    {r : CapRights} {mt : VMMapType} {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {excaps : List (Cap × CslotPtr)}
    {iv : Fl4SubframeInvocation} (hx : ∀ c ∈ excaps, HeldOwned aag σ c.1)
    (h : (Except.ok iv, s') ∈ ((decodeDeriveSubframe args cte (.pageCap dev p r mt sz md) excaps : SEMonad Unit Fl4SubframeInvocation) σ).1) :
    s' = σ ∧ dev = false ∧ sz = .x64LargePage ∧ ∃ (off count nOff rm : Data) (ptr : ObjRef) (bits : Nat), unat off < 2 ^ 21 ∧ unat off % 4096 = 0 ∧ 1 ≤ unat count ∧
      unat count ≤ (2 ^ 21 - unat off) / 4096 ∧ aag.objAbs ptr = aag.subject ∧
      iv = ⟨cte, p + off, maskVmRights r (dataToRights rm), (List.range' (unat nOff) (unat count)).map fun i => (ptr, natToCref bits i)⟩ := by
  have hs' : s' = σ := (roe_decodeDeriveSubframe args cte (.pageCap dev p r mt sz md) excaps).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  unfold decodeDeriveSubframe at h
  by_cases hg : excaps.length = 0 ∨ args.length < 6
  · rw [if_pos hg] at h; thr h
  rw [if_neg hg] at h
  cases dev
  swap
  · dsimp only at h; thr h
  cases sz with
  | x64SmallPage => dsimp only at h; thr h
  | x64HugePage => dsimp only at h; thr h
  | x64LargePage =>
    refine ⟨rfl, rfl, ?_⟩
    dsimp only at h
    obtain ⟨hn1, h⟩ := bindE_when h
    obtain ⟨hn2, h⟩ := bindE_when h
    obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, excaps = c0 :: rest := by
      rcases excaps with _ | ⟨c0, rest⟩
      · exact absurd (Or.inl rfl) hg
      · exact ⟨c0, rest, rfl⟩
    subst hex
    simp only [List.getElem?_cons_zero] at h
    have hc0 : HeldOwned aag σ c0.1 := hx c0 List.mem_cons_self
    push_neg at hn1 hn2
    unfold subframeNode at h
    by_cases hd0 : (the args[1]?) = 0
    · rw [if_pos hd0] at h
      dR h
      obtain ⟨ptr, bits, hown, ei⟩ := subframeTail (nc := c0.1) (fun ptr bits g hnc => by
        rw [hnc] at hc0; exact hc0.cnodeCap hp) h
      exact ⟨_, _, _, _, ptr, bits, hn1.1, hn1.2, hn2.1, hn2.2, hown, ei⟩
    · rw [if_neg hd0] at h
      unfold lookupTargetSlot at h
      obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
      obtain ⟨slot, hso, h1'⟩ := bindE_lookup hp (croot := c0.1) (fun o r g e => by rw [e] at hc0; exact hc0.cnodeCap hp) h1
      obtain ⟨a', s1', hm, e⟩ := liftE_mem h1'
      obtain ⟨hcn, es⟩ := getCap_memC hm
      have e' : (Except.ok a, s1) = (Except.ok a', s1') := e
      obtain ⟨ea, es1⟩ := Prod.mk.inj e'
      have ea' : a = a' := Except.ok.inj ea
      have es2 : s1 = σ := es1.trans es
      subst ea'
      rw [es2] at h2
      have hnc : HeldOwned aag σ a := ⟨slot, hso, hcn⟩
      obtain ⟨ptr, bits, hown, ei⟩ := subframeTail (nc := a) (fun ptr bits g hnc' => by
        rw [hnc'] at hnc; exact hnc.cnodeCap hp) h2
      exact ⟨_, _, _, _, ptr, bits, hn1.1, hn1.2, hn2.1, hn2.2, hown, ei⟩

/-- **The `DeriveSubframe` arm**: decode in σ, perform in σp. The no-wrap fact `hnw` is `hv.pageLarge`. -/
theorem deriveSubframe_decode_perform {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    (hp : PasRefined aag σ) {args : List Data} {cte : CslotPtr} {dev : Bool} {p : ObjRef} {r : CapRights} {mt : VMMapType}
    {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {excaps : List (Cap × CslotPtr)} {iv : Fl4SubframeInvocation}
    {y : Unit × State Unit} (hcte : HeldAt aag σ cte (.archObjectCap (.pageCap dev p r mt sz md)))
    (hx : ∀ c ∈ excaps, HeldAt aag σ c.2 c.1) (hv : VsCapsA σ)
    (hdec : (Except.ok iv, s') ∈ ((decodeDeriveSubframe args cte (.pageCap dev p r mt sz md) excaps : SEMonad Unit Fl4SubframeInvocation) σ).1)
    (hperf : y ∈ ((performDeriveSubframe iv : SMonad Unit Unit) σp).1) : Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, hdev, hsz, off, count, nOff, rm, ptr, bits, h1, h2, h3, h4, hown, hiv⟩ :=
    decodeDeriveSubframe_facts hp (fun c hc => (hx c hc).toOwned) hdec
  subst hdev
  subst hsz
  subst hiv
  have hnw := hv.pageLarge cte _ _ _ _ _ hcte.holder hcte.cap
  refine performDeriveSubframe_step hpp _ hcte.own (fun d hd => ?_) (fun i hi o ho a ha => ?_) hperf
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact hown
  · have hlen : i < unat count := by simpa using hi
    have ho' : o ∈ ptrRange p 21 := subframe_in_range hnw h1 h4 hlen ho
    have hs : ∀ x ∈ maskVmRights r (dataToRights rm), x ∈ r := fun x hx => (validateVmRights_sub _ x hx).1
    have ha' : a ∈ capAuthConferred (.archObjectCap (.pageCap false p r mt .x64LargePage md)) := by
      show a ∈ vspaceCapRightsToAuth r
      rcases ha with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · exact Or.inl ⟨rfl, hs _ hr⟩
      · exact Or.inr ⟨rfl, hs _ hr⟩
    have := hp.objs _ _ _ (.caps cte _ o a hcte.cap (by simpa [objRefsAc, archObjRefsAc, pageBitsForSize, pageBits, ptTranslationBits] using ho') ha')
    rwa [hcte.own] at this

end

end Fl4Proofs.P4
