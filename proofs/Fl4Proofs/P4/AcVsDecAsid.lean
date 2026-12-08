/-
P4 (DESIGN.md §9), S2f, x86 map line (item 3): **the ASID-control decode and perform together** (`archDecodeInvocation` on `asidControlCap`
followed by `performAsidControlInvocation` keeps `Integrity` and `PasRefined`; l4v `decode_asid_control_invocation_authorised` +
`perform_asid_control_invocation_pas_refined`).

The decode is read-only (`roe_archDecodeInvocation`). An ok outcome has the free untyped page cap and a root CNode cap as its extra caps, a destination
slot in the subject's objects (`irqIssue_tail`) and the invocation `makePool p dest parent base`. The premises of `makePool_step` follow from the held caps: the
region (`untypedRegion_owned`), the pool cap's policy and the owned ASID range (the held ASID-control cap's `acapAsid = univ`), so `hrange` is not a premise.
Premises (entry layer): the held caps' slots are the subject's (`HeldAt`), the held untyped cap is `UtValid` (`utValid_of_entry`), `pas_cur_domain`.
-/
import Fl4Proofs.P4.AcVsMake
import Fl4Proofs.P4.AcDecodeIrq
import Fl4Proofs.P4.AcDecodeRoS3b
import Fl4Proofs.P4.AcUtInvoke
import Fl4Proofs.P4.AcUtArith
import Fl4Proofs.P4.AcPerformS3b

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-- A held cap's object is the subject's when the cap confers `control` over it (`wf.1`: a `control` edge joins equal labels). -/
theorem HeldAt.control_owned {σ : State Unit} (hp : PasRefined aag σ) {sl : CslotPtr} {c : Cap} {o : ObjRef} (h : HeldAt aag σ sl c)
    (ho : o ∈ objRefsAc c) (hc : Auth.control ∈ capAuthConferred c) : aag.objAbs o = aag.subject := by
  have := hp.objs _ _ _ (.caps sl c o .control h.cap ho hc)
  rw [h.own] at this
  exact (hp.wf.1 _ this).symm

theorem HeldAt.asid_owned {σ : State Unit} (hp : PasRefined aag σ) {sl : CslotPtr} {c : Cap} {ac : ArchCap} {a : Asid} (h : HeldAt aag σ sl c)
    (hc : c = .archObjectCap ac) (ha : a ∈ acapAsid ac) : aag.asidAbs a = aag.subject := by
  have := (CapPolicyOk.of_slot hp h.cap).asid ac a hc ha
  rw [h.own] at this
  exact (hp.wf.1 _ this).symm

theorem HeldAt.toOwned {σ : State Unit} {sl : CslotPtr} {c : Cap} (h : HeldAt aag σ sl c) : HeldOwned aag σ c := ⟨sl, h.own, h.cap⟩

theorem decodeAsidControl_facts {σ s' : State Unit} (hp : PasRefined aag σ) {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte .asidControlCap ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ p fi parent rc rs rest dest base, ex = (.untypedCap false p pageBits fi, parent) :: (rc, rs) :: rest ∧
      aag.objAbs dest.1 = aag.subject ∧ inv = .invokeASIDControl (.makePool p dest parent base) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte .asidControlCap ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation] at h
  by_cases hl : invocationType label = .archInvocationLabel .x64ASIDControlMakePool
  swap
  · rw [if_neg hl] at h; thr h
  rw [if_pos hl] at h
  by_cases hlen : args.length > 1 ∧ ex.length > 1
  swap
  · rw [if_neg hlen] at h; thr h
  rw [if_pos hlen] at h
  obtain ⟨c0, c1, rest, hex⟩ : ∃ c0 c1 rest, ex = c0 :: c1 :: rest := by
    rcases ex with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨c0, c1, rest, rfl⟩
  subst hex
  obtain ⟨u, ps⟩ := c0
  obtain ⟨rc, rs⟩ := c1
  have hroot : HeldOwned aag σ rc := hx (rc, rs) (by simp)
  simp only [the, List.getElem?_cons_zero, List.getElem?_cons_succ] at h
  dL h
  dR h
  dW h
  dL h
  dR h
  cases u with
  | untypedCap dev p n fi =>
    cases dev with
    | true => thr h
    | false =>
      dR h
      by_cases hn : n = pageBits
      · rw [if_pos hn] at h
        obtain ⟨a4, s4, h10, h11⟩ := bindE_ok h
        obtain ⟨u5, s5, h12, h13⟩ := bindE_ok h10
        have hs5 : s5 = σ := (roe_ensureNoChildren ps).ro σ _ h12
        rw [hs5] at h13
        obtain ⟨ha4, hs4⟩ := returnOkE_ok h13
        rw [hs4] at h11
        have hcps : ∀ c ∈ [rc], HeldOwned aag σ c := fun c hc => by
          rw [List.mem_singleton] at hc; subst hc; exact hroot
        obtain ⟨dest, hdo, hrest⟩ := irqIssue_tail (cps := [rc]) hp hcps (by simp) h11
        obtain ⟨ei, -⟩ := returnOkE_ok hrest
        subst hn
        rw [ha4] at ei
        exact ⟨p, fi, ps, rc, rs, rest, dest, _, rfl, hdo, ei⟩
      · rw [if_neg hn] at h; thr h
  | _ => thr h

/-- **Valid VSpace caps** (l4v `valid_cap` for the arch caps, `valid_table_caps`): a held ASID-pool cap has a pool object and an aligned base, a held PML4 cap a PML4
object whose user half is empty while the cap is unmapped. A P4 invariant of the same tier as `RootAlignedA` (`[bridge]` from P3 `VsNamed.empty` + `VsRel`, `VsSlotsW`;
on the entry layer's `ArchFinHyp` list). -/
structure VsCapsA {Z : Type} [StateExt Z] (σ : State Z) : Prop where
  pool : ∀ sl p b, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.asidPoolCap p b)) →
    asidLowBitsOf b = 0 ∧ ∃ f, σ.kheap p = some (.archObj (.asidPool f))
  pml4 : ∀ sl r m, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pml4Cap r m)) → m = none →
    ∃ f, σ.kheap r = some (.archObj (.pageMapL4 f)) ∧ ∀ i, UserPml4 i → f i = .invalidPML4E
  page : ∀ sl dev b R mt sz asid v, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pageCap dev b R mt sz (some (asid, v)))) →
    UserPml4 (ucast 9 (getPml4Index v))
  /-- A held large-page cap (mapped or not) does not wrap the address space (`PaM` of `frameMaskOf .Large`). -/
  pageLarge : ∀ sl dev b R mt md, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pageCap dev b R mt .x64LargePage md)) →
    b.toNat + 2 ^ 21 ≤ 2 ^ 64
  pt : ∀ sl p m, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pageTableCap p m)) →
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (m = none → ∃ f, σ.kheap p = some (.archObj (.pageTable f)) ∧ ∀ i, f i = .invalidPTE) ∧
    ∀ a v, m = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))
  pd : ∀ sl p m, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pageDirectoryCap p m)) →
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (m = none → ∃ f, σ.kheap p = some (.archObj (.pageDirectory f)) ∧ ∀ i, f i = .invalidPDE) ∧
    ∀ a v, m = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))
  pdpt : ∀ sl p m, HolderOkA σ sl.1 → capsOfState σ sl = some (.archObjectCap (.pdPointerTableCap p m)) →
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (m = none → ∃ f, σ.kheap p = some (.archObj (.pdPointerTable f)) ∧ ∀ i, f i = .invalidPDPTE) ∧
    ∀ a v, m = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))

theorem VsAligned.of_keep {Z : Type} [StateExt Z] {σ σp : State Z} (h : VsAligned σ) (hK : VsKeepA σ σp) : VsAligned σp :=
  fun q ko p hr hk ht => h q ko p (VsReach.of_keep hK hr) ((hK.obj q ht.vs).1 hk) ht

/-- `VsCapsA` along a step that keeps the VSpace objects, the ASID table and every cap (`Carry`). -/
theorem VsCapsA.of_keep {Z : Type} [StateExt Z] {σ σp : State Z} (h : VsCapsA σ) (hK : VsKeepA σ σp)
    (hc : capsOfState σp = capsOfState σ) (hh : ∀ p, HolderOkA σp p → HolderOkA σ p) : VsCapsA σp where
  pool sl p b hho hcap := by
    rw [hc] at hcap
    obtain ⟨hl, f, hk⟩ := h.pool sl p b (hh _ hho) hcap
    exact ⟨hl, f, (hK.obj p (by simp [IsVsObj])).2 hk⟩
  page sl dev b R mt sz asid v hho hcap := by
    rw [hc] at hcap
    exact h.page sl dev b R mt sz asid v (hh _ hho) hcap
  pageLarge sl dev b R mt md hho hcap := by
    rw [hc] at hcap
    exact h.pageLarge sl dev b R mt md (hh _ hho) hcap
  pml4 sl r m hho hcap := by
    rw [hc] at hcap
    exact fun hm => by
      obtain ⟨f, hk, he⟩ := h.pml4 sl r m (hh _ hho) hcap hm
      exact ⟨f, (hK.obj r (by simp [IsVsObj])).2 hk, he⟩
  pt sl p m hho hcap := by
    rw [hc] at hcap
    obtain ⟨h1, h2, ho, h4⟩ := h.pt sl p m (hh _ hho) hcap
    exact ⟨h1, h2, fun hm => by obtain ⟨f, hk, he⟩ := ho hm; exact ⟨f, (hK.obj p (by simp [IsVsObj])).2 hk, he⟩, h4⟩
  pd sl p m hho hcap := by
    rw [hc] at hcap
    obtain ⟨h1, h2, ho, h4⟩ := h.pd sl p m (hh _ hho) hcap
    exact ⟨h1, h2, fun hm => by obtain ⟨f, hk, he⟩ := ho hm; exact ⟨f, (hK.obj p (by simp [IsVsObj])).2 hk, he⟩, h4⟩
  pdpt sl p m hho hcap := by
    rw [hc] at hcap
    obtain ⟨h1, h2, ho, h4⟩ := h.pdpt sl p m (hh _ hho) hcap
    exact ⟨h1, h2, fun hm => by obtain ⟨f, hk, he⟩ := ho hm; exact ⟨f, (hK.obj p (by simp [IsVsObj])).2 hk, he⟩, h4⟩

theorem asidHigh_add (b : Asid) (off : AsidLowIndex) (hb : asidLowBitsOf b = 0) :
    asidHighBitsOf (ucast asidRepLen off + b) = asidHighBitsOf b := by
  have hb' : b.toNat % 512 = 0 := by
    have := congrArg BitVec.toNat hb
    simpa [asidLowBitsOf, ucast, asidLowLen, BitVec.toNat_setWidth] using this
  have ho : off.toNat < 512 := off.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [asidHighBitsOf, ucast, asidLowBits, asidLowLen, asidHighLen, asidRepLen, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_add]
  omega

/-- **The ASID-control arm**: decode followed by perform keeps `Integrity` and `PasRefined`. -/
theorem asidControl_decode_perform {σ s' σp : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : AsidControlInvocation} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (hpp : PasRefined aag σp) (hcd : σp.curDomain = σ.curDomain) (hcte : HeldAt aag σ cte (.archObjectCap .asidControlCap))
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hutv : ∀ c ∈ ex, ∀ dev p n f, c.1 = .untypedCap dev p n f → UtValid p n f)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte .asidControlCap ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokeASIDControl i) (hperf : y ∈ ((performAsidControlInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, p, fi, ⟨pp, pc⟩, rc, rs, rest, dest, base, hex, hdo, hinv⟩ := decodeAsidControl_facts hp (fun c hc => (hx c hc).toOwned) hdec
  have hinv' := hi.symm.trans hinv
  injection hinv' with hi'
  subst hi'
  have hmem : ((.untypedCap false p pageBits fi : Cap), ((pp, pc) : CslotPtr)) ∈ ex := by rw [hex]; exact List.mem_cons_self
  have hpar := hx _ hmem
  have hv : UtValid p pageBits fi := hutv _ hmem false p pageBits fi rfl
  have hasid : ∀ a, aag.asidAbs a = aag.subject := fun a => hcte.asid_owned hp rfl (by simp [acapAsid])
  have hreg := untypedRegion_owned hp hpar.own hpar.cap
  have hfr : aag.objAbs p = aag.subject := hreg p le_rfl (by have := Nat.two_pow_pos pageBits; omega)
  refine performAsidControlInvocation_makePool_step hpp p dest (pp, pc) base hv.geom hreg hpar.own hdo (by rw [hcd]; exact hdom) (fun s => ?_)
    (fun a _ _ => hasid a) hperf
  exact
    { objs := fun a o ho ha => by
        have e : o = p := by simpa [objRefsAc, archObjRefsAc, aobjRef] using ho
        subst e
        rw [hdo, hfr]; exact hp.wf.2.1 _
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a hc => by cases hc
      replyLbl := fun r r' hc => by cases hc
      replyGrantOk := fun r r' hc => by cases hc
      asid := fun a asid' hc ha => by
        cases hc
        rw [hdo, hasid asid']; exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi
      io := fun f l o q hc => (by cases hc), ioCtl := fun hc => by cases hc }

instance roGetAsidPool {Z : Type} [StateExt Z] (p : ObjRef) : IsRO (getAsidPool (Z := Z) p) := by
  first
  | (unfold getAsidPool; roe0)
  | exact ⟨fun σ x hx => by
      unfold getAsidPool at hx
      obtain ⟨y, hy, hx'⟩ := bind_mem hx
      obtain ⟨ko, -, e⟩ := getObject_memC hy
      subst e
      rcases ko with _ | _ | _ | _ | _ | _ | _ | ao <;> first | exact absurd hx' (by simp [NonDet.fail]) | skip
      · cases ao <;> first | exact absurd hx' (by simp [NonDet.fail]) | (have := pure_mem hx'; rw [this])⟩

theorem decodeAsidPool_facts {σ s' : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef} {base : Asid}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.asidPoolCap p base) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ r slot rest, ∃ off : AsidLowIndex, ex = (.archObjectCap (.pml4Cap r none), slot) :: rest ∧
      σ.archState.x64AsidTable (asidHighBitsOf base) = some p ∧ ucast asidRepLen off + base ≠ 0 ∧
      inv = .invokeASIDPool (.assign (ucast asidRepLen off + base) p slot) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.asidPoolCap p base) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation] at h
  by_cases hl : invocationType label = .archInvocationLabel .x64ASIDPoolAssign
  swap
  · rw [if_neg hl] at h; thr h
  rw [if_pos hl] at h
  by_cases hlen : ex.length > 0
  swap
  · rw [if_neg hlen] at h; thr h
  rw [if_pos hlen] at h
  obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
    rcases ex with _ | ⟨c0, rest⟩
    · simp at hlen
    · exact ⟨c0, rest, rfl⟩
  subst hex
  obtain ⟨pdCap, slot⟩ := c0
  simp only [the, List.getElem?_cons_zero] at h
  cases pdCap with
  | archObjectCap ac =>
    cases ac with
    | pml4Cap r md =>
      cases md with
      | some m => thr h
      | none =>
        obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
        obtain ⟨hs1, h1'⟩ := liftRO_ok h1
        have ea : a1 = σ.archState.x64AsidTable := (Prod.mk.inj (show (a1, σ) = (σ.archState.x64AsidTable, σ) from h1')).1
        subst ea
        rw [hs1] at h2
        dR h2
        obtain ⟨hn1, h3⟩ := bindE_when h2
        obtain ⟨hn2, h4⟩ := bindE_when h3
        dL h4
        dR h4
        dW h4
        obtain ⟨a10, s10, h10, h11⟩ := bindE_ok h4
        obtain ⟨hs10, h10'⟩ := liftRO_ok h10
        have hmem := (selectExt_inv h10').1
        rw [hs10] at h11
        obtain ⟨ei, -⟩ := returnOkE_ok h11
        refine ⟨r, slot, rest, a10, rfl, ?_, hmem.2, ei⟩
        rcases hq : σ.archState.x64AsidTable (asidHighBitsOf base) with _ | q
        · rw [hq] at hn1; exact absurd rfl hn1
        · rw [hq] at hn2
          have e := not_not.1 hn2
          simp only [the] at e
          rw [e]
    | _ => thr h
  | _ => thr h

/-- **The ASID-pool arm** (assign): decode followed by perform keeps `Integrity` and `PasRefined`. Premises: the held pool cap and PML4 cap, `VsCapsA`, and the two ASID-table
facts `hinj` (`AsidTabInj`, `[J-asid-inj]`) and `hfac` (`AsidAbsClass`, a policy well-formedness), both on the entry layer's list. -/
theorem asidPool_decode_perform {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp) {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef} {base : Asid}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : AsidPoolInvocation} {y : Unit × State Unit}
    (hp : PasRefined aag σ) (hcte : HeldAt aag σ cte (.archObjectCap (.asidPoolCap p base)))
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1) (hv : VsCapsA σ)
    (hinj : AsidTabInj σ)
    (hfac : AsidAbsClass aag)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.asidPoolCap p base) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokeASIDPool i) (hperf : y ∈ ((performAsidPoolInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, r, slot, rest, off, hex, htab, hne, hinv⟩ := decodeAsidPool_facts hdec
  have hinv' := hi.symm.trans hinv
  injection hinv' with hi'
  subst hi'
  have hex0 : HeldAt aag σ slot (.archObjectCap (.pml4Cap r none)) := hx _ (by rw [hex]; exact List.mem_cons_self)
  have hv' := hv.of_keep (vsKeep_of_carry C) C.caps (fun _ hh => C.holder hh)
  obtain ⟨hlow, f0, hpool⟩ := hv'.pool cte p base (hcte.carry C).holder (by rw [C.caps]; exact hcte.cap)
  obtain ⟨fr, hrk, hrf⟩ := hv'.pml4 slot r none (hex0.carry C).holder (by rw [C.caps]; exact hex0.cap) rfl
  have hhigh := asidHigh_add base off hlow
  have hpoolOwn : aag.objAbs p = aag.subject :=
    hcte.control_owned hp (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred])
  have hr : aag.objAbs r = aag.subject :=
    hex0.control_owned hp (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred])
  have hasid : aag.asidAbs (ucast asidRepLen off + base) = aag.subject :=
    hcte.asid_owned hp rfl (a := ucast asidRepLen off + base) (by simp only [acapAsid, Set.mem_setOf_eq]; exact ⟨hhigh, hne⟩)
  exact asidAssign_step hpp hex0.own hpoolOwn hr hasid (by rw [C.caps]; exact hex0.cap) hpool hrk hrf (by rw [C.arch, hhigh]; exact htab)
    (fun a b q h1 h2 => hinj a b q (by rw [← C.arch]; exact h1) (by rw [← C.arch]; exact h2)) hfac hperf

end

end Fl4Proofs.P4
