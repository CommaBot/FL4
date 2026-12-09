/-
P4 (DESIGN.md §9), S4b, AArch64: **the ASID-control and ASID-pool decoders establish `AsidCtlInvOk` / `AsidPoolInvOk`**
(the premises of `archPerformInvocation_vs_step`'s ASID arms).

* `decodeAsidControl_ok` (MakePool): from the held ASID-control cap, the held free-untyped page cap and the held root CNode
  cap: `UtGeom` (`utValid_of_entry`), the page's objects are the subject's (`CapPolicyOk.untyped` and `PolicyWf.1`), the parent
  and destination slots are the subject's, the subject is in the current domain (`pasCurDomain_of_entry`), the new pool cap's
  policy, and every ASID is the subject's (the held control cap's `acapAsid = univ`). No premise.
* `decodeAsidPool_ok` (assign): see below.
New module.
-/
import Fl4ProofsA64.P4.AcVsDecAsid
import Fl4ProofsA64.P4.AcUtEntry
import Fl4ProofsA64.P4.AcVsBridge3
import Fl4ProofsA64.P4.AcPerformS3b

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {Lb : Type} {aag : PASA Lb}

theorem decodeAsidControl_ok
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject) {label : Data} {args : List Data}
    {cte : CslotPtr} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {s' : State Unit}
    (hc : HeldAt aag σ cte (.archObjectCap .asidControlCap)) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((decodeAsidControlInvocation label args cte .asidControlCap ex :
      SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ i, inv = .invokeASIDControl i ∧ AsidCtlInvOk aag σ i := by
  obtain ⟨hs, p, fi, parent, rc, rs, rest, dest, free, hex, hdo, hinv⟩ :=
    decodeAsidControl_facts hp (fun c hc' => ⟨c.2, (hx c hc').own, (hx c hc').cap⟩) h
  have hpar : HeldAt aag σ parent (.untypedCap false p pageBits fi) :=
    hx (.untypedCap false p pageBits fi, parent) (by rw [hex]; exact List.mem_cons_self)
  have ut := utValid_of_entry X.toJStage3A hpar.holder hpar.cap
  have hreg : ∀ x : Word, p.toNat ≤ x.toNat → x.toNat < p.toNat + 2 ^ pageBits → aag.objAbs x = aag.subject :=
    fun x h1 h2 => by
      have := (CapPolicyOk.of_slot hp hpar.cap).untyped x ⟨h1, h2⟩
      rw [hpar.own] at this
      exact (hp.wf.1 _ this).symm
  have hasid : ∀ a' : Asid, aag.asidAbs a' = aag.subject := fun a' => by
    have := (CapPolicyOk.of_slot hp hc.cap).asid .asidControlCap a' rfl (by simp [acapAsid])
    rw [hc.own] at this
    exact (hp.wf.1 _ this).symm
  have hfr : aag.objAbs p = aag.subject := hreg p (le_refl _) (by have : 0 < 2 ^ pageBits := by positivity
                                                                  omega)
  have hpol : ∀ s0 : State Unit, CapPolicyOk aag s0 dest.1
      (.archObjectCap (.asidPoolCap p ((ucast asidRepLen free : Asid) <<< asidLowBits))) := fun s0 =>
    { objs := fun a' o ho ha => by
        have e : o = p := by simpa [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj] using ho
        subst e
        rw [hdo, hfr]
        exact hp.wf.2.1 a'
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a' hc' => by cases hc'
      replyLbl := fun r r' hc' => by cases hc'
      replyGrantOk := fun r r' hc' => by cases hc'
      asid := fun a' asid hc' _ => by
        cases hc'
        rw [hdo, hasid asid]
        exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi }
  refine ⟨hs, _, hinv, ?_⟩
  exact ⟨⟨by unfold pageBits; norm_num, by unfold pageBits; norm_num, ut.nowrap⟩, hreg, hpar.own, hdo,
    pasCurDomain_of_entry X hp hown, hpol, fun a' _ _ => hasid a'⟩

/-! ## ASID pool: assign -/

private theorem pw_asidRep : (2 : Nat) ^ asidRepLen = 65536 := rfl
private theorem pw_asidLow : (2 : Nat) ^ asidLowLen = 512 := rfl
private theorem pw_asidHigh : (2 : Nat) ^ asidHighLen = 128 := rfl

/-- An ASID is its high and low bits. -/
theorem asid_ext {x y : Asid} (h1 : asidHighBitsOf x = asidHighBitsOf y) (h2 : asidLowBitsOf x = asidLowBitsOf y) :
    x = y := by
  have a1 := congrArg BitVec.toNat h1
  have a2 := congrArg BitVec.toNat h2
  unfold asidHighBitsOf asidLowBits ucast at a1
  unfold asidLowBitsOf ucast at a2
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at a1
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at a2
  simp only [pw_asidLow, pw_asidHigh, pw_asidRep, Nat.reducePow] at a1 a2
  have hx := x.isLt
  have hy := y.isLt
  simp only [pw_asidRep] at hx hy
  apply BitVec.eq_of_toNat_eq
  omega

/-- Adding a free low offset to an aligned base keeps the high bits and has the offset as low bits. -/
theorem asid_off_base {base : Asid} (hb : asidLowBitsOf base = 0) (off : AsidLowIndex) :
    asidHighBitsOf ((ucast asidRepLen off : Asid) + base) = asidHighBitsOf base ∧
    asidLowBitsOf ((ucast asidRepLen off : Asid) + base) = off := by
  have hb' := congrArg BitVec.toNat hb
  unfold asidLowBitsOf ucast at hb'
  rw [BitVec.toNat_setWidth] at hb'
  have hz : (BitVec.toNat (0 : AsidLowIndex)) = 0 := rfl
  rw [hz] at hb'
  simp only [pw_asidLow, Nat.reducePow] at hb'
  have hoff := off.isLt
  have hbl := base.isLt
  simp only [pw_asidLow, pw_asidRep, Nat.reducePow] at hoff hbl
  constructor
  · apply BitVec.eq_of_toNat_eq
    unfold asidHighBitsOf asidLowBits ucast
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    simp only [pw_asidLow, pw_asidHigh, pw_asidRep, Nat.reducePow]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold asidLowBitsOf ucast
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth]
    simp only [pw_asidLow, pw_asidRep, Nat.reducePow]
    omega

/-- **ASID-pool assign** from the held pool cap, the held unmapped root cap and the table. **Scoped hook** `hbase`
(Architect ruling 2026-12-07, owner: the future P3 consolidated `CapValidA` arch-cap pass): the invoked pool cap's base is
aligned to its pool (`asidLowBitsOf base = 0`); without it `ucast offset + base` may leave the cap's pool. -/
theorem decodeAsidPool_ok
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hp : PasRefined aag σ) {label : Data} {args : List Data} {cte : CslotPtr} {pl : ObjRef} {base : Asid}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {s' : State Unit}
    (hbase : asidLowBitsOf base = 0)
    (hc : HeldAt aag σ cte (.archObjectCap (.asidPoolCap pl base))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok inv, s') ∈ ((decodeAsidPoolInvocation label args cte (.asidPoolCap pl base) ex :
      SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ i, inv = .invokeASIDPool i ∧ AsidPoolInvOk aag σ i := by
  obtain ⟨hs, ptp, ptSlot, rest, off, hex, htab0, hne, hinv⟩ := decodeAsidPool_facts h
  have htab : σ.archState.armAsidTable (asidHighBitsOf base) = some pl := htab0
  have hpt : HeldAt aag σ ptSlot (.archObjectCap (.pageTableCap ptp .vsRootPtT none)) :=
    hx _ (by rw [hex]; exact List.mem_cons_self)
  obtain ⟨hh, hlow⟩ := asid_off_base hbase off
  have hpc := CapPolicyOk.of_slot hp hc.cap
  have hptc := CapPolicyOk.of_slot hp hpt.cap
  have hpl : aag.objAbs pl = aag.subject := by
    have := hpc.objs .control pl (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
      (by simp [capAuthConferred, archCapAuthConferred])
    rw [hc.own] at this
    exact (hp.wf.1 _ this).symm
  have hasid : aag.asidAbs ((ucast asidRepLen off : Asid) + base) = aag.subject := by
    have := hpc.asid _ ((ucast asidRepLen off : Asid) + base) rfl ⟨hh, hne⟩
    rw [hc.own] at this
    exact (hp.wf.1 _ this).symm
  have hedge : (aag.subject, Auth.control, aag.objAbs ptp) ∈ aag.policy := by
    have := hptc.objs .control ptp (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
      (by simp [capAuthConferred, archCapAuthConferred])
    rw [hpt.own] at this
    exact this
  have hpol : CapPolicyOk aag σ ptSlot.1
      (.archObjectCap (updateMapData (.pageTableCap ptp .vsRootPtT none) (some ((ucast asidRepLen off : Asid) + base, 0)))) :=
    { objs := fun a' o ho ha => by
        have e : o = ptp := by simpa [updateMapData, objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj] using ho
        have e2 : a' = .control := by simpa [updateMapData, capAuthConferred, archCapAuthConferred] using ha
        subst e; subst e2
        rw [hpt.own]
        exact hedge
      untyped := fun o ho => by simp [untypedRange] at ho
      reply := fun r r' rep t a' hc' => by cases hc'
      replyLbl := fun r r' hc' => by cases hc'
      replyGrantOk := fun r r' hc' => by cases hc'
      asid := fun a' asid hc' hm => by
        cases hc'
        obtain ⟨v, hv⟩ := hm
        simp [updateMapData] at hv
        rw [hpt.own, hv.1.symm, hasid]
        exact hp.wf.2.1 _
      irq := fun i hi => by simp [capIrqsControlled] at hi }
  obtain ⟨pt0, hk0, -, hemp⟩ := unmCap_empty_of_entry X hpt.holder hpt.cap
  refine ⟨hs, _, hinv, .pageTableCap ptp .vsRootPtT none, hpt.own, hpt.cap, rfl, hpol, ?_⟩
  exact { own := hpl
          edge := by show (aag.objAbs pl, Auth.control, aag.objAbs ptp) ∈ aag.policy; rw [hpl]; exact hedge
          lookup := fun a' hl1 ht1 => by
            have hi : asidHighBitsOf a' = asidHighBitsOf base :=
              X.tabInj _ _ _ ht1 htab
            have e : a' = (ucast asidRepLen off : Asid) + base := asid_ext (by rw [hi, hh]) hl1
            rw [e, hasid]
            exact hedge
          root := ⟨pt0, hk0, hemp⟩ }

end

end

end Fl4ProofsA64.P4
