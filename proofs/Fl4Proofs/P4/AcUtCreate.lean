/-
P4 (DESIGN.md §9), S2b, AArch64: **`createCap` and the `mapMx createCap` loop keep `Integrity` and `PasRefined`**
(l4v `create_cap_pas_refined`, `create_cap_integrity`, `retype_region_..._loop`).

The new cap names only the new object (its extent), so every edge it asks for is `subject → subject`
(`PolicyWf` second clause); the CDT link `untyped ← dest` is between two subject-labelled slots.
Premises: `NewCapFacts` (the new cap's extent is subject-labelled and it carries no ASID / IRQ authority; the ASID
pool type is excluded by the decode) and that a new reply object has no TCB (it is a default reply).
-/
import Fl4Proofs.P4.AcCsIns
import Fl4Proofs.P4.AcCsMove
import Fl4Proofs.P4.AcUtRetype

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- A cap that only names subject-labelled objects, with no ASID / IRQ authority, is `CapPolicyOk` in a subject object. -/
theorem CapPolicyOk.of_new {σ : State Z} (hp : PasRefined aag σ) {x : ObjRef} {c : Cap}
    (hx : aag.objAbs x = aag.subject) (hobj : ∀ o ∈ objRefsAc c, aag.objAbs o = aag.subject)
    (hun : ∀ o ∈ untypedRange c, aag.objAbs o = aag.subject)
    (hrep : ∀ r r' rep t, c = .replyCap r r' → σ.kheap r = some (.reply rep) → rep.replyTcb ≠ some t)
    (hasid : ∀ a, c = .archObjectCap a → acapAsid a = ∅) (hirq : capIrqsControlled c = ∅)
    (hgr : ∀ r r', c = .replyCap r r' → Rights.allowGrant ∈ r' → aag.subject ∈ aag.replyGrantLabels)
    (hio : ∀ f l o, c ≠ .archObjectCap (.ioPortCap f l o))
    (hioc : c ≠ .archObjectCap .ioPortControlCap := by intro h; cases h) :
    CapPolicyOk aag σ x c where
  objs a o ho _ := by rw [hx, hobj o ho]; exact hp.wf.2.1 a
  untyped o ho := by rw [hx, hun o ho]; exact hp.wf.2.1 _
  reply r r' rep t a hc _ hk ht := absurd ht (hrep r r' rep t hc hk)
  replyLbl r r' hc := by
    subst hc
    rw [hx, hobj r (by simp [objRefsAc, objRefs])]
  replyGrantOk r r' hc hg := by rw [hx]; exact hgr r r' hc hg
  asid a asid hc ha := by rw [hasid a hc] at ha; exact absurd ha (by simp)
  irq i hi := by rw [hirq] at hi; exact absurd hi (by simp)
  io f l o q hc _ _ := absurd hc (hio f l o)
  ioCtl hc := absurd hc hioc

theorem defaultCap_ne_io (ty : ApiObjectType) (oref : ObjRef) (bits : Nat) (dev : Bool) (f l o) :
    defaultCap ty oref bits dev ≠ .archObjectCap (.ioPortCap f l o) := by
  cases ty <;> simp [defaultCap]
  rename_i a; cases a <;> simp [archDefaultCap]

theorem defaultCap_ne_ioCtl (ty : ApiObjectType) (oref : ObjRef) (bits : Nat) (dev : Bool) :
    defaultCap ty oref bits dev ≠ .archObjectCap .ioPortControlCap := by
  cases ty <;> simp [defaultCap]
  rename_i a; cases a <;> simp [archDefaultCap]

/-- **[J-decode]** what the decode and the retype give about the cap a new object gets. -/
structure NewCapFacts (aag : PASX L) (ty : ApiObjectType) (bits : Nat) (dev : Bool) (oref : ObjRef) : Prop where
  obj : ∀ o ∈ objRefsAc (defaultCap ty oref bits dev), aag.objAbs o = aag.subject
  untyped : ∀ o ∈ untypedRange (defaultCap ty oref bits dev), aag.objAbs o = aag.subject
  irq : capIrqsControlled (defaultCap ty oref bits dev) = ∅
  asid : ∀ a, defaultCap ty oref bits dev = .archObjectCap a → acapAsid a = ∅
  /-- **[J-decode]** (S0 delta 3, G15): a retyped Reply object's Grant cap is held at a `replyGrantLabels` label. -/
  grant : ∀ r r', defaultCap ty oref bits dev = .replyCap r r' → Rights.allowGrant ∈ r' → aag.subject ∈ aag.replyGrantLabels

/-- The CDT after `createCap`'s `setCdt`. -/
theorem createCap_step {σ : State Z} {ty : ApiObjectType} {bits : Nat} {ut dest : CslotPtr} {dev : Bool}
    {oref : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ) (hu : aag.objAbs ut.1 = aag.subject)
    (hd : aag.objAbs dest.1 = aag.subject) (hf : NewCapFacts aag ty bits dev oref)
    (hoo : aag.objAbs oref = aag.subject)
    (hrep : ty = .replyObject → ∀ rep t, σ.kheap oref = some (.reply rep) → rep.replyTcb ≠ some t)
    (h : x ∈ ((createCap ty bits ut dev (dest, oref) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  unfold createCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.cdt dest, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.cdt, σ) := hy2
  subst e2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨I3, P3, R3⟩ := setCdt_step (aag := aag) hp (t := Function.update σ.cdt dest (some ut))
    (fun q hq => by
      by_cases hqd : q = dest
      · subst hqd; exact hd
      · exact absurd (by simp [Function.update_of_ne hqd]) hq)
    (fun s s' hs => by
      by_cases hqd : s' = dest
      · subst hqd
        simp only [Function.update_self, Option.some.injEq] at hs
        subst hs
        exact CdtEdgeOk.owned hp hu hd
      · rw [Function.update_of_ne hqd] at hs
        exact ⟨hp.objs _ _ _ (.cdt s s' hs), hp.objs _ _ _ (.cdtDel s s' hs)⟩) hy3
  simp only at I3 P3 R3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨I4, P4, R4⟩ := doExtendedOp_step P3 hy4
  simp only at I4 P4 R4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, R5⟩ := setOriginal_step P4 hd hy5
  simp only at I5 P5 R5
  have hpol : CapPolicyOk aag s5 dest.1 (defaultCap ty oref bits dev) :=
    CapPolicyOk.of_new P5 hd hf.obj hf.untyped
      (fun r r' rep t hc hk => by
        have hk' := (R3.trans (R4.trans R5)) r rep hk
        have hr : ty = .replyObject ∧ r = oref := by
          cases ty <;> simp [defaultCap] at hc <;> exact ⟨rfl, hc.1.symm⟩
        obtain ⟨hty, hr⟩ := hr
        subst hr
        exact hrep hty rep t hk')
      hf.asid hf.irq hf.grant (defaultCap_ne_io ty oref bits dev) (defaultCap_ne_ioCtl ty oref bits dev)
  obtain ⟨dp, dc⟩ := dest
  obtain ⟨I6, P6, R6, -, -, -⟩ := setCap_step P5 hd hpol h5
  exact ⟨Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 I6)), P6,
    R3.trans (R4.trans (R5.trans R6))⟩

/-- The `mapMx createCap` loop of `invokeUntypedWith`. -/
theorem createCapLoop_step {ty : ApiObjectType} {bits : Nat} {ut : CslotPtr} {dev : Bool} :
    ∀ (l : List (CslotPtr × ObjRef)) {σ : State Z} {x : Unit × State Z}, PasRefined aag σ →
    aag.objAbs ut.1 = aag.subject →
    (∀ p ∈ l, aag.objAbs p.1.1 = aag.subject ∧ aag.objAbs p.2 = aag.subject ∧ NewCapFacts aag ty bits dev p.2) →
    (ty = .replyObject → ∀ p ∈ l, ∀ rep t, σ.kheap p.2 = some (.reply rep) → rep.replyTcb ≠ some t) →
    x ∈ ((NonDet.mapMx (createCap ty bits ut dev) l : SMonad Z Unit) σ).1 →
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2
  | [], σ, x, hp, _, _, _, h => by
    have : x = ((), σ) := h
    subst this
    exact ⟨Integrity.refl _ _, hp, ReplyKeep.refl _⟩
  | p :: ps, σ, x, hp, hu, hl, hr, h => by
    obtain ⟨y, hy, h1⟩ := bind_mem (m := createCap ty bits ut dev p) (f := fun _ => NonDet.mapMx (createCap ty bits ut dev) ps) h
    obtain ⟨hd, hoo, hf⟩ := hl p (List.mem_cons_self ..)
    obtain ⟨I1, P1, R1⟩ := createCap_step hp hu hd hf hoo (fun hty => hr hty p (List.mem_cons_self ..)) hy
    obtain ⟨I2, P2, R2⟩ := createCapLoop_step ps P1 hu (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun hty q hq rep t hk => hr hty q (List.mem_cons_of_mem _ hq) rep t (R1 _ _ hk)) h1
    exact ⟨Integrity.trans I1 I2, P2, R1.trans R2⟩

end

end Fl4Proofs.P4
