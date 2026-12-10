/-
P4 (DESIGN.md §9), S2a, AArch64: **`capMove` and `capSwap` keep `Integrity` and `PasRefined`** (l4v `cap_move_integrity`,
`cap_swap_integrity`, `*_pas_refined`).

Authority premises (l4v `authorised_cnode_inv`): the slots are in objects of the subject's label; each cap written
is authority-derived from the cap currently in the slot it comes from. No other premises.
-/
import Fl4Proofs.P4.AcCsIns

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The empty cap confers nothing. -/
theorem CapPolicyOk.null {σ : State Z} (x : ObjRef) : CapPolicyOk aag σ x .nullCap where
  objs a o ho _ := by simp [objRefsAc, objRefs] at ho
  untyped o ho := by simp [untypedRange] at ho
  reply r r' rep t a hc _ _ _ := by cases hc
  replyLbl r r' hc := by cases hc
  replyGrantOk r r' hc _ := by cases hc
  asid a asid hc _ := by cases hc
  irq i hi := by simp [capIrqsControlled] at hi
  io f l o q hc _ _ := by cases hc
  ioCtl hc := by cases hc

theorem setCdt_step {σ : State Z} {t : Cdt} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : ∀ q, t q ≠ σ.cdt q → aag.objAbs q.1 = aag.subject)
    (hcd : ∀ s s', t s' = some s → CdtEdgeOk aag s s') (h : x ∈ ((setCdt t : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  rw [setCdt_mem h]
  refine ⟨Integrity.of_keep rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl (fun q hq => ?_),
    PasRefined.of_sameHeap hp rfl rfl rfl hcd, ReplyKeep.refl _⟩
  rcases hq with hq | hq
  · exact hown q hq
  · exact absurd rfl hq

/-- The CDT step of `capMove`. -/
theorem cdtMove_step {σ : State Z} {src dest : CslotPtr} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (h : x ∈ ((setCdt (fun r => if (Function.update (Function.update σ.cdt dest (σ.cdt src)) src none) r = some src
        then some dest else (Function.update (Function.update σ.cdt dest (σ.cdt src)) src none) r) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  have hsd : aag.objAbs src.1 = aag.objAbs dest.1 := by rw [hs, hd]
  refine setCdt_step hp ?_ ?_ h
  · intro q hq
    by_cases hqd : q = dest
    · subst hqd; exact hd
    by_cases hqs : q = src
    · subst hqs; exact hs
    simp only [Function.update_of_ne hqd, Function.update_of_ne hqs] at hq
    by_cases hc : σ.cdt q = some src
    · exact hp.cdt_child_owned hc hs
    · simp [hc] at hq
  · intro s s' hs'
    by_cases hqd : s' = dest
    · subst hqd
      by_cases hds : s' = src
      · subst hds; simp at hs'
      simp only [Function.update_self, Function.update_of_ne hds] at hs'
      by_cases hc : σ.cdt src = some src
      · simp only [hc, if_true, Option.some.injEq] at hs'
        subst hs'
        exact CdtEdgeOk.owned hp hd hd
      · simp only [hc, if_false] at hs'
        exact CdtEdgeOk.old hp hs' rfl hsd
    by_cases hqs : s' = src
    · subst hqs; simp at hs'
    simp only [Function.update_of_ne hqd, Function.update_of_ne hqs] at hs'
    by_cases hc : σ.cdt s' = some src
    · simp only [hc, if_true, Option.some.injEq] at hs'
      subst hs'
      exact CdtEdgeOk.old hp hc hsd rfl
    · simp only [hc, if_false] at hs'
      exact CdtEdgeOk.old hp hs' rfl rfl

/-- **`capMove`** (module docstring). -/
theorem capMove_step {σ : State Z} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (hder : ∃ srcCap, capsOfState σ src = some srcCap ∧ AuthDerived newCap srcCap)
    (h : x ∈ ((capMove newCap src dest : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ∀ q, q ≠ src → q ≠ dest → capsOfState x.2 q = capsOfState σ q := by
  obtain ⟨dp, dc⟩ := dest
  obtain ⟨sp, sc⟩ := src
  dsimp only at hs hd
  unfold capMove at h
  obtain ⟨srcCap, hsrc, hdv⟩ := hder
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  have hpol : CapPolicyOk aag σ dp newCap :=
    ((CapPolicyOk.of_slot hp hsrc).of_derived hdv (ReplyKeep.refl σ)).relabel (x := sp) (x' := dp) (by rw [hd, hs])
  obtain ⟨I1, P1, R1, -, -, C1⟩ := setCap_step hp hd hpol hy1
  simp only at I1 P1 R1
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨I2, P2, R2, -, -, C2⟩ := setCap_step P1 hs (CapPolicyOk.null _) hy2
  simp only at I2 P2 R2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s2.cdt (sp, sc), s2) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := (show y4 = (s2.cdt (dp, dc), s2) from hy4)
  subst e4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 := (show y5 = (s2.cdt, s2) from hy5)
  subst e5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := pure_mem hy7
  subst e7
  obtain ⟨⟨u8, s8⟩, hy8, h8⟩ := bind_mem h7
  obtain ⟨I8, P8, R8⟩ := cdtMove_step P2 hs hd hy8
  simp only at I8 P8 R8
  obtain ⟨⟨u9, s9⟩, hy9, h9⟩ := bind_mem h8
  obtain ⟨I9, P9, R9⟩ := doExtendedOp_step P8 hy9
  simp only at I9 P9 R9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s9.isOriginalCap, s9) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  obtain ⟨I11, P11, R11⟩ := setOriginal_step P9 hd hy11
  simp only at I11 P11 R11
  obtain ⟨I12, P12, -⟩ := setOriginal_step P11 hs h11
  have k8 : s8.kheap = s2.kheap := setCdt_kheap hy8
  have k9 : s9.kheap = s8.kheap := doExtendedOp_kheap hy9
  have k11 : s11.kheap = s9.kheap := setOriginal_kheap hy11
  have k12 : x.2.kheap = s11.kheap := setOriginal_kheap h11
  refine ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I8 (Integrity.trans I9 (Integrity.trans I11 I12)))),
    P12, fun q hqs hqd => ?_⟩
  have hk : x.2.kheap = s2.kheap := by rw [k12, k11, k9, k8]
  rw [capsOfState_of_kheap hk, C2 q hqs, C1 q hqd]

end

end Fl4Proofs.P4
