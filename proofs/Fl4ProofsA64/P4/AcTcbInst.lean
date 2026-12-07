/-
P4 (DESIGN.md §9), S2c, AArch64: **TCB-slot installs** (rows c11 `TCBSetHighVSpace` and the install half of c3):
`fl4InstallTcbCap target slot n (some (newCap, src))` = `fl4CapDelete (target, n-th slot)` followed by, unless
`newCap` is null, a `capInsert newCap src (target, n-th slot)` guarded by two `fl4TcbSameObject` checks
(l4v `install_tcb_cap`, `Tcb_AC.install_tcb_cap_*`).

* `capInsert_step_pol` (new, S2a untouched): `capInsert` with the l4v `pas_cap_cur_auth` shape of premise: the inserted
  cap's policy edges are in the policy **from every state** (`hpol : ∀ σ', CapPolicyOk aag σ' dest.1 newCap`), instead
  of being `AuthDerived` from the cap currently in the source slot, which the preceding delete may change.
  `CapPolicyOk.stateFree`: for a cap that is not a Reply cap this follows from `CapPolicyOk` at the entry state
  (the discharge at decode: the new cap is `AuthDerived` from a cap in a subject slot, `CapPolicyOk.of_slot` +
  `of_derived` + `relabel`).
* `fl4InstallTcbCap_fin` / `invokeSetHighVSpace_fin`: `FinPost` (`Integrity ∧ PasRefined ∧ FinK`) of every outcome. The
  delete is `fl4CapDelete_fin` (S2f) with `FinStable` = `finStable_qcap`, so the theorem carries S2f's records
  `FinRest` / `ArchFinOk`; the insert keeps `FinK` by `FinK.capInsert` (`AcTcbInstK`), because the
  `fl4TcbSameObject` check ties the new cap to a live cap (`KeyIn.of_same`).

Premises: `objAbs target = subject` (`ThreadCap` in a subject slot, `PolicyWf.1`), `objAbs src.1 = subject`
(the source slot is a subject slot: `lookupSlot…_owned`), `hpol` (state-free `CapPolicyOk` of `newCap` at `target`),
`hfb : FrameBound newCap` (a frame cap's range does not wrap: from the decoded frame cap).  No other premise.
-/
import Fl4ProofsA64.P4.AcCsIns
import Fl4ProofsA64.P4.AcFinArms
import Fl4ProofsA64.P4.AcFinInv
import Fl4ProofsA64.P4.AcTcbInstK

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- **`capInsert` with a state-free cap premise** (l4v `pas_cap_cur_auth` shape): the inserted cap's policy edges are
in the policy from every state (`hpol`, for caps that are not Reply caps: `CapPolicyOk.stateFree`), instead of being
`AuthDerived` from the cap currently in the source slot (which a preceding delete may change). -/
theorem capInsert_step_pol {σ : State Z} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (hpol : ∀ σ' : State Z, CapPolicyOk aag σ' dest.1 newCap)
    (h : x ∈ ((capInsert newCap src dest : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨dp, dc⟩ := dest
  dsimp only at hd hpol
  unfold capInsert at h
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsrc, e1⟩ := getCap_memC hy1
  simp only at hsrc e1
  have e1' := e1.symm
  subst e1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨-, e3⟩ := getCap_memC hy3
  simp only at e3
  have e3' := e3.symm
  subst e3'
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, R5⟩ := setUntypedCapAsFull_step hp hs hsrc hy5
  simp only at I5 P5 R5
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  have hpol' : CapPolicyOk aag s5 dp newCap := hpol s5
  obtain ⟨I6, P6, R6, -, -, -⟩ := setCap_step P5 hd hpol' hy6
  simp only at I6 P6 R6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := (show y7 = (s6.isOriginalCap, s6) from hy7)
  subst e7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 := pure_mem hy8
  subst e8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (s6.cdt src, s6) from hy9)
  subst e9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s6.cdt (dp, dc), s6) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  obtain ⟨I11, P11, R11⟩ := cdtInsert_step _ P6 hs hd hy11
  simp only at I11 P11 R11
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  obtain ⟨I12, P12, R12⟩ := doExtendedOp_step P11 hy12
  simp only at I12 P12 R12
  obtain ⟨I13, P13, -⟩ := setOriginal_step P12 hd h12
  exact ⟨Integrity.trans I5 (Integrity.trans I6 (Integrity.trans I11 (Integrity.trans I12 I13))), P13⟩


/-- A cap that is not a Reply cap has its policy edges in the policy from every state once it has them in one. -/
theorem CapPolicyOk.stateFree {σ : State Z} {x : ObjRef} {c : Cap} (h : CapPolicyOk aag σ x c)
    (hNR : ∀ r r', c ≠ .replyCap r r') (σ' : State Z) : CapPolicyOk aag σ' x c where
  objs := h.objs
  untyped := h.untyped
  reply r r' rep t a hc _ _ _ := absurd hc (hNR r r')
  replyLbl r r' hc := absurd hc (hNR r r')
  replyGrantOk r r' hc := absurd hc (hNR r r')
  asid := h.asid
  irq := h.irq

end

section Unit0

variable {L : Type} {aag : PASA L}

/-- **`fl4InstallTcbCap` with a new cap keeps `Integrity ∧ PasRefined ∧ FinK`** (module docstring). -/
theorem fl4InstallTcbCap_fin (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    {target : ObjRef} {slot : CslotPtr} {n : Nat} {newCap : Cap} {src : CslotPtr} {σ : State Unit}
    (hp : PasRefined aag σ) (hk : FinK σ) (hown : aag.objAbs target = aag.subject)
    (hsrc : aag.objAbs src.1 = aag.subject) (hpol : ∀ σ' : State Unit, CapPolicyOk aag σ' target newCap)
    (hfb : FrameBound newCap)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (fl4InstallTcbCap target slot n (some (newCap, src)) σ).1) :
    FinPost aag FinK σ y.2 := by
  unfold fl4InstallTcbCap at hy
  rcases bindE_mem hy with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have F := fl4CapDelete_fin hr ha (finStable_qcap aag) hp hk (slot := (target, tcbCnodeIndex n)) hown h1
    by_cases hn : newCap = .nullCap
    · unfold NonDetE.unlessE at h2
      rw [if_pos hn] at h2
      have e : y = (Except.ok (), s') := h2
      subst e
      exact F
    · unfold NonDetE.unlessE at h2
      rw [if_neg hn] at h2
      obtain ⟨a2, s2, ha2, hy2⟩ := liftE_mem h2
      subst hy2
      obtain ⟨⟨live, t1⟩, hg1, g1⟩ := bind_mem ha2
      obtain ⟨hl1, e1⟩ := getCap_memC hg1
      have av1 := getCap_avail hg1
      simp only at e1 g1 av1
      subst e1
      unfold NonDet.when at g1
      by_cases c1 : fl4TcbSameObject newCap live
      · rw [if_pos c1] at g1
        obtain ⟨⟨live', t2⟩, hg2, g2⟩ := bind_mem g1
        obtain ⟨-, e2⟩ := getCap_memC hg2
        simp only at e2 g2
        subst e2
        unfold NonDet.when at g2
        by_cases c2 : fl4TcbSameObject (.threadCap target) live'
        · rw [if_pos c2] at g2
          have I := capInsert_step_pol F.2.1 hsrc hown hpol g2
          have K := FinK.ofCapInsert F.2.2 (KeyIn.of_same av1 c1 hfb) g2
          exact ⟨Integrity.trans F.1 I.1, I.2, K⟩
        · rw [if_neg c2] at g2
          have e' := (Prod.mk.inj (show (a2, s2) = _ from g2)).2
          show FinPost aag FinK σ s2
          rw [e']
          exact F
      · rw [if_neg c1] at g1
        have e' := (Prod.mk.inj (show (a2, s2) = _ from g1)).2
        show FinPost aag FinK σ s2
        rw [e']
        exact F
  · subst h2
    exact fl4CapDelete_fin hr ha (finStable_qcap aag) hp hk (slot := (target, tcbCnodeIndex n)) hown h1

/-- **c11 `TCBSetHighVSpace`**: `invokeSetHighVSpace` keeps `Integrity ∧ PasRefined` (and `FinK`). -/
theorem invokeSetHighVSpace_fin (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    (i : SetHighVSpaceInvocation) {σ : State Unit} (hp : PasRefined aag σ) (hk : FinK σ)
    (hown : aag.objAbs i.target = aag.subject) (hsrc : aag.objAbs i.srcSlot.1 = aag.subject)
    (hpol : ∀ σ' : State Unit, CapPolicyOk aag σ' i.target i.newCap) (hfb : FrameBound i.newCap)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (invokeSetHighVSpace i σ).1) :
    FinPost aag FinK σ y.2 :=
  fl4InstallTcbCap_fin hr ha hp hk hown hsrc hpol hfb hy

end Unit0

end Fl4ProofsA64.P4
