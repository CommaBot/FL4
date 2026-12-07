/-
P4 (DESIGN.md §9), S2c, AArch64: **c3 at S2f's `FinK'`** (`FinK ∧ BlkQ`, `P4/AcFinBlkFin`): the TCB-slot install keeps
`FinK'`, and `threadControlSched` closes its `hInst` / `hKt` sockets from it.

* `KBb.capInsert`: `capInsert` keeps thread states and queue members (`BR`), so `BlkQ`.
* `fl4InstallTcbCap_fin'`: the delete (`fl4CapDelete_fin` at `FinK'`, `finStable_k'`) then the insert, at `FinK'`.
* `fl4InvokeTcb_sched_fin'`: `threadControlSched` from `FinK'` at the entry; `BlkAt` of the target at the tail comes from
  the post-delete `BlkQ` (`hInst` discharged), the tail keeps `FinK` (`schedTail_K`, `hKt` closed).
Premises (named, as `AcTcbThread`): `hmq`; `FinRest aag FinK'` / `ArchFinOk aag FinK'` (the finaliser arms at `FinK'`,
`P4/AcFinArmsK`); the target and the source slot are the subject's; `InstOk` per cap.
-/
import Fl4ProofsA64.P4.AcTcbPrioK
import Fl4ProofsA64.P4.AcFinArmsK

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem KBb.capInsert (newCap : Cap) (src dest : CslotPtr) : KBb (capInsert newCap src dest : SMonad Unit Unit) := by
  unfold Fl4SpecA64.capInsert Fl4SpecA64.setUntypedCapAsFull Fl4SpecA64.updateCdt
  refine KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.bind (KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.bind (KB.toB (KB.assert _)) fun _ =>
    KBb.bind (by split <;> first | exact KBb.setCap _ _ | exact KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KBb.setCap _ _) fun _ => KBb.bind (KB.toB (KB.gets _)) fun _ => KBb.bind (KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KB.toB (KB.gets _)) fun _ => KBb.bind (KB.toB (KB.gets _)) fun _ =>
    KBb.bind (KBb.bind (KB.toB (KB.gets _)) fun _ => KB.toB (KB.setCdt _)) fun _ =>
    KBb.bind (KB.toB (KB.ofKH (KH.doExtendedOp _))) fun _ => KB.toB (KB.setOriginal _ _)

theorem BlkAt.of_blkQ {σ : State Unit} (h : BlkQ σ) (t : ObjRef) : BlkAt σ t := ⟨h.ep t, h.ntfn t⟩

/-- **`fl4InstallTcbCap` with a new cap keeps `FinPost` at `FinK'`.** -/
theorem fl4InstallTcbCap_fin' (hr : FinRest aag FinK') (ha : ArchFinOk aag FinK')
    {target : ObjRef} {slot : CslotPtr} {n : Nat} {newCap : Cap} {src : CslotPtr} {σ : State Unit}
    (hp : PasRefined aag σ) (hk : FinK' σ) (hown : aag.objAbs target = aag.subject)
    (hsrc : aag.objAbs src.1 = aag.subject) (hpol : ∀ σ' : State Unit, CapPolicyOk aag σ' target newCap)
    (hfb : FrameBound newCap)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (fl4InstallTcbCap target slot n (some (newCap, src)) σ).1) :
    FinPost aag FinK' σ y.2 := by
  unfold fl4InstallTcbCap at hy
  rcases bindE_mem hy with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have F := fl4CapDelete_fin hr ha (finStable_k' aag) hp hk (slot := (target, tcbCnodeIndex n)) hown h1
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
          have K := FinK.ofCapInsert F.2.2.k (KeyIn.of_same av1 c1 hfb) g2
          have B := F.2.2.blk.of_BR (KBb.capInsert _ _ _ _ _ g2)
          exact ⟨Integrity.trans F.1 I.1, I.2, ⟨K, B⟩⟩
        · rw [if_neg c2] at g2
          have e' := (Prod.mk.inj (show (a2, s2) = _ from g2)).2
          show FinPost aag FinK' σ s2
          rw [e']
          exact F
      · rw [if_neg c1] at g1
        have e' := (Prod.mk.inj (show (a2, s2) = _ from g1)).2
        show FinPost aag FinK' σ s2
        rw [e']
        exact F
  · subst h2
    exact fl4CapDelete_fin hr ha (finStable_k' aag) hp hk (slot := (target, tcbCnodeIndex n)) hown h1

theorem fl4InstallTcbCap_fpe' (hr : FinRest aag FinK') (ha : ArchFinOk aag FinK') {target : ObjRef} {slot : CslotPtr}
    {n : Nat} {o : Option (Cap × CslotPtr)} (hown : aag.objAbs target = aag.subject) (hI : InstOk aag target o) :
    ∀ σ, PasRefined aag σ → FinK' σ → ∀ y ∈ (fl4InstallTcbCap target slot n o σ).1, FinPost aag FinK' σ y.2 := by
  intro σ hp hk y hy
  cases o with
  | none =>
    unfold fl4InstallTcbCap at hy
    have := returnOkE_mem hy
    subst this
    exact ⟨Integrity.refl _ _, hp, hk⟩
  | some p =>
    obtain ⟨nc, src⟩ := p
    obtain ⟨hs, hpol, hfb⟩ := hI nc src rfl
    exact fl4InstallTcbCap_fin' hr ha hp hk hown hs hpol hfb hy

/-- **`threadControlSched` keeps `Integrity ∧ PasRefined ∧ FinK`** from `FinK'` at the entry: `hInst` and `hKt` both closed
by `BlkQ` (`BlkAt.of_blkQ` of the post-delete state, `schedTail_K`). -/
theorem fl4InvokeTcb_sched_fin' (hmq : aag.mayEditReadyQueues) (hr : FinRest aag FinK') (ha : ArchFinOk aag FinK')
    {target : ObjRef} {slot : CslotPtr} {fh : Option (Cap × CslotPtr)} {α β : Type}
    {mcp : Option (Priority × α)} {priority : Option (Priority × β)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hfh : InstOk aag target fh)
    (hsc : ∀ p, sc = some (some p) → aag.objAbs p = aag.subject)
    (hScOwn : ∀ σ : State Unit, PasRefined aag σ → ∀ x s, σ.kheap target = some (.tcb x) →
      x.tcbSchedContext = some s → aag.objAbs s = aag.subject)
    (σ : State Unit) (hp : PasRefined aag σ) (hk : FinK' σ) :
    ∀ y ∈ ((do
      fl4InstallTcbCap target slot 3 fh
      NonDetE.liftE <| schedTail target mcp priority sc
      NonDetE.returnOk [] : PMonad Unit (List Data)) σ).1, FinPost aag FinK σ y.2 := by
  intro y hy
  rcases bindE_mem hy with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have F := fl4InstallTcbCap_fpe' hr ha hown hfh σ hp hk _ h1
    rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e2, s2, h3, h4⟩
    · obtain ⟨a3, s3, h5, e5⟩ := liftE_mem h3
      have e5' : s2 = s3 := (Prod.mk.inj e5).2
      subst e5'
      have P := schedTail_piv hmq hown mcp priority sc hsc hScOwn s' F.2.1 (a3, s2) h5
      have K := schedTail_K F.2.2.k (BlkAt.of_blkQ F.2.2.blk target) h5
      have e4 := returnOkE_mem h4
      subst e4
      exact ⟨Integrity.trans F.1 P.1, P.2, K⟩
    · obtain ⟨a3, s3, h5, e5⟩ := liftE_mem h3
      cases (Prod.mk.inj e5).1
  · subst h2
    have F := fl4InstallTcbCap_fpe' hr ha hown hfh σ hp hk _ h1
    exact ⟨F.1, F.2.1, F.2.2.k⟩

end

end Fl4ProofsA64.P4
