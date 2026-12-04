/-
P3 (line mmuAD, Stage 3 Wave 2, Reply arm): **`reply_remove` and the sporadic unblock check at `VmEptState`**.

* `VmEptState.replyRemoveV`: P3/XTopJointRemove's `JAtZB.replyRemoveJD` then `VmEptState.ofNat` (its `NatFoot`).
* `VmEptState.replyUnblockV`: P3/XTopJointUnblock's `JAtZ.replyUnblockJ` at `VmEptState`; the unblock step is
  `JAtZB.unblockRJ` + `VmEptState.ofNat` (as `JAtZB.sendUnblockJ`).

Premises: `P0.ArchTotal` [P] for `reply_remove`. No other. New file.
-/
import Fl4Proofs.P3.VmEntryS3XferAll
import Fl4Proofs.P3.XTopJointRemove
import Fl4Proofs.P3.XTopJointUnblock
import Fl4Proofs.P3.XTopJointSendRecv
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- **`reply_remove` at `VmEptState`** (module docstring). -/
theorem VmEptState.replyRemoveV (hT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {r t : U64} {x : Fl4Spec.Tcb} (hr : r ∈ Z.R) (ht : t ∈ Z.T) (hk : σ.kheap t.bv = some (.tcb x))
    (hst : x.tcbState = .blockedOnReply r.bv) :
    ipc.reply_remove st arI s a r t ⦃ res => res.2 = a ∧ ∃ σ' V' Ac' Lst',
      Fl4Spec.replyRemove (Z := Unit) t.bv r.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D res.1 res.2 σ' ∧
      (∃ x', σ'.kheap t.bv = some (.tcb x') ∧ x'.tcbState = .inactive) ∧
      (∀ q y n, σ'.kheap q = some (.schedContext y n) → y.scTcb = some t.bv → Fl4Spec.scActive y = true) ⦄ := by
  refine WP.spec_mono (J.1.1.replyRemoveJD hT hr ht hk hst) ?_
  rintro res ⟨ha, σ', V', Ac', Lst', D', hrm, B', F, -, -, hD, hin, hact⟩
  subst hD
  exact ⟨ha, σ', V', Ac', Lst', hrm, J.ofNat B' F, hin, hact⟩

set_option maxHeartbeats 8000000 in
/-- **The reply's sporadic unblock check at `VmEptState`** (`JAtZ.replyUnblockJ`, XTopJointUnblock). -/
theorem VmEptState.replyUnblockV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64}
    (ht : t ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hrs : x.tcbState = .inactive)
    {X' : Type} (k : S → Result X') (P : X' → Prop)
    (hc : ∀ (s' : S) (σ' : Fl4Spec.State Unit) (Lst' : U64 → List U64),
      (Fl4Spec.getTcbObjRef (Z := Unit) Fl4Spec.Tcb.tcbSchedContext t.bv >>=
        Fl4Spec.ifSporadicCurScTestRefillUnblockCheck) σ = ({((), σ')}, False) →
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D s' a σ' →
      (∀ q xq, σ.kheap q = some (.tcb xq) → σ'.kheap q = some (.tcb xq)) → σ'.curThread = σ.curThread →
      (∀ q y n, σ'.kheap q = some (.schedContext y n) → ∃ y0, σ.kheap q = some (.schedContext y0 n) ∧
        y.scRefillMax = y0.scRefillMax ∧ y.scTcb = y0.scTcb) →
      k s' ⦃ P ⦄) :
    (do
      let i2 ← obj.Tcb.sc st t s
      let b1 ← sporadic.sc_sporadic st s i2
      let s2 ←
        if b1
        then
          do
          let i3 ← obj.Sc.cpu st i2 s
          let i4 ← obj.node_get st s i3 layout.node.CUR_SC
          if i2 != i4
          then sporadic.unblock_check st s i2
          else ok s
        else ok s
      k s2) ⦃ P ⦄ := by
  have B := J.1.1
  have hS := B.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc0, hs⟩ := hS.lists
  obtain ⟨xt, hkt, -, -, hsct, -⟩ := hs.tcb t ht
  rw [hk] at hkt; cases hkt
  have hspec0 : (Fl4Spec.getTcbObjRef (Z := Unit) Fl4Spec.Tcb.tcbSchedContext t.bv >>=
      Fl4Spec.ifSporadicCurScTestRefillUnblockCheck) σ = (Fl4Spec.ifSporadicCurScTestRefillUnblockCheck (Z := Unit)
      (optRef (L.mem s (scA t)))) σ := by
    unfold Fl4Spec.getTcbObjRef
    rw [nd_bind_one (threadGet_eq _ hk), hsct]
  have skip : (Fl4Spec.ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (optRef (L.mem s (scA t)))) σ =
      ({((), σ)}, False) → k s ⦃ P ⦄ := fun h =>
    hc s σ Lst (by rw [hspec0, h]) J (fun _ _ h => h) rfl (fun _ y _ h => ⟨y, h, rfl, rfl⟩)
  step with Fl4Proofs.P1.obj.Tcb.sc.spec as ⟨i2, hi2⟩
  step with sporadic.sc_sporadic.spec' as ⟨b, b_post⟩
  subst hi2
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have hb : b = false := by rw [b_post]; simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact skip (by rw [h0, optRef_zero]; rfl)
  have hscC := hs.scMem t ht h0
  obtain ⟨y, n, hky, hy⟩ := hs.scs _ hscC
  have hsp : (y.scSporadic = true) ↔ L.mem s (scW (L.mem s (scA t)) 64#u64) ≠ 0#u64 := by
    rw [hy.sporadic]; simp
  have hif : ∀ (P : Prop) [Decidable P] (Q : Prop) [Decidable Q],
      Fl4Spec.ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (optRef (L.mem s (scA t))) σ =
        (if y.scSporadic = true ∧ (L.mem s (scA t)).bv ≠ σ.curSc then
          Fl4Spec.refillUnblockCheck (L.mem s (scA t)).bv σ else ({((), σ)}, False)) := by
    intro _ _ _ _
    rw [Notif.optRef_ne h0]
    unfold Fl4Spec.ifSporadicCurScTestRefillUnblockCheck Fl4Spec.ifCondRefillUnblockCheck
    simp only [Fl4Spec.NonDet.maybeM]
    rw [nd_bind_one (getSchedContext_eq hky), nd_gets_bind, nd_pure_bind']
    simp only [Fl4Spec.NonDet.when]
    by_cases e : y.scSporadic = true ∧ (L.mem s (scA t)).bv ≠ σ.curSc
    · simp only [e, ne_eq, not_false_eq_true, forall_const, and_self, ↓reduceIte, Option.some.injEq,
        Bool.false_eq_true, IsEmpty.forall_iff]
    · simp only [ne_eq, forall_const, ↓reduceIte, Option.some.injEq]
      rw [ite_f (c := y.scSporadic = true ∧ ¬ (L.mem s (scA t)).bv = σ.curSc) (by simpa only [ne_eq] using e),
        ite_f (c := y.scSporadic = true ∧ ¬ (L.mem s (scA t)).bv = σ.curSc) (by simpa only [ne_eq] using e)]
      rfl
  have hif' := hif True True
  by_cases hsp' : L.mem s (scW (L.mem s (scA t)) 64#u64) ≠ 0#u64
  swap
  · have hb : b = false := by rw [b_post]; simp [h0]; simpa using hsp'
    simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact skip (by rw [hif', ite_f (fun h => hsp' (hsp.1 h.1))])
  have hb : b = true := by rw [b_post]; simp [h0, hsp']
  simp only [hb, ↓reduceIte]
  step with obj.Sc.cpu.spec as ⟨cpu, hcpu⟩
  have hcpu' : cpu = Z.c := by rw [hcpu, Fl4Proofs.P3.Sched.scCoreA_eq]; exact hS.core _ hscC
  step with obj.node_get.spec as ⟨i4, hi4⟩
  rw [hcpu'] at hi4
  by_cases e : L.mem s (scA t) = nodeW st s Z.c layout.node.CUR_SC
  · have : (L.mem s (scA t) != i4) = false := by rw [hi4]; simpa [nodeW] using e
    simp only [this, Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact skip (by rw [hif', ite_f]; rw [e, ← hs.curSc]; simp)
  · have : (L.mem s (scA t) != i4) = true := by rw [hi4]; simpa [nodeW] using e
    simp only [this, ↓reduceIte]
    have hpc : (L.mem s (scA t)).bv ≠ σ.curSc := by rw [hs.curSc]; exact bv_ne e
    have hxsc : x.tcbSchedContext = some (L.mem s (scA t)).bv := by
      rw [hsct, Notif.optRef_ne h0]
    have hya : Fl4Spec.scActive y = true := hy.active_of_rmax (hy.spor hsp')
    have hnr : t.bv ∉ σ.releaseQueue := Ipc.not_released_of B.inv hk (by rw [hrs]; rfl)
    refine WP.spec_bind (B.unblockRJ ht hk hnr hscC hxsc hpc hky hya) ?_
    rintro s' ⟨σ', he, hkp, hct, hid, hrl, ⟨z, hkz, hzm, hzt⟩, -, hK0, hwT, Lst', B'⟩
    have J' := J.ofNat (V' := Z.vs) (by simpa using B')
      (NatFoot.ofT B.xtop hwT (fun b hb => B.tfoot_nh hb) (natK_tk hK0))
    refine hc s' σ' Lst' ?_ (by simpa using J') (fun q xq hq => ?_) hct (fun q y' n' hq => ?_)
    · rw [hspec0, hif', ite_t ⟨hsp.2 hsp', hpc⟩, he]
    · by_cases eq : q = (L.mem s (scA t)).bv
      · rw [eq, hky] at hq; cases hq
      · rw [hkp q eq]; exact hq
    · by_cases eq : q = (L.mem s (scA t)).bv
      · subst eq
        rw [hkz] at hq; cases hq
        exact ⟨y, hky, hzm, hzt⟩
      · rw [hkp q eq] at hq; exact ⟨y', hq, rfl, rfl⟩

end
end Fl4Proofs.P3
