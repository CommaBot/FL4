/-
P3 (line mmuAD, Stage 3 step 3.2 order step 2): **the blocking notification receive at a `VMidF` mid state, VEAnyX cells** at
`VmEptState`: `recvSigBlockMVE` (block without return; resumed, choose with `CurInv`, choose with an SC-less thread) and
`recvSigReturnMVE` (block with the bound SC returned; resumed or choose with `CurInv`). Both over `JAtZB.recvSigBlockMB` /
`recvSigBlockPreMB` (P3/VmRecvMidSig) with the entry facts from `VMidF` (`canBlockMidB`). The pending-switch cells need the R layer.
`recvNtfnMVE` (dispatching the notification arm) is in P3/VmRecvMidDonV. No named premise.
-/
import Fl4Proofs.P3.VmRecvMidSig
import Fl4Proofs.P3.VmEntryS3Recv
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The current thread of a `VMidF` state at resume or choose either has `CurInv` or no SC. -/
theorem VMidF.inv_or_noSc {σ : Fl4Spec.State Unit} (hF : VMidF σ)
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread)
    {xt : Fl4Spec.Tcb} (hk' : σ.kheap σ.curThread = some (.tcb xt)) :
    CurInv σ ∨ xt.tcbSchedContext = none := by
  rcases hsa with h | h
  · exact Or.inl (J.curInv (by rw [h]; intro e; cases e))
  · rcases hF.cho h with hC | h0
    · exact Or.inl hC
    · exact Or.inr (h0 xt hk')

set_option maxHeartbeats 8000000 in
/-- **The blocking notification receive without an SC return** at a resumed or choose mid state. -/
theorem VmEptState.recvSigBlockMVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hnr : ∀ xt, σ.kheap t.bv = some (.tcb xt) → ¬ (x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none))
    (hcov : (∀ k, Z.th n = some k → Covered (L.mem s) Z.G n.val (n.val + max (objSize k) 1)) ∧
      (∀ k, H n = some k → Covered (L.mem s) Z.G n.val (n.val + 2 ^ k.bits)))
    (cb : Fl4Spec.Badge) (rt : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n true ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb rt) true σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [hcur]; exact hkt
  have hr := hF.run xt hk'
  have hcb := B.canBlockMidB ht hcur hkt hF
  obtain ⟨hnrel, hscA⟩ : t.bv ∉ σ.releaseQueue ∧
      (∀ p y n, σ.kheap p = some (.schedContext y n) → y.scTcb = some t.bv → Fl4Spec.scActive y = true) := by
    rcases hF.inv_or_noSc B hsa hk' with hC | h0
    · exact ⟨by rw [← hcur]; exact hC.notRel, B.blockScA hcur hC hF.ni hkt⟩
    · exact ⟨by rw [← hcur]; exact B.inv.notRel_of_noSc hk' h0, B.blockScA_noSc hkt h0⟩
  exact WP.spec_mono (B.recvSigBlockMB hAT ht hcur hkt hr hnrel hsa hscA hcb hnq hn hk hna (hnr xt hkt) hcov cb rt)
    fun _ ⟨z, hz, B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩

set_option maxHeartbeats 8000000 in
/-- **The blocking notification receive with the bound SC returned** at a resumed or choose mid state with `CurInv`. -/
theorem VmEptState.recvSigReturnMVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ) (hC : CurInv σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (hsc : x.ntfnSc = some σ.curSc)
    (hcov : (∀ k, Z.th n = some k → Covered (L.mem s) Z.G n.val (n.val + max (objSize k) 1)) ∧
      (∀ k, H n = some k → Covered (L.mem s) Z.G n.val (n.val + 2 ^ k.bits)))
    (cb : Fl4Spec.Badge) (rt : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n true ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb rt) true σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [hcur]; exact hkt
  have hr := hF.run xt hk'
  obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
  rw [hcur, hkt] at hkc
  cases hkc
  obtain ⟨i, hiC, hib⟩ := B.nsc n hn x σ.curSc hk hsc
  have hx := hI.1.toN.at_ntfn hn hk
  have hst : stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING := by
    have h := hx.obj
    cases he : x.ntfnObj with
    | idleNtfn => exact Or.inl (stOf_idle (T := Z.T) (he ▸ h) rfl)
    | waitingNtfn q => exact Or.inr (stOf_waiting (T := Z.T) (he ▸ h) rfl)
    | activeNtfn b => exact absurd he (hna b)
  have hcb := B.canBlockMidB ht hcur hkt hF
  refine receive_signal_split hst
    (B.recvSigBlockPreMB hkt ht hcur hr hF.ni (by rw [← hcur]; exact hC.notRel) hsa
      (B.blockScA hcur hC hF.ni hkt) hcb hnq hn hk hna hcov cb rt) ?_
  rintro s4 ⟨σ3, hspec, hnrw, hkt3, ⟨q, hkn3⟩, hact3, -, hid3, B3, F3⟩
  refine WP.spec_mono (B3.maybeReturnB ht hn hiC hkt3 hkn3 (by rw [hib]; exact hscc) (by rw [hib]; exact hsc)
    (by rfl) hnrw (fun u hu => by rw [hact3] at hu; cases hu) (by rw [hid3, ← hcur]; exact hF.ni)) ?_
  rintro s5 ⟨σ5, he5, Ac', Lst', B5, F5⟩
  exact ⟨((), σ5), by rw [hspec, he5]; exact Set.mem_singleton _,
    (J.ofNat (V' := Z.vs) B5 (B.natTrans F3 ⟨F5.ss, F5.fw, F5.fk⟩)).anyX arI⟩

end

end

end Fl4Proofs.P3
