/-
P3 (line mmuAD, Stage 3 step 3.2): **`handle_recv` at a resumed or choose mid state at `VmEptState`**
(`VmEptState.handleRecvMidV`, VmEntryS3Recv's `handleRecvV` over `VMidF`): the endpoint cells of P3/VmRecvMidAsm, the
notification cells of P3/VmRecvMidDonV, the cap fault by P3/VmFaultMid. The pending-switch state is not here.
No named premise beyond `P0.ArchTotal` and the platform's `MIN_BUDGET`.
-/
import Fl4Proofs.P3.VmRecvMidAsm
import Fl4Proofs.P3.VmFaultMid
import Fl4Proofs.P3.VmEntryS3Recv
import Fl4Proofs.P3.VmRecvMid
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- **`handle_recv` at a resumed or choose mid state.** -/
theorem VmEptState.handleRecvMidV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hF : VMidF σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (blocking canReply : Bool)
    (hSender : ∀ e b sd g gr rc rc',
      (∃ x, σ.kheap e.bv = some (.endpoint x)) →
      ((rc = .Null ∧ rc' = .nullCap) ∨
        (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x))) →
      JHeld (L := L) Z.th s (.Endpoint e b sd true g gr) →
      (∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) →
      RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e b sd g gr blocking rc rc') :
    syscall.handle_recv st arI s a blocking canReply ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) blocking canReply σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hnq := hF.nq
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨htcb, xs, hks⟩ := B.xtop.curTcb hcur
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  have hxs := hI.1.toE.at_tcb hctT hks
  have hR := B.xtop.rel.2.1.1
  have hV := B.xtop.rel.2.1.2.1
  refine handle_recv_refinesH (VEAnyX (L := L) arI AR) (JHeld (L := L) Z.th s) s a σ
    blocking canReply ct hct hcur hks
    (by rw [← regIdx_cap]; exact hxs.regs _)
    (by rw [← regIdx_reply]; exact hxs.regs _)
    (fun cptr => lookup_cap_refines Z.th s σ hR hV ct htcb cptr)
    (fun cptr => WP.spec_mono (lookup_cap_held Z.th s σ hR hV ct htcb cptr) fun r hr c hc => ⟨?_, hr c hc⟩)
    ⟨?_, ?_, recv_bound_leaf hI.1 B.obj, ?_⟩
  · obtain ⟨y, hy, hcv⟩ := hr c hc
    obtain ⟨Tr, Cq, hJ⟩ := B.jpl
    cases c with
    | Endpoint p b x1 x2 x3 x4 =>
      obtain ⟨xe, hke, -⟩ := hI.1.ep p (B.hset.1 p ((hJ.typed _ hy).1 p b x1 x2 x3 x4 hcv))
      exact ⟨xe, hke⟩
    | Reply p g =>
      obtain ⟨xr, hkr, -⟩ := hI.1.reply p (B.hset.2.2 p ((hJ.typed _ hy).2.2 p g hcv))
      exact ⟨xr, hkr⟩
    | Notification p b w r =>
      obtain ⟨xn, hkn, -⟩ := hI.1.ntfn p (B.capN ⟨y, b, w, r, hy, hcv⟩).1
      exact ⟨xn, hkn⟩
    | _ => trivial
  · intro p b sd g gr rc rc' hEp hRc hHeld hReply
    by_cases hPoll : RecvIpcPollCase (L := L) ct blocking s σ p rc
    · exact J.recvIpcPollCaseVE hctT blocking p b sd g gr rc rc' hEp hRc hPoll
    · by_cases hAct : RecvIpcActCase (L := L) ct s σ rc
      · exact J.recvIpcActCaseMVE hAT hmb hF hsa hnq hctT hcur blocking p b sd g gr rc rc' hEp hRc hAct
      · exact J.recvEndpointReachedMV hAT hmb hctT hcur hF hsa hnq blocking p b sd g gr rc rc' hEp hRc hHeld hReply
          (hSender p b sd g gr rc rc' hEp hRc hHeld hReply)
  · rintro p b w rd ac hcr ⟨x, hk⟩ hh
    obtain ⟨n, hn, h⟩ := B.obj.ntfn _ x hk
    rw [Sched.bv_inj h] at hn
    rw [hcr.abs]
    refine J.recvNtfnMVE hAT hmb hctT hcur hF hsa hnq hn hk blocking (fun _ _ => ?_) b.bv (rightsOf w rd false false)
    obtain ⟨y, hy, hcv⟩ := hh
    have hHn : H p = some .ntfn := B.zH.2.2.2 p hn
    have hfit := B.kern.heap.fits p _ hHn
    simp only [P1.HKind.bits] at hfit
    exact B.cover_cap (P1.WritesIn.refl s _) hy (by rw [capAt_capV, hcv]) (fun h => by cases h)
      (ok_inj (phys_eq _).symm) rfl (range_ntfn p b w rd hfit) fun k hk' => by
        rw [hHn] at hk'; cases hk'
        exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
  · intro cptr lf lf' h
    exact WP.spec_mono (J.handleFaultMVE hAT hF hsa hct (f := .Cap cptr true lf)
      (f' := .capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) true lf')
      (FaultCorrG.cap ⟨cptr, true, lf, lf', rfl, by rw [ofBl_toBl64], h⟩))
      fun _ ⟨z, hz, _, hJ⟩ => ⟨z, hz, hJ⟩


end
end Fl4Proofs.P3
