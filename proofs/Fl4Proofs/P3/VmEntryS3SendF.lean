/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **the send to a waiting receiver at `VmEptState`**.

* **`VmEptState.sendFootV`**: `SendFootPost` (P3/VmEntryS3Xfer: the transfer's base step, the `JAtZB` there and at the end, the
  native footprint from the base) gives `VEAnyX`: the record at the base by `VmEptState.xferBaseV` (the cap insert's
  `ofCn`), then `VmEptState.ofNat` across the post-base native phases.
* **`VmEptState.sendWaitingFootV`**: `endpoint.send_ipc` to a waiting receiver at the restarted state, the five native
  cases (`jSendRest_ofF`, P3/P3JSendStF).
* **`VmEptState.selectedEndpointS3F`**: `selectedEndpointS3` without `hWait` (`SelectedSendWaitingVE`).

Premises: `P0.ArchTotal` [P]; the current thread's `tcbFault = none` (`hnf`, the projection of the carried dispatch
invariant `SInvB`, as every native send). No other premise. New file.
-/
import Fl4Proofs.P3.P3JSendStF
import Fl4Proofs.P3.VmEntryS3Send
import Fl4Proofs.P3.VmEntryS3Xfer
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- **`SendFootPost` gives the record** (module docstring). -/
theorem VmEptState.sendFootV [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {r : S × A}
    {σ' : Fl4Spec.State Unit} (h : SendFootPost (L := L) arI AR Z H Cs Ac Lst D s a σ r σ') :
    VEAnyX (L := L) arI AR r.1 r.2 σ' := by
  obtain ⟨y, σy, G', hB, hcn, Jy, V2, Ac2, Lst2, D2, J', F⟩ := h
  exact ((J.xferBaseV Jy hB hcn).ofNat (V' := V2) J' F).anyX arI

set_option maxHeartbeats 16000000 in
/-- **A send to a waiting receiver at the restarted state** (module docstring). -/
theorem VmEptState.sendWaitingFootV [VxE Z] (hAT : P0.ArchTotal arI)
    (J1 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {ct ep : U64} (ht : ct ∈ Z.T) (he : ep ∈ Z.E)
    (hcur : σ.curThread = ct.bv) {xt : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb xt))
    (hrs : xt.tcbState = .restart) (hft : xt.tcbFault = none) (hres : σ.schedulerAction = .resumeCurThread)
    (hti : σ.curThread ≠ σ.idleThread) (hnq : ∀ dm q, ct.bv ∉ σ.readyQueues dm q)
    {x : Fl4Spec.Endpoint} (hke : σ.kheap ep.bv = some (.endpoint x)) (hcb : ¬ Endp.CanBlock false x)
    (blk call : Bool) (badge : U64) (g gr don : Bool) :
    endpoint.send_ipc st arI s a blk call badge g gr don ct ep ⦃ r =>
      ∃ z ∈ (Fl4Spec.sendIpc (Z := Unit) blk call badge.bv g gr don ct.bv ep.bv σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  refine WP.spec_mono (jSendRest_ofF hAT J1.1.1 ht he hk hrs hft hcur hres hti hnq blk call badge g gr don
    x hke hcb) ?_
  rintro r ⟨z, hz, hF⟩
  exact ⟨z, hz, J1.sendFootV hF⟩

set_option maxHeartbeats 16000000 in
/-- Invoke the selected Endpoint (`VmEptState.selectedEndpointS3` with the waiting transfer proved: `hWait` is gone, replaced
by the platform record `hAT` and the carried no-fault fact of the current thread `hnf` (`SInvB`'s `sinvB_disp` projection)). -/
theorem VmEptState.selectedEndpointS3F [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ dm prio, σ.curThread ∉ σ.readyQueues dm prio)
    {ct cptr len buf lbl ep badge : U64} {send recv g gr : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Endpoint ep badge send recv g gr) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don fp : Bool)
    (hAT : P0.ArchTotal arI)
    (hnf : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl)
      (.Endpoint ep badge send recv g gr) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Endpoint ep badge send recv g gr) exs buffer) s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases send
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    exact run_liftME_err (specDec_endpoint fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl ep badge false recv g gr exs buffer σ)
  simp only [↓reduceIte]
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst, J1, eσ1, hslots, _, hni1⟩ := J.restartK hni
  have hct : ct = L.curW s := eq_of_ok_eq (q.current.symm.trans (cur_thread_eq s))
  rw [← hct] at hcur hk hs1 eσ1
  rw [hs1, bind_ok]
  have B := J.1.1
  have B1 := J1.1.1
  have ht : ct ∈ Z.T := B.thT ct (B.xtop.curTcb hcur).1
  have he := B.slotE q.absSlot q.capAt
  have hcur1 : σ1.curThread = ct.bv := by
    rw [eσ1]; unfold Notif.stsAct; split <;> exact hcur
  have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
    rw [eσ1, stsAct_kheap]
    simp [Notif.updK]
  have hrq1 : σ1.readyQueues = σ.readyQueues := by
    rw [eσ1]; unfold Notif.stsAct; split <;> rfl
  have hnq1 : ∀ dm prio, ct.bv ∉ σ1.readyQueues dm prio := by
    rw [hrq1, ← hcur]
    exact hnq
  have hI := B1.xtop.irelK B1.ks B1.buf
  obtain ⟨xe, hke, -⟩ := hI.1.ep ep he
  have hsend : endpoint.send_ipc st arI s1 a blk call badge g gr don ct ep ⦃ out =>
      ∃ z ∈ (Fl4Spec.sendIpc (Z := Unit) blk call badge.bv g gr don ct.bv ep.bv σ1).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
    by_cases hcb : Endp.CanBlock false xe
    · cases blk
      · refine WP.spec_mono (send_ipc_noblock (ar := arI) s1 a σ1 hI.1.toE he hke hcb call badge g gr don ct) ?_
        rintro r ⟨rfl, h2⟩
        exact ⟨((), σ1), by rw [h2]; exact Set.mem_singleton _, J1.anyX arI⟩
      · have hc1 : capAt (L.mem s1) (cslotAddr sl) = ok (.Endpoint ep badge true recv g gr) := by
          rw [hslots.capAt q.absSlot.isSlot]
          exact q.capAt
        have hHe : H ep = some .ep := B1.zH.2.1 ep he
        have hfit := B1.kern.heap.fits ep _ hHe
        simp only [P1.HKind.bits] at hfit
        have hcov := B1.cover_cap (P1.WritesIn.refl s1 _) q.absSlot.isSlot hc1
          (fun h => by cases h) (ok_inj (phys_eq _).symm) rfl (range_ep ep badge true recv g gr hfit)
          fun k hk => by
            rw [hHe] at hk; cases hk
            exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
        refine WP.spec_mono (B1.sendBlockFoot ht hk1 rfl hcur1 hni1.2 hni1.1 hnq1 he hke hcb hcov call badge g gr don) ?_
        rintro out ⟨-, σ2, hs, B2, F⟩
        exact ⟨((), σ2), by rw [hs]; exact Set.mem_singleton _, (J1.ofNat (V' := Z.vs) B2 F).anyX arI⟩
    · cases xe with
      | idleEP => exact False.elim (hcb trivial)
      | sendEP xs => exact False.elim (hcb rfl)
      | recvEP xs =>
          exact J1.sendWaitingFootV hAT ht he hcur1 hk1 rfl (hnf x (by rw [hcur]; exact hk)) hni1.2 hni1.1 hnq1 hke
            hcb blk call badge g gr don
  refine WP.spec_bind hsend ?_
  rintro ⟨s2, a2⟩ ⟨z, hz, J2⟩
  apply (WP.spec_ok _).2
  refine Or.inr ⟨.base (.invokeEndpoint ep.bv badge.bv g gr), ?_, σ1, hst,
    (.ok [], z.2), ?_, Or.inl ⟨rfl, rfl, J2⟩⟩
  · exact (DecOut.of_eq
      (specDec_endpoint fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl ep badge true recv g gr exs buffer σ)).liftME
  · rw [← hcur1] at hz
    exact mem_perform_endpoint hz


end

end Fl4Proofs.P3
