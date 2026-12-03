/-
P3 (line mmuAD, Stage 3 Wave 2, Reply arm): **`RunTmoPV` for a timeout handler endpoint with receivers waiting**.

`VmEptState.runTmoRecvV` is P3/JAtZBTmoRecv's `JAtZB.runTmoRecvFoot` (the timeout fault sent to a waiting receiver, with the native
footprint) then `VmEptState.ofNat`; `runTmoP_recvV` is the native `runTmoP_recv` at `VmEptState`. With `runTmoP_idleV`
(P3/VmEntryS3ReplyTmo) it discharges `hRT` of `VmEptState.replyXferV` and `VmEptState.selectedReplyS3`.

Premises: `hAT`, `hmax`, `htu` [P]. New file.
-/
import Fl4Proofs.P3.JAtZBTmoRecv
import Fl4Proofs.P3.VmEntryS3ReplyTmo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
  {VX XX : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 16000000 in
/-- **`Running` or `Restart` of an `Inactive` thread, then `handle_timeout` sending its timeout fault to a receiver waiting on its
timeout handler's endpoint, at `VmEptState`** (`JAtZB.runTmoRecvFoot`, then `VmEptState.ofNat`). -/
theorem VmEptState.runTmoRecvV (hAT : P0.ArchTotal arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hcr : ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧ Fl4Spec.runnable xc.tcbState = true)
    (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) [VxE Z] {t : U64} (ht : t ∈ Z.T) (htD : t ∉ D)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hrs : x.tcbState = .inactive)
    (htc : t.bv ≠ σ.curThread) {sc : U64} (hsc : sc ∈ Z.C) (hxsc : x.tcbSchedContext = some sc.bv)
    {y : Fl4Spec.SchedContext} {n : Nat} (hky : σ.kheap sc.bv = some (.schedContext y n))
    (hya : Fl4Spec.scActive y = true)
    {p bd : Fl4Spec.Word} {r : Fl4Spec.CapRights} (hth : x.tcbTimeoutHandler = .endpointCap p bd r)
    (hcb : ∀ xe, σ.kheap p = some (.endpoint xe) → ¬ Endp.CanBlock false xe)
    (ts : Fl4Spec.ThreadState) (hrun : Fl4Spec.runnable ts = true) (hts : tsCode ts < 3) (v : U64)
    (hv : v.val = tsCode ts)
    (hB : sched.set_thread_state st s t v ⦃ s' => P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H
      (P1.Heap.frame H) (P1.Heap.replies H) (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s' ∧
      P1.Foot st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s' ⦄) :
    sched.set_thread_state st s t v ⦃ s6 =>
      XTopAt (L := L) AR Z s6 a (stsAct (updK σ t.bv (.tcb { x with tcbState := ts })) t.bv) ∧
      IRel st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c s6
        (stsAct (updK σ t.bv (.tcb { x with tcbState := ts })) t.bv) ∧
      ∀ b : U64, faults.handle_timeout st arI s6 a t (error.Fault.Timeout b) ⦃ res => ∃ z ∈
        (Fl4Spec.handleTimeout (Z := Unit) t.bv (.timeout b.bv)
          (stsAct (updK σ t.bv (.tcb { x with tcbState := ts })) t.bv)).1,
        VEAnyX (L := L) arI AR res.1 res.2 z.2 ⦄ ⦄ := by
  refine WP.spec_mono (JAtZB.runTmoRecvFoot hAT hmax htu hcr J.1.1 ht htD hk hrs htc hsc hxsc hky hya hth hcb ts hrun hts
    v hv hB) ?_
  rintro s6 ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun b => WP.spec_mono (h3 b) ?_⟩
  rintro res ⟨z, hz, V, Lst', B', F⟩
  exact ⟨z, hz, (J.ofNat B' F).anyX arI⟩

variable (arI) in
/-- **`RunTmoPV` for a timeout handler endpoint with receivers waiting** (the native `runTmoP_recv`). -/
theorem runTmoP_recvV (Z0 : XSets) (hAT : P0.ArchTotal arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    RunTmoPV (L := L) arI VX XX XL AR Z0 (fun xe => ¬ Endp.CanBlock false xe) :=
  fun _ _ _ _ _ _ _ a _ hth J _ hcr _ ht htD _ hk hrs htc _ hsc hxsc _ _ hky hya _ _ _ hthd hcb ts hrun hts v hv hB =>
    J.runTmoRecvV hAT hmax (htu a) hcr ht htD hk hrs htc hsc hxsc hky hya hthd hcb ts hrun hts v hv hB

end

end

end Fl4Proofs.P3
