/-
P3 (line mmuAD, Stage 3 step 3.2): **P1's `CanBlock` of the current thread under `CurInv` at `JAtZB`**, the form
the receive leaves use at a resumed entry and at a mid state (`curScAcB`, native `JAtZ.curScAc`; `canBlockInvB`).
-/
import Fl4Proofs.P3.VmHandle
import Fl4Proofs.P3.XTopJointRecvMid
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- **The current SC is active and in the current thread's SC word** under `CurInv` (native `JAtZ.curScAc`). -/
theorem JAtZB.curScAcB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hC : CurInv σ)
    (hni : σ.curThread ≠ σ.idleThread) :
    L.mem s (P1.scA (L.curW s)) = L.cscW s ∧ L.cscW s ∈ Ac := by
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨hscC, hsc0, htw, hts, hact, hnr, hnb⟩ := CurInv.facts hS J.inv hC
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have ecur : L.curW s = Sched.nodeW st s Z.c layout.node.CUR_THREAD := by
    show L.mem s (L.nodeAt s (L.cpu s) _) = _; rw [hc.cur]; rfl
  have ecsc : L.cscW s = Sched.nodeW st s Z.c layout.node.CUR_SC := by
    show L.mem s (L.nodeAt s (L.cpu s) _) = _; rw [hc.cur]; rfl
  obtain ⟨xt, hkt, hxs, -⟩ := hC.tcb
  have hcsI : σ.curSc ≠ σ.idleSc := by
    intro e
    obtain ⟨y, n, hky, hyt⟩ := J.inv.back _ xt _ hkt hxs
    obtain ⟨xi, hki, hxi, -, -⟩ := J.act.2
    rw [← e] at hxi
    obtain ⟨y', n', hky', hyt'⟩ := J.inv.back _ xi _ hki hxi
    rw [hky] at hky'; cases hky'
    exact hni (Option.some.inj (hyt.symm.trans hyt'))
  have hpc : (Sched.nodeW st s Z.c layout.node.CUR_SC).bv = σ.curSc := hs.curSc.symm
  obtain ⟨x, n, hk, hx⟩ := hs.scs _ hscC
  have hxa : Fl4Spec.scActive x = true := hact (by rw [hpc]; exact hcsI) x n hk
  have hscS : Sched.nodeW st s Z.c layout.node.CUR_SC ∈ P1.Heap.scs H := ⟨_, (hJ.sc _ x n hsc0 hk).2⟩
  refine ⟨by rw [ecur, ecsc, hts], ?_⟩
  rw [ecsc]; exact (J.blk.2.2.2.1.act _ hscS).2 (fun e => hx.rmax_ne hxa (by rw [e]; rfl))

set_option maxHeartbeats 8000000 in
/-- **P1's `CanBlock` of the current thread under `CurInv`**, at a resumed entry or a mid state: the thread
runnable, not queued, not the idle thread and not the pending switch target. -/
theorem JAtZB.canBlockInvB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {ct : U64} (ht : ct ∈ Z.T)
    (hcur : σ.curThread = ct.bv) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x)) (hC : CurInv σ)
    (hni : σ.curThread ≠ σ.idleThread) (hrn : Fl4Spec.runnable x.tcbState = true)
    (hnq' : ∀ d p, ct.bv ∉ σ.readyQueues d p) (hsw : ∀ v, σ.schedulerAction = .switchThread v → v ≠ ct.bv) :
    P1.CanBlock st (P1.Heap.tcbs H) Ac s ct := by
  have hnr : ct.bv ∉ σ.releaseQueue := by rw [← hcur]; exact hC.notRel
  have hS := J.xtop.fin.1.1.1
  have hI := J.xtop.irelK J.ks J.buf
  obtain ⟨Q, R, hcq, hs⟩ := hS.lists
  have htH : ct ∈ P1.Heap.tcbs H := J.zH.1 ct ht
  obtain ⟨bq, br⟩ := J.curBits ht hnq' hnr
  obtain ⟨hna, -⟩ := J.words_of_spec ht hsw (fun e => hni (by rw [hcur, e]))
  obtain ⟨x0, hk0, hTR⟩ := hI.1.tcb ct ht
  rw [hk] at hk0; cases hk0
  have hv : (L.mem s (P1.stA ct)).val = tsCode x.tcbState := by
    rw [P1.stA_eq, ← tStA_eq]; exact hTR.st
  obtain ⟨hnb, hnrp⟩ := P1.run_word (w := L.mem s (P1.stA ct)) (by rw [hv]; exact runnable_code hrn)
  have hcw : L.curW s = ct := by
    apply P1.eq_of_bv
    rw [← hcur, hs.curThread]
    unfold P1.LawfulStore.curW Sched.nodeW; rw [hcq.cur]
  refine ⟨htH, hnb, hnrp, bq, br, hna, ?_, ?_⟩
  · intro h
    have ei : L.idleW s = Sched.nodeW st s Z.c layout.node.IDLE_THREAD := by
      unfold P1.LawfulStore.idleW Sched.nodeW; rw [hcq.cur]
    exact hni (by rw [hcur, hs.idleTh, ← ei, h])
  · obtain ⟨e1, hA⟩ := J.curScAcB hC hni
    rw [hcw] at e1
    intro _; rw [e1]; exact hA

end

end Fl4Proofs.P3
