/-
The x86 VM entry's post-FaultIP budget guard and the declining ReplyRecv fast path.

The budget guard uses the existing [J] entry facts `Entered`, the current
thread outside the ready queues, `ValidMachineTime` and `Sched.OffReady`.
Its [P] facts are those of `VmEptState.budgetVX`: machine and CR3 agreement,
architecture totality, the MCS timing constants and the one-domain configuration.
Fast-path decline uses architecture and store totality.
-/
import Fl4Proofs.P3.VmKEntryX
import Fl4Proofs.P3.VmKEntry

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Fl4Spec Fl4Proofs.P1 Sched Vs

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Cr3 → Prop}

/-- The related post-FaultIP state has the entry facts needed by the budget guard.
The concrete and abstract states must be paired at this boundary. -/
theorem VmEptState.entryBudget
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s sf : S} {a : A} {σ σf : State Unit} {MR : A → MachineState → Prop}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState)
    (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : numDomains = 1)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hf : ((), σf) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1)
    (hV : VEAnyX (L := L) arI AR sf a σf) :
    syscall.budget_ok st arI sf a ⦃ r =>
      ∃ σb, (r.1, σb) ∈ (specBudget σf).1 ∧ VEAnyX (L := L) arI AR r.2.1 r.2.2 σb ⦄ := by
  have hct := cur_thread_eq (L := L) s
  let ct := L.curW s
  change sched.cur_thread st s = ok ct at hct
  have hcur := (J.1.1.curEq hct).1
  have ht := TopSR.cur_mem J.1.1.xtop.fin.1 hcur.symm
  obtain ⟨x, hk, _⟩ := (J.1.1.xtop.irelK J.1.1.ks J.1.1.buf).1.tcb ct ht
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rwa [hcur]
  rw [fl4SyscallFaultIP_eq hk'] at hf
  have e : σf = faultIPSt σ σ.curThread x := congrArg Prod.snd (Set.mem_singleton_iff.mp hf)
  subst σf
  obtain ⟨Vf, Xf, XLf, Zf, Hf, Csf, Acf, Lstf, Df, _, Jf⟩ := hV
  exact Jf.budgetVX hni hnq hM hMR hVM
    (SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff) hK hAT hnd hmrt hmb hmax htu

/-- A declining in-gate ReplyRecv keeps both concrete state components. -/
theorem replyRecvDecline (hAT : P0.ArchTotal arI) (s : S) (a : A) :
    fastpath.reply_recv st arI s a ⦃ r => r.1 = false → r.2 = (s, a) ⦄ := by
  obtain ⟨⟨run, s', a'⟩, h, _⟩ := P1.spec_ex_fd (P0.fastpath.reply_recv.p0 st arI s a L.total hAT)
  rw [h, WP.spec_ok]
  intro hrun
  change run = false at hrun
  subst run
  obtain ⟨rfl, rfl⟩ := P1.reply_recv_decline st arI h
  rfl

end

end Fl4Proofs.P3
