/-
P3 (AArch64): the accepted ReadRegisters Call without source suspension.
The concrete reply of `TcbInvokeReadCallPostA` is followed by the caller's
Running transition. [J] The scheduler relation, the endpoint/message relation,
the caller's buffer coverage and the source and caller TCBs are available at the
post-Restart state; the instance `O` of the endpoint scheduler interface over
`SchedSRA` is produced at Stage-3 integration. [S] The target stall has no
effects, and this arm does not request source suspension.
-/
import Fl4ProofsA64.P3.TcbInvokeReadCallPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

theorem tcbReadRegisters_callPerformA
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)}
    {th : TypedHeapA} {s sRestart : S} {a : A} {σRestart : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src caller : Tcb} {block donate : Bool}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = true) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (O : SchedOpsEA st Z.T E R Bf (SchedSRA st Z m κ)) (P : EPlaced Z.T E R Bf)
    (H : SchedSRA st Z m κ sRestart σRestart)
    (hE : EpStateRel Z.T E R Bf (L.mem sRestart) σRestart)
    (hSt : StateRelA th (L.mem sRestart) σRestart) (hC : BufCover st Z.T Bf sRestart σRestart)
    (hNative : BufNativeA Z.T (L.mem sRestart))
    (ht : t ∈ Z.T) (hne : t ≠ L.curW sRestart) (htc : th (L.curW sRestart) = some .tcb)
    (hsrc : σRestart.kheap (specPtr t) = some (.tcb src))
    (hcaller : σRestart.kheap (specPtr (L.curW sRestart)) = some (.tcb caller))
    (hu : ∀ rp, ipcBufOfA true caller = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) σRestart)
    (hrun : runnable caller.tcbState = true) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        SchedSRA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        WritesIn st sRestart r.2.1 (fun b => SWrA (st := st) Z sRestart b ∨
          EWrite Z.T E R Bf b ∨ b = stA (L.curW sRestart)) ⦄ := by
  have hN : count.val ≤ 36 := by
    have h : ¬ 36 < count.val := hhi
    omega
  rw [tcbReadRegisters_acceptedA hst hlen hf hn hlo hhi hself hr, hcall, hsuspend]
  refine WP.spec_bind (Pₘ := fun r : S × A => r.2 = a ∧ ∃ σFinal,
      (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
      SchedSRA st Z m κ r.1 σFinal ∧ StEqA Z.T (L.mem r.1) σFinal ∧
      WritesIn st sRestart r.1 (fun b => SWrA (st := st) Z sRestart b ∨
        EWrite Z.T E R Bf b ∨ b = stA (L.curW sRestart))) ?_ ?_
  swap
  · rintro ⟨sFinal, aFinal⟩ ⟨h1, h2⟩
    exact (WP.spec_ok _).2 ⟨rfl, h1, h2⟩
  rw [tcbReadRegisters_callProgramA]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
  have hc : L.curW sRestart ∈ Z.T := H.curT
  refine tcbReadRegisters_callReplyKA O P sRestart σRestart hE H hSt hC hNative ht hc hne htc hsrc hcaller
    hu hN _ ?_
  rintro sTag ⟨σT, hReply, hET, hST, hWT, ⟨xT, hkT, hxT⟩, hOth⟩
  have hStT : StEqA Z.T (L.mem sTag) σT := fun _ ht' _ hx => (hET.at_tcb ht' hx).st
  have hstate : xT.tcbState = caller.tcbState := by
    have h := congrArg Tcb.tcbState hxT
    exact h
  have hrunT : runnable xT.tcbState = true := by rw [hstate]; exact hrun
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA hST hStT hc hkT hrunT (ts := .running) rfl hv) ?_
  rintro sFinal ⟨σFinal, hrunSpec, HFinal, hStateFinal, _, hFrame⟩
  refine (WP.spec_ok _).2 ⟨rfl, σFinal, ?_, HFinal, hStateFinal, ?_⟩
  · have hFinish : fl4FinishTcbReply true (((frame_registers ++ gp_registers).take count.bv.toNat).map
        src.tcbArch.tcbContext.userRegs) σRestart = ({((), σFinal)}, False) := by
      unfold fl4FinishTcbReply
      rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σRestart =
        ({(σRestart.curThread, σRestart)}, False) from rfl)]
      rw [H.sch.curThread]
      rw [nd_bind_oneSc (show (Fl4Spec.NonDet.when true (replyFromKernel (Z := Unit) (specPtr (L.curW sRestart))
        (0, ((frame_registers ++ gp_registers).take count.bv.toNat).map src.tcbArch.tcbContext.userRegs))) σRestart =
        ({((), σT)}, False) from hReply)]
      exact hrunSpec
    unfold fl4PerformInvocation
    rw [run_bind_okD (readRegsSpec_noSuspendA hsrc count.bv), run_bind_okD (run_liftE_stD hFinish)]
    rfl
  · exact (hWT.trans hFrame).mono fun b hb => hb.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim (fun h => Or.inl (swr_ksb rfl hWT.1 h)) fun h => Or.inr (Or.inr h))

end
end
end Fl4ProofsA64.P3
