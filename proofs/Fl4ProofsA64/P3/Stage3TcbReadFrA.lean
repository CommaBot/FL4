/-
P3 (AArch64, merge line, D8 step 3, TCB F0): **the footprints of `ReadRegisters` without source suspension** (from the
pre-Restart state) and of `ReadFPU`.

* `swr_stepNA`: a scheduler write word (`SWrA`) is a `SchedStepNWA` word.
* **`tcbReadRegisters_sendFrA`** (Send): the whole step from the pre-Restart joint state is a `PartFrA`
  (`SchedStepNWA` writes and the spec frame `SchedFrameA`).
* **`tcbReadRegisters_callFootA`** (Call): the whole step writes `SchedStepNWA ∨ BufW Bf` words (the reply's IPC
  buffer words are the `BufW` part). The spec side of this label changes user memory (the reply registers), so it
  is not a `SchedFrameA`; its `SpecSchedA` / user-memory facts (`JStage3A.of_schedWrU`'s `HS`, `hum`) are not
  exported here.

* **`tcbFpuFrame_footA`** (ReadFPU): `SchedStepNWA` or the copied user-frame words.

The suspension variants (`flags & 1 ≠ 0`) need a footprint twin of `suspend_refinesA`. No named premise beyond those
of `tcbReadRegisters_callJointA`. New module.
-/
import Fl4ProofsA64.P3.TcbReadJointA
import Fl4ProofsA64.P3.TcbInvokeReadPostA
import Fl4ProofsA64.P3.TcbInvokeFpuA
import Fl4ProofsA64.P3.Stage3TcbRestartFrA
import Fl4ProofsA64.P3.Stage3SignalFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- A scheduler write word is a Stage-3 step word. -/
theorem swr_stepNA {N E R : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S} {b : U64}
    (h : SWrA (st := st) Z s b) : SchedStepNWA (st := st) N E R Z m σ s b :=
  Or.inl (Or.inl (Or.inr h))

private theorem curThread_of_stsA {σ σ1 : State Unit} {p : ObjRef} {x : Tcb} {ts : ThreadState}
    (hx : σ.kheap p = some (.tcb x)) (h : setThreadState (Z := Unit) p ts σ = ({((), σ1)}, False)) :
    σ1.curThread = σ.curThread := by
  rw [setThreadState_stsActExA hx ts] at h
  rw [← (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).2]
  unfold stsActA
  split <;> rfl

private theorem finishSendA {σ σ' : State Unit} {words : List Data}
    (h : setThreadState (Z := Unit) σ.curThread .running σ = ({((), σ')}, False)) :
    fl4FinishTcbReply false words σ = ({((), σ')}, False) := by
  unfold fl4FinishTcbReply
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False)
    from rfl)]
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.when false (replyFromKernel (Z := Unit) σ.curThread (0, words))) σ =
    ({((), σ)}, False) from rfl)]
  exact h

/-- **`ReadRegisters` Send without source suspension is a `PartFrA` step** (module docstring). -/
theorem tcbReadRegisters_sendFrA {N E R : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s sRestart : S} {a : A} {σ : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src x : Tcb} {block donate : Bool}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = false) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (H : SchedSRA st Z m κ s σ) (hstate : StEqA Z.T (L.mem s) σ)
    (hsrc : σ.kheap (specPtr t) = some (.tcb src))
    (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hrun : runnable x.tcbState = true)
    (hcur : sched.cur_thread st s = ok (L.curW s)) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σRestart σFinal,
        setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σRestart)}, False) ∧
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block false donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        SchedSRA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        PartFrA (st := st) N E R Z m s r.2.1 σ σFinal ⦄ := by
  have hct : L.curW s ∈ Z.T := H.curT
  have hP : TcbPlaced Z.T := H.core.tcbs
  have hR := tcbRestartCaller_partA (N := N) (E := E) (Rp := R) H hstate hct hP hx hrun hcur
  rw [hr, WP.spec_ok] at hR
  obtain ⟨σR, hspec, HR, stR, hkh, F⟩ := hR
  have hcw : L.curW sRestart = L.curW s :=
    specPtr_inj (HR.sch.curThread.symm.trans ((curThread_of_stsA hx hspec).trans H.sch.curThread))
  have hpt : specPtr t ≠ specPtr (L.curW s) := fun e => hself (specPtr_inj e)
  have hsrcR : σR.kheap (specPtr t) = some (.tcb src) := by
    rw [hkh, updKSc_kheap, Function.update_of_ne hpt]; exact hsrc
  have hcR : σR.kheap (specPtr (L.curW sRestart)) = some (.tcb { x with tcbState := .restart }) := by
    rw [hcw, hkh, updKSc_kheap, Function.update_self]
  rw [tcbReadRegisters_acceptedA hst hlen hf hn hlo hhi hself hr, hcall, hsuspend]
  simp only [bne_self_eq_false, tcbReadRegisters_sendA, Bool.false_eq_true, ite_false, bind_ok,
    uncurry_apply_pair, Std.bind_assoc]
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA HR stR HR.curT hcR rfl (ts := .running) rfl hv) ?_
  rintro sFinal ⟨σFinal, hrunSpec, HFinal, hStateFinal, _, hFrame⟩
  have G : PartFrA (st := st) N E R Z m sRestart sFinal σR σFinal := by
    refine ⟨hFrame.mono fun b hb => ?_, frame_of_runA
      (inferInstance : SPresInst (setThreadState (Z := Unit) (specPtr (L.curW sRestart)) .running)).pres hrunSpec⟩
    rcases hb with hb | hb
    · exact swr_stepNA hb
    · rw [hb]; exact stA_stepNA hP HR.curT
  refine (WP.spec_ok _).2 ⟨rfl, rfl, σR, σFinal, hspec, ?_, HFinal, hStateFinal, F.trans G⟩
  have hFinish := finishSendA (words := ((frame_registers ++ gp_registers).take count.bv.toNat).map
    src.tcbArch.tcbContext.userRegs) (HR.sch.curThread.symm ▸ hrunSpec)
  unfold fl4PerformInvocation
  rw [run_bind_okD (readRegsSpec_noSuspendA hsrcR count.bv), run_bind_okD (run_liftE_stD hFinish)]
  rfl

/-- **`ReadRegisters` Call without source suspension writes `SchedStepNWA ∨ BufW Bf`** (module docstring). -/
theorem tcbReadRegisters_callFootA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} {s sRestart : S} {a : A} {σ : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src x : Tcb} {block donate : Bool}
    (hst0 : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = true) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (P' : IpcSchedPlacementA Z.th N E R Bf) (P : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (ht : t ∈ Z.T) (hsrc : σ.kheap (specPtr t) = some (.tcb src))
    (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hrun : runnable x.tcbState = true)
    (hu : ∀ rp, ipcBufOfA true x = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hcur : sched.cur_thread st s = ok (L.curW s)) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σRestart σFinal,
        setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σRestart)}, False) ∧
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block true donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        IpcSchedRelA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        WritesIn st s r.2.1 (fun b => SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b) ⦄ := by
  have hct : L.curW s ∈ Z.T := H.curT
  have hP : TcbPlaced Z.T := H.core.tcbs
  have hR := tcbRestartCaller_partA (N := N) (E := E) (Rp := R) H hst hct hP hx hrun hcur
  rw [hr, WP.spec_ok] at hR
  obtain ⟨σR, hspec, HR, -, -, F⟩ := hR
  have hcw : L.curW sRestart = L.curW s :=
    specPtr_inj (HR.sch.curThread.symm.trans ((curThread_of_stsA hx hspec).trans H.sch.curThread))
  refine WP.spec_mono (tcbReadRegisters_callJointA (block := block) (donate := donate) hst0 hlen hf hn hlo hhi
    hself hr hcall hsuspend H hst P' P HE hoff hSt hV hC hNative ht hsrc hx hrun hu) ?_
  rintro r ⟨h1, h2, σR', σF, hspec', hm, hS, hE, hW⟩
  have e : σR' = σR := by
    rw [hspec] at hspec'
    exact ((Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hspec'))).2).symm
  subst e
  refine ⟨h1, h2, σR', σF, hspec, hm, hS, hE, ?_⟩
  refine (F.wr.trans hW).mono fun b hb => ?_
  rcases hb with hb | hb | hb | hb
  · exact Or.inl hb
  · exact Or.inl (swr_stepNA (swr_ksb rfl F.wr.1 hb))
  · exact ewrite_stepNA_buf hP hb
  · rw [hb, hcw]; exact Or.inl (stA_stepNA hP hct)

/-- **`ReadFPU` (`toFrame = true`): the footprint of the 65-word copy into the user frame** after the caller's
`Restart` (`tcbFpuTransfer_exactA`'s post `tcbFpuCopyA st s1 (t.FPU) dst`): `SchedStepNWA` words or the copied
frame words `CWW dst 65`. The frame words are user memory (frame class F0u outside `BufW`); the spec's user-memory
change is not exported. -/
theorem tcbFpuFrame_footA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s1 : S} {σ σ1 : State Unit}
    (F : PartFrA (st := st) N E Rp Z m s s1 σ σ1) (src dst : U64) (ha : Aligned dst)
    (hfit : dst.val + fl4FpuStateSize ≤ 2 ^ 64) :
    WritesIn st s (tcbFpuCopyA st s1 src dst) (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨
      CWW dst 65#u64 b) :=
  F.wr.trans (tcbFpuCopy_exactA s1 src dst ha hfit).2

end
end
end Fl4ProofsA64.P3
