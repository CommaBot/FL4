/-
P3 (AArch64): register readback and the local Send completion of
ReadRegisters. [J] The scheduler relation and the typed source TCB
are available after caller Restart. [S] The target stall has no effects,
and this arm does not request source suspension.
-/
import Fl4ProofsA64.P3.TcbInvokeRegisterSelectA
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

private theorem mapM_registerReadA (uc : UserContext) :
    ∀ rs : List Register, Fl4Spec.NonDet.mapM getRegister rs uc = ({(rs.map uc.userRegs, uc)}, False)
  | [] => rfl
  | r :: rs => by
    change ((getRegister r >>= fun b => Fl4Spec.NonDet.mapM getRegister rs >>= fun bs =>
      Fl4Spec.NonDet.pure (b :: bs)) uc) = _
    rw [Notif.nd_bind_one (show getRegister r uc = ({(uc.userRegs r, uc)}, False) from rfl),
      Notif.nd_bind_one (mapM_registerReadA uc rs)]
    rfl

private theorem selectRegisterReadA {α StateType : Type} (r : α) (s : StateType) :
    Fl4Spec.NonDet.selectF ({r}, False) s = ({(r, s)}, False) := by
  apply Prod.ext
  · ext ⟨v, t⟩
    simp [Fl4Spec.NonDet.selectF]
  · rfl

/-- Reading user registers returns the chosen register values and leaves the
same spec state. -/
theorem tcbReadUserRegisters_specA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (rs : List Register) :
    asUser (Z := Unit) p (Fl4Spec.NonDet.mapM getRegister rs) σ =
      ({(rs.map x.tcbArch.tcbContext.userRegs, σ)}, False) := by
  unfold asUser
  rw [nd_bind_oneSc (Notif.getTcb_eq hk)]
  rw [Notif.nd_pure_bind']
  rw [mapM_registerReadA, nd_bind_oneSc (selectRegisterReadA _ _)]
  dsimp only
  have he : ({ x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch } : Tcb) = x := by
    cases x
    rfl
  rw [Notif.nd_pure_bind']
  rw [he, nd_bind_oneSc (setObject_eqSc hk rfl)]
  change ({(_, updKSc σ p (.tcb x))}, False) = _
  rw [show updKSc σ p (.tcb x) = σ from Endp.updK_selfA hk] <;> rfl

private theorem unlessE_posA {σ ε : Type} {P : Prop} [Decidable P] (h : P)
    (m : Fl4Spec.NonDetE σ ε Unit) : Fl4Spec.NonDetE.unlessE P m = pure () := if_pos h

private theorem unlessE_negA {σ ε : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (m : Fl4Spec.NonDetE σ ε Unit) : Fl4Spec.NonDetE.unlessE P m = m := if_neg h

private theorem whenE_negA {σ ε : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (m : Fl4Spec.NonDetE σ ε Unit) : Fl4Spec.NonDetE.whenE P m = pure () := if_neg h

private theorem readRegisterRangeA :
    BitVec.ofNat 64 (frameRegisters.length + gpRegisters.length) = (36 : Word) := rfl

/-- ReadRegisters decodes the checked count and suspend bit. The abstract
range check is evaluated before the current-thread rejection. -/
theorem tcbReadRegisters_selectedSpecA {σ : State Unit} {t : ObjRef} {flags n : Word}
    {args : List Word} (hRange : n ≥ 1 ∧ n ≤ 36) (hOther : t ≠ σ.curThread) :
    (decodeReadRegisters (Z := Unit) (flags :: n :: args) (.threadCap t)).run σ =
      ({(.ok (.readRegisters t (testBit flags 0) n ArchDefaultExtraRegisters), σ)}, False) := by
  simp only [decodeReadRegisters, rangeCheck]
  rw [unlessE_posA (P := n ≥ 1 ∧ n ≤ BitVec.ofNat 64 (frameRegisters.length + gpRegisters.length)) hRange, ndE_pure_bindD]
  rw [run_bind_okD (run_returnOkD t σ)]
  rw [run_bind_okD (run_liftE_stD (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ =
    ({(σ.curThread, σ)}, False) from rfl))]
  rw [whenE_negA hOther, ndE_pure_bindD]
  rfl

/-- An out-of-range count rejects even when the target is current. -/
theorem tcbReadRegisters_rangeSpecA (σ : State Unit) (t : ObjRef) (flags n : Word)
    (args : List Word) (hRange : ¬ (n ≥ 1 ∧ n ≤ 36)) :
    (decodeReadRegisters (Z := Unit) (flags :: n :: args) (.threadCap t)).run σ =
      ({(.error (.rangeError 1 36), σ)}, False) := by
  simp only [decodeReadRegisters, rangeCheck]
  rw [unlessE_negA (P := n ≥ 1 ∧ n ≤ BitVec.ofNat 64 (frameRegisters.length + gpRegisters.length)) hRange]
  exact run_bind_errorD (run_throwErrorD (SyscallError.rangeError 1 36) σ) _

/-- The selected cancel-run and suspension phases precede the read of the
actual source TCB's register list in their common successor. -/
theorem tcbReadRegisters_specA {σ σCancel σSuspend : State Unit} {p : ObjRef} {x : Tcb}
    (suspendSource : Bool) (count : Word)
    (hCancel : Fl4Spec.NonDet.when suspendSource (fl4CancelRun p) σ = ({((), σCancel)}, False))
    (hSuspend : Fl4Spec.NonDet.when suspendSource (suspend p) σCancel = ({((), σSuspend)}, False))
    (hk : σSuspend.kheap p = some (.tcb x)) :
    (fl4InvokeTcb (.readRegisters p suspendSource count ArchDefaultExtraRegisters)).run σ =
      ({(.ok (((frame_registers ++ gp_registers).take count.toNat).map x.tcbArch.tcbContext.userRegs),
        σSuspend)}, False) := by
  simp only [fl4InvokeTcb, invokeTcb]
  rw [run_bind_okD (run_liftE_stD hCancel)]
  apply run_liftE_stD
  rw [nd_bind_oneSc hSuspend]
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σSuspend =
    ({(σSuspend.curThread, σSuspend)}, False) from rfl)]
  rw [Notif.nd_pure_bind']
  exact tcbReadUserRegisters_specA hk _

private theorem readRegsSpec_noSuspendA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (count : Word) :
    (fl4InvokeTcb (.readRegisters p false count ArchDefaultExtraRegisters)).run σ =
      ({(.ok (((frame_registers ++ gp_registers).take count.toNat).map x.tcbArch.tcbContext.userRegs), σ)}, False) := by
  exact tcbReadRegisters_specA false count rfl rfl hk

private theorem finishTcbReply_send_specA {σ σ' : State Unit} {words : List Data}
    (h : setThreadState (Z := Unit) σ.curThread .running σ = ({((), σ')}, False)) :
    fl4FinishTcbReply false words σ = ({((), σ')}, False) := by
  unfold fl4FinishTcbReply
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False)
    from rfl)]
  rw [nd_bind_oneSc (show (Fl4Spec.NonDet.when false (replyFromKernel (Z := Unit) σ.curThread (0, words))) σ =
    ({((), σ)}, False) from rfl)]
  exact h

/-- A Send with no source suspension reads the source without a Store
update at the abstract level, then completes the caller's Running transition. -/
theorem tcbReadRegisters_sendPerformA {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    {ar : machine.Arch A} {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s sRestart : S} {a : A} {σRestart : State Unit}
    {t flags count : U64} {ctx : tcb.Ctx} {src caller : Tcb} {block donate : Bool}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 2#u64)
    (hf : tcb.arg st s ctx 0#u64 = ok flags) (hn : tcb.arg st s ctx 1#u64 = ok count)
    (hlo : ¬count < 1#u64) (hhi : ¬36#u64 < count) (hself : t ≠ L.curW s)
    (hr : tcb.restart_caller st s = ok sRestart)
    (hcall : ctx.call = false) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (H : SchedSRA st Z m κ sRestart σRestart) (hstate : StEqA Z.T (L.mem sRestart) σRestart)
    (hsrc : σRestart.kheap (specPtr t) = some (.tcb src))
    (hcaller : σRestart.kheap (specPtr (L.curW sRestart)) = some (.tcb caller))
    (hrun : runnable caller.tcbState = true) :
    tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈ ((fl4PerformInvocation block false donate
          (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σRestart).1 ∧
        SchedSRA st Z m κ r.2.1 σFinal ∧ StEqA Z.T (L.mem r.2.1) σFinal ∧
        WritesIn st sRestart r.2.1 (fun b => SWrA (st := st) Z sRestart b ∨ b = stA (L.curW sRestart)) ⦄ := by
  rw [tcbReadRegisters_acceptedA hst hlen hf hn hlo hhi hself hr, hcall, hsuspend]
  simp only [bne_self_eq_false, tcbReadRegisters_sendA, Bool.false_eq_true, ite_false, bind_ok,
    uncurry_apply_pair, Std.bind_assoc]
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H hstate H.curT hcaller hrun (ts := .running) rfl hv) ?_
  rintro sFinal ⟨σFinal, hrunSpec, HFinal, hStateFinal, _, hFrame⟩
  refine (WP.spec_ok _).2 ⟨rfl, rfl, σFinal, ?_, HFinal, hStateFinal, hFrame⟩
  have hFinish := finishTcbReply_send_specA (words := ((frame_registers ++ gp_registers).take count.bv.toNat).map
    src.tcbArch.tcbContext.userRegs) (H.sch.curThread.symm ▸ hrunSpec)
  unfold fl4PerformInvocation
  rw [run_bind_okD (readRegsSpec_noSuspendA hsrc count.bv), run_bind_okD (run_liftE_stD hFinish)]
  rfl

end
end Fl4ProofsA64.P3
