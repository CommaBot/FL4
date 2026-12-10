/-
P4 (DESIGN.md §9), confidentiality **W14-S5, AArch64: the receive family at the pair** (`ConfEntryRecvA`; prefix `cerc_`; over `ConfEntryFaultClosedA`,
`ConfEntryWitSA`, P3's `A64WitRcA`).

`Recv`, `NBRecv`, `Wait` and `NBWait` at the receive witness `witSAc cFail` (the root thread's CAP register is `8192`, whose CSpace walk fails with
`GuardMismatch`; `witSA` itself has `x0 = 2`, a valid CNode cap, which `RecvScopeA` has no arm for). The receive takes the cap-fault arm, the root
fault handler is `Null`, so `handle_fault` ends with `handle_no_fault`: the root TCB `inactive`, the action `chooseNewThread`, and
`ConfEntryFinIdleA`'s finish dispatches to the idle thread (the same `cefcB` / `FinPreD` state as the fault entries).
* `cerc_refined`, `cerc_reads`, `cerc_affects`, `cerc_policy`: the policy `aagW` at `witSAc cFail` (`PasRefined.of_tcbLink`: only the root TCB's user registers
  differ from `witSA`).
* `cerc_handleRecv`: `handle_recv` from any state whose current thread has a `CNode` root with a guard that misses the CAP word, and a `Null` fault handler,
  has the one outcome of `handle_no_fault` (any extension `Z`); `cerc_body`: the whole entry body at the pair's states: `cefcB`.
* `witPair_recv_closed` and the four calls `witPair_recv_call_closed`, `witPair_nbrecv_closed`, `witPair_wait_closed`, `witPair_nbwait_closed`: P3's `wit_recv_top`
  at both Rust stores `witSc cFail … mt` / `mt'`, `conf2_spec`, `DetEmb` (`cerc_detEmb`) and `hEV` (`cerc_hEV`).
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module; nothing in the existing files is edited.
-/
import Fl4ProofsA64.P4.ConfEntryFaultClosedA
import Fl4ProofsA64.P4.ConfEntryWitSA
import Fl4ProofsA64.P3.A64WitRcA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-! ### The heap of `witSAc cFail` -/

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cerc_rt (m : U64) : (witSAc cFail wNow m sl uw).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA cFail)) := by
  show Function.update _ _ _ _ = _
  exact Function.update_self ..

theorem cerc_ne {m : U64} {p : ObjRef} (hp : p ≠ specPtr (bwv RTb)) :
    (witSAc cFail wNow m sl uw).kheap p = (witSA wNow m sl uw).kheap p := by
  show Function.update _ _ _ _ = Function.update _ _ _ _
  rw [Function.update_of_ne hp, Function.update_of_ne hp]

theorem cerc_hc3 : tcbCnodeMap (witTcbA cFail) (tcbCnodeIndex 3) = some Cap.nullCap := by
  simp (config := {decide := true}) [tcbCnodeMap, witTcbA, rootTcbA, defaultTcb, ExtTcb.default, Function.update_apply, tcbCnodeIndex,
    tcbStage2Slot, tcbHighVSpaceSlot]

theorem cerc_hT : (witTcbA cFail).tcbBoundNotification = none := by simp [witTcbA, rootTcbA, defaultTcb]

theorem cerc_ctable : (witTcbA cFail).tcbCtable = .cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51) := by
  first | rfl | simp [witTcbA, rootTcbA, rtCapA, absCapA]

theorem cerc_capReg : (witTcbA cFail).tcbArch.tcbContext.userRegs cap_register = 8192 := by
  first | rfl | simp [witTcbA, witRegs, cap_register, capRegister]

theorem cerc_tsFacts {m : U64} {s : State Z} (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) :
    (tsS s).curSc = specPtr (bwv SCb) ∧ (tsS s).kheap = (witSAc cFail wNow m sl uw).kheap ∧ (tsS s).consumedTime = 0 := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSAc cFail wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  refine ⟨(e AbstractState.curSc).trans rfl, e AbstractState.kheap, ?_⟩
  have h1 := e AbstractState.consumedTime
  have h2 := e AbstractState.curTime
  have h3 := e AbstractState.machineState
  show s.consumedTime + (rawTick s.machineState - s.curTime) = 0
  rw [h1, h2, h3]
  have hr : rawTick (witSAc cFail wNow m sl uw).machineState = wNow.bv := rfl
  show (0 : Ticks) + (rawTick (witSAc cFail wNow m sl uw).machineState - wNow.bv) = 0
  rw [hr]; simp

/-- **The budget gate at the pair's states**: one outcome, `true`, at the timestamped state. -/
theorem cerc_ok (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) :
    Outs (fl4BudgetOk : SMonad Z Bool) s {(true, tsS s)} := by
  obtain ⟨hcs, hkh, hcons⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have hct : (tsS s).curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hsc : (tsS s).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [hkh]
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne sc_ne_rt]
    exact w1KA_sc
  have hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, O.hag, hsl, Fl4SpecA64.the]
  have hk : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA cFail)) := by rw [hct, hkh]; exact cerc_rt m
  unfold fl4BudgetOk
  refine Outs.bind1 (outs_fl4UpdateTimestamp s) ?_
  unfold fl4CheckBudgetRestart
  refine Outs.bind1 (outs_fl4CheckBudget (s := tsS s) hcs hsc hcons hsuf O.nd) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) _) ?_
  refine Outs.bind1 (m := getThreadState (tsS s).curThread) (a := (witTcbA cFail).tcbState) (s' := tsS s)
    (cefc_threadGet hk _) ?_
  refine Outs.bind1 (Outs.when_false (by simp) _) ?_
  exact Outs.pure' _ _

/-- **`FinPreD` at the body's state** (the `cefc_finPre` of `ConfEntryFaultClosedA`, at `witSAc cFail`). -/
theorem cerc_finPre (O : OpaqueWA) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) :
    FinPreD sl m (cefcB (witTcbA cFail) s) := by
  have hP0 := cere_finPre (sl := sl) (uw := uw) (m := m) (s := witSA wNow m sl uw) rfl
  obtain ⟨-, hkh, -⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSAc cFail wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  have hct : (tsS s).curThread = specPtr (bwv RTb) := (e AbstractState.curThread).trans rfl
  have hdt : (tsS s).domainTime = s.domainTime := by simp [tsS, fl4TimestampState, O.nd]
  have hRT : (cefcB (witTcbA cFail) s).kheap (specPtr (bwv RTb)) = some (.tcb (cefcI (witTcbA cFail))) := by
    show Function.update _ (tsS s).curThread _ _ = _
    rw [hct]; exact Function.update_self ..
  have hoth : ∀ p, p ≠ specPtr (bwv RTb) → (cefcB (witTcbA cFail) s).kheap p = (witSA wNow m sl uw).kheap p := fun p hp => by
    show Function.update _ (tsS s).curThread _ _ = _
    rw [hct, Function.update_of_ne hp]
    exact (congrFun hkh p).trans (cerc_ne hp)
  refine
    { ct := hct, cs := (e AbstractState.curSc).trans rfl, rq := (e AbstractState.releaseQueue).trans rfl, act := rfl,
      rt := (e AbstractState.reprogramTimer).trans rfl, cons := (cerc_tsFacts (sl := sl) (uw := uw) hW).2.2, dt := ?_, q := ?_,
      idle := (e AbstractState.idleThread).trans rfl, ne := cefc_idleSc_ne_sc,
      sched := cefc_schedFalse (T := cefcI (witTcbA cFail)) hRT (by simp [cefcI, runnable]), sc := ?_,
      itcb := (hoth _ cefc_idleT_ne_rt).trans (cefc_idleTcb m), isc := ?_, nb := ?_ }
  · show (tsS s).domainTime ≠ 0
    rw [hdt, e AbstractState.domainTime]
    show (72057594037927935#64 : Word64) ≠ 0
    decide
  · intro prio
    have h1 := e AbstractState.readyQueues
    have h2 := e AbstractState.curDomain
    show s.readyQueues s.curDomain prio = []
    rw [h1, h2]; rfl
  · exact (hoth _ sc_ne_rt).trans hP0.sc
  · exact (hoth _ idleSc_ne_rt).trans (witISA_idleSc (sl := sl) (uw := uw) m)
  · intro t tc ht
    by_cases h : t = specPtr (bwv RTb)
    · subst h
      rw [hRT] at ht
      cases ht
      exact cerc_hT
    · rw [hoth t h] at ht
      exact hP0.nb t tc ht

end

/-! ### The policy at `witSAc cFail` -/

section
variable {mt mt' sl : U64} {uw : U64 → U64}

theorem cwt_vcpu (c : WitMsg) : (witTcbA c).tcbArch.tcbVcpu = rootTcbA.tcbArch.tcbVcpu := rfl
theorem cwt_run (c : WitMsg) : (witTcbA c).tcbExt.tcbRunVcpu = rootTcbA.tcbExt.tcbRunVcpu := rfl
theorem cwt_dom (c : WitMsg) : (witTcbA c).tcbDomain = rootTcbA.tcbDomain := rfl
theorem cwt_bound (c : WitMsg) : (witTcbA c).tcbBoundNotification = rootTcbA.tcbBoundNotification := rfl
theorem cwt_sc (c : WitMsg) : (witTcbA c).tcbSchedContext = rootTcbA.tcbSchedContext := rfl
theorem cwt_state (c : WitMsg) : (witTcbA c).tcbState = rootTcbA.tcbState := rfl
theorem cwt_caps (c : WitMsg) : tcbCnodeMap (witTcbA c) = tcbCnodeMap rootTcbA := rfl
theorem cwsa_cdt (c : WitMsg) (m : U64) : (witSAc c wNow m sl uw).cdt = (w1SUA KB IB 1 wNow m sl uw).cdt := rfl
theorem cwsa_irq (c : WitMsg) (m : U64) : (witSAc c wNow m sl uw).interruptIrqNode = (w1SUA KB IB 1 wNow m sl uw).interruptIrqNode := rfl
theorem cwsa_asid (c : WitMsg) (m : U64) :
    (witSAc c wNow m sl uw).archState.armAsidTable = (w1SUA KB IB 1 wNow m sl uw).archState.armAsidTable := rfl

theorem cerc_refined (m : U64) : PasRefined aagW (witSAc cFail wNow m sl uw) := by
  refine PasRefined.of_tcbLink (σ := witSA wNow m sl uw) (p := specPtr (bwv RTb)) (t := witTcbA WitMsg.copy)
    (t' := witTcbA cFail) (cews_refined m) ?_ ?_ ((cwsa_cdt cFail m).trans (cwsa_cdt WitMsg.copy m).symm)
    ((cwsa_irq cFail m).trans (cwsa_irq WitMsg.copy m).symm) ((cwsa_asid cFail m).trans (cwsa_asid WitMsg.copy m).symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show Function.update _ _ _ _ = _
    exact Function.update_self ..
  · funext p
    by_cases hp : p = specPtr (bwv RTb)
    · subst hp; rw [cerc_rt, Function.update_self]
    · rw [cerc_ne hp, Function.update_of_ne hp]
  · show tcbCnodeMap (witTcbA cFail) = tcbCnodeMap (witTcbA WitMsg.copy)
    rw [cwt_caps, cwt_caps]
  · rw [cwt_bound, cwt_bound]
  · rw [cwt_vcpu, cwt_vcpu]
  · rw [cwt_run, cwt_run]
  · rw [cwt_dom, cwt_dom]
  · exact fun sc h => Or.inl (by rw [cwt_sc] at h ⊢; exact h)
  · exact fun x hx => Or.inl (by rw [cwt_state] at hx ⊢; exact hx)
  · exact fun ep r pl _ => Or.inl (by rw [cwt_state, cwt_state])

theorem cerc_idleSc (m : U64) : (witSAc cFail wNow m sl uw).kheap Fl4SpecA64.idleScPtr =
    some (.schedContext (idleScObjA wNow m (specPtr (idleTA IB 0))) 0) :=
  (cerc_ne idleSc_ne_rt).trans (witISA_idleSc (sl := sl) (uw := uw) m)

theorem cerc_kheap_ne {p : ObjRef} (hp : p ≠ Fl4SpecA64.idleScPtr) :
    (witSAc cFail wNow mt' sl uw).kheap p = (witSAc cFail wNow mt sl uw).kheap p := by
  by_cases h : p = specPtr (bwv RTb)
  · subst h; rw [cerc_rt, cerc_rt]
  · rw [cerc_ne h, cerc_ne h]
    exact witISA_kheap_ne (mt := mt) (mt' := mt') (sl := sl) (uw := uw) hp

theorem cerc_khRel : KhRel (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) := fun p => by
  by_cases h : p = Fl4SpecA64.idleScPtr
  · subst h; right; rw [cerc_idleSc, cerc_idleSc]; exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · left; exact (cerc_kheap_ne h).symm

theorem cerc_kh_eq {x : ObjRef} (h : aagW.objAbs x ≠ Lb3.hi) :
    (witSAc cFail wNow mt sl uw).kheap x = (witSAc cFail wNow mt' sl uw).kheap x := by
  by_cases hx : x = Fl4SpecA64.idleScPtr
  · subst hx; exact absurd aagW_idleSc h
  · exact (cerc_kheap_ne hx).symm

theorem cerc_reads : ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) where
  states := fun d hd => by
    have hne := wReadsA hd
    exact statesEq_of_kh (fun x hx => cerc_kh_eq (mt := mt) (mt' := mt') (sl := sl) (uw := uw) (by rw [hx]; exact hne))
      cerc_khRel rfl rfl rfl rfl rfl rfl rfl rfl
  curThread := rfl
  curDomain := rfl
  schedulerAction := rfl
  irqState := rfl
  curTime := rfl
  consumedTime := rfl
  domainTime := rfl
  domSched := rfl
  curSc := fun _ => rfl
  workUnits := rfl
  timeState := rfl
  lastMachineTime := rfl
  irqMasks := rfl
  releaseQueue := rfl

theorem cerc_affects : AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) := fun _ =>
  statesEq_of_kh (fun x hx => cerc_kh_eq (mt := mt) (mt' := mt') (sl := sl) (uw := uw) (fun e => mReads hx (by rw [e])))
    cerc_khRel rfl rfl rfl rfl rfl rfl rfl rfl

theorem cerc_ne_states (h : mt ≠ mt') : witSAc cFail wNow mt sl uw ≠ witSAc cFail wNow mt' sl uw := fun e => by
  have h1 := cerc_idleSc (sl := sl) (uw := uw) mt
  have h2 := cerc_idleSc (sl := sl) (uw := uw) mt'
  rw [e, h2] at h1
  have h3 := (KernelObject.schedContext.inj (Option.some.inj h1)).1
  have h4 := congrArg (fun s : SchedContext => (s.scRefills.head?).map Refill.rAmount) h3
  have h5 : mt.bv = mt'.bv := by first | simpa [idleScObjA] using h4 | simpa [idleScObjA] using h4.symm
  exact h (by cases mt; cases mt'; simpa using h5)

variable {r : U64}

theorem cerc_bud {b : U64} (hb : b.val = IBn + 4200) (mt : U64) : (witSc cFail r wNow mt sl uw).m b = mt := by
  have hi := ibv
  have hk := kbv
  have hW : ¬ WitW b := by unfold WitW; omega
  have e : (witSc cFail r wNow mt sl uw).m b = w1M KB IB 1 r wNow mt sl uw b :=
    (witSc_m (c0 := cFail) (by show b.val % 8 = 0; omega)).trans
      (witM_keep (c0 := cFail) (mem := w1M KB IB 1 r wNow mt sl uw) (b := b) hW)
  have h1 : w1M KB IB 1 r wNow mt sl uw b = bootM KB IB 1 r wNow mt b :=
    w1M_idle (P := lay1) (by omega) (by omega) (by omega)
  have h2 : (b.val - (IB : U64).val) % 8192 = 4200 := by omega
  rw [e, h1]
  unfold bootM
  rw [if_neg (by omega), if_pos (by omega), h2, if_neg (by omega), if_pos (by omega)]
  unfold scW
  simp

theorem cerc_rust_ne (h : mt ≠ mt') : witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw := fun e => by
  obtain ⟨b, hb⟩ := witBud_ex
  have := congrArg (fun s : BS => s.m b) e
  simp only [cerc_bud hb] at this
  exact h this

end

/-! ### The monad toolkit: `Outs` of `ExceptT.run` -/

section
variable {Z : Type} [StateExt Z] {ε : Type}

theorem outsE_bind_ok {α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {s s' : State Z} {a : α}
    {S : Set (Except ε β × State Z)} (hm : Outs (ExceptT.run m) s {(.ok a, s')}) (hf : Outs (ExceptT.run (f a)) s' S) :
    Outs (ExceptT.run (m >>= f)) s S := by
  rw [ExceptT.run_bind]
  exact Outs.bind1 hm hf

theorem outsE_bind_err {α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {s s' : State Z} {e : ε}
    (hm : Outs (ExceptT.run m) s {(.error e, s')}) : Outs (ExceptT.run (m >>= f)) s {(.error e, s')} := by
  rw [ExceptT.run_bind]
  exact Outs.bind1 hm (Outs.pure' _ _)

theorem outsE_lift {α : Type} {m : NonDet (State Z) α} {s s' : State Z} {a : α} (hm : Outs m s {(a, s')}) :
    Outs (ExceptT.run (NonDetE.liftE (ε := ε) m)) s {(.ok a, s')} := Outs.bind1 hm (Outs.pure' _ _)

theorem outsE_throw {α : Type} (e : ε) (s : State Z) :
    Outs (ExceptT.run (NonDetE.throwError e : NonDetE (State Z) ε α)) s {(.error e, s)} := Outs.pure' _ _

theorem outsE_handleE_err {ε' α : Type} {m : NonDetE (State Z) ε α} {h : ε → NonDetE (State Z) ε' α} {s s' : State Z} {e : ε}
    {S : Set (Except ε' α × State Z)} (hm : Outs (ExceptT.run m) s {(.error e, s')}) (hf : Outs (ExceptT.run (h e)) s' S) :
    Outs (ExceptT.run (NonDetE.handleE m h)) s S := by
  unfold NonDetE.handleE
  rw [ExceptT.run_mk]
  exact Outs.bind1 hm hf

theorem outsE_handleE_ok {ε' α : Type} {m : NonDetE (State Z) ε α} {h : ε → NonDetE (State Z) ε' α} {s s' : State Z} {a : α}
    (hm : Outs (ExceptT.run m) s {(.ok a, s')}) : Outs (ExceptT.run (NonDetE.handleE m h)) s {(.ok a, s')} := by
  unfold NonDetE.handleE
  rw [ExceptT.run_mk]
  exact Outs.bind1 hm (Outs.pure' _ _)

theorem outsE_catch_err {α : Type} {m : NonDetE (State Z) ε α} {h : ε → NonDet (State Z) α} {s s' : State Z} {e : ε}
    {S : Set (α × State Z)} (hm : Outs (ExceptT.run m) s {(.error e, s')}) (hf : Outs (h e) s' S) :
    Outs (NonDetE.catch m h) s S := by
  unfold NonDetE.catch
  exact Outs.bind1 hm hf

/-! ### The failing CSpace walk and `handle_recv` -/

theorem cerc_resolve_fail (o : ObjRef) (t : State Z) :
    Outs (ExceptT.run (resolveAddressBits' (.cnodeCap o 13 (bitsOfA 0 51), toBl (8192 : BitVec 64)) : LFMonad Z _)) t
      {(.error (.guardMismatch (toBl (8192 : BitVec 64)).length (bitsOfA 0 51)), t)} := by
  have h0 : ¬ (13 + (bitsOfA 0 51).length = 0) := by simp [bitsOfA]
  have hn : ¬ (bitsOfA 0 51 <+: toBl (8192 : BitVec 64)) := by decide
  rw [resolveAddressBits']
  simp only [dif_neg h0]
  refine outsE_bind_err (m := NonDetE.whenE _ _) ?_
  unfold NonDetE.whenE
  rw [if_pos hn]
  exact outsE_throw _ _

theorem cerc_lookup_fail {t : State Z} {th : ObjRef} {T : Tcb} {o : ObjRef} (hk : t.kheap th = some (.tcb T))
    (hc : T.tcbCtable = .cnodeCap o 13 (bitsOfA 0 51)) :
    Outs (ExceptT.run (lookupCap th (toBl (8192 : BitVec 64)) : LFMonad Z Cap)) t
      {(.error (.guardMismatch (toBl (8192 : BitVec 64)).length (bitsOfA 0 51)), t)} := by
  have hg : getTcb (Z := Z) th t = some T := by simp [getTcb, readObject, hk]
  unfold lookupCap lookupSlotForThread
  refine outsE_bind_err (outsE_bind_ok (outsE_lift (Outs.getsThe' t hg)) ?_)
  show Outs (ExceptT.run (resolveAddressBits (T.tcbCtable, toBl (8192 : BitVec 64)))) t _
  rw [hc]
  exact cerc_resolve_fail o t

/-- **`handle_recv` with a failing CAP lookup and a `Null` fault handler**: the current thread becomes `inactive`, the action `chooseNewThread`. -/
theorem cerc_handleRecv {t : State Z} {T : Tcb} {o : ObjRef} (hk : t.kheap t.curThread = some (.tcb T))
    (hc3 : tcbCnodeMap T (tcbCnodeIndex 3) = some Cap.nullCap) (hct : T.tcbCtable = .cnodeCap o 13 (bitsOfA 0 51))
    (hcap : T.tcbArch.tcbContext.userRegs cap_register = 8192) (hact : t.schedulerAction = .resumeCurThread) (b c : Bool) :
    Outs (handleRecv b c : SMonad Z Unit) t
      {((), {t with kheap := Function.update t.kheap t.curThread (some (.tcb (cefcI T))), schedulerAction := .chooseNewThread})} := by
  have hread : Outs (NonDet.liftM dataToCptr (asUser t.curThread (getRegister cap_register)) : SMonad Z _) t
      {(toBl (8192 : BitVec 64), t)} := by
    have e := asUser_getRegister_eqAD (σ := t) hk cap_register
    rw [hcap] at e
    unfold NonDet.liftM
    refine Outs.bind1 (a := (8192 : BitVec 64)) (s' := t) (fun x => by rw [e]) ?_
    exact Outs.pure' _ _
  have hlk := cerc_lookup_fail hk hct
  have hcf := outsE_handleE_err (h := NonDetE.throwError ∘ Fault.capFault (ofBl (toBl (8192 : BitVec 64))) true) hlk (outsE_throw _ _)
  unfold handleRecv
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) t) ?_
  refine Outs.bind1 hread ?_
  exact outsE_catch_err (outsE_bind_err hcf) (cefc_hf hk hc3 hact _)

end

/-! ### The entry body -/

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

/-- **The body of a syscall entry** (`kOpA (.syscall _ rep call)` at any extension). -/
abbrev cercBd (rep : Bool) (call : Syscall) : SMonad Z Unit := do
  let ct ← NonDet.gets fun k : State Z => k.curThread
  fl4SyscallFaultIP ct
  let _ ← ExceptT.run <| NonDetE.handleE (fl4HandleEvent rep (.syscallEvent call))
    (fun _ => withoutPreemption fl4PreemptionPathIrq)
  pure ()

theorem cerc_ip_id {s : State Z} {t : ObjRef} (hk : s.kheap t = some (.tcb (witTcbA cFail))) :
    Outs (fl4SyscallFaultIP t : SMonad Z Unit) s {((), s)} := by
  intro x
  rw [cefc_ipSub hk]
  have hr : Function.update (witRegs cFail) Register.faultIP (witRegs cFail Register.nextIP - 4) = witRegs cFail := by
    funext r
    by_cases h : r = Register.faultIP
    · subst h; simp [witRegs, rootRegsA]
    · rw [Function.update_of_ne h]
  have h1 : setReg (witTcbA cFail) faultRegister
      ((witTcbA cFail).tcbArch.tcbContext.userRegs nextInstructionRegister - 4) = witTcbA cFail := by
    simp only [setReg, setRegUc, archTcbContextSet, archTcbContextGet, faultRegister, nextInstructionRegister]
    rw [show (witTcbA cFail).tcbArch.tcbContext.userRegs = witRegs cFail from rfl, hr]
    first | done | rfl
  have hs : updK s t (.tcb (setReg (witTcbA cFail) faultRegister
      ((witTcbA cFail).tcbArch.tcbContext.userRegs nextInstructionRegister - 4))) = s := by
    rw [h1]
    show ({s with kheap := Function.update s.kheap t (some (.tcb (witTcbA cFail)))} : State Z) = s
    rw [Function.update_eq_self_iff.2 hk.symm]
  rw [hs]

/-- **The entry body at the pair's states**: one outcome, `cefcB`. -/
theorem cerc_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) (rep : Bool) (call : Syscall)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) :
    Outs (cercBd (Z := Z) rep call) s {((), cefcB (witTcbA cFail) s)} := by
  obtain ⟨-, hkh, -⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have hct0 : s.curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hct : (tsS s).curThread = specPtr (bwv RTb) := hct0
  have hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA cFail)) := by
    have := congrArg AbstractState.kheap hW
    rw [show s.kheap = (witSAc cFail wNow m sl uw).kheap from this]
    exact cerc_rt m
  have hk' : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA cFail)) := by rw [hct, hkh]; exact cerc_rt m
  have hact : (tsS s).schedulerAction = .resumeCurThread := (congrArg AbstractState.schedulerAction hW).trans rfl
  have hev : Outs (ExceptT.run (fl4HandleEvent rep (.syscallEvent call) : PMonad Z Unit)) s {(.ok (), cefcB (witTcbA cFail) s)} := by
    unfold fl4HandleEvent
    refine outsE_bind_ok (outsE_lift (cerc_ok O hsl hW)) ?_
    unfold NonDetE.whenE
    rw [if_pos rfl]
    have hh := cerc_handleRecv hk' cerc_hc3 cerc_ctable cerc_capReg hact
    rcases hc with rfl | rfl | rfl | rfl
    · exact outsE_lift (hh true true)
    · exact outsE_lift (hh false true)
    · exact outsE_lift (hh true false)
    · exact outsE_lift (hh false false)
  unfold cercBd
  refine Outs.bind1 (Outs.gets' _ s) ?_
  refine Outs.bind1 (cerc_ip_id (t := s.curThread) (by rw [hct0]; exact hk)) ?_
  refine Outs.bind1 (outsE_handleE_ok hev) ?_
  exact Outs.pure' _ _

end

/-! ### `DetEmb` and the two-run relation -/

section
variable {L : Type} {sl : U64} {uw : U64 → U64}

theorem cerc_equiv {aag : PASA L} {l : L} {mt mt' : U64}
    (hRE : ReadsEquiv aag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw)) :
    ReadsEquiv aag (cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt sl uw))))
      (cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt' sl uw)))) ∧
    AffectsEquiv aag l (cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt sl uw))))
      (cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt' sl uw)))) := by
  have r1 := (cere_reads_ts hRE.emb).write_same (specPtr (bwv RTb)) (NonArch.tcb (cefcI (witTcbA cFail)))
  have a1 := (cere_affects_ts hAE.emb).write_same (specPtr (bwv RTb)) (NonArch.tcb (cefcI (witTcbA cFail)))
  exact ⟨cefc_reads_upd r1 (specPtr (idleTA IB 0)) .resumeCurThread idleScPtr,
    cefc_affects_upd a1 (specPtr (idleTA IB 0)) .resumeCurThread idleScPtr⟩

/-- **`DetEmb` of an entry whose body has the exact outcome `cefcB s`**, for any extension (at `witSAc cFail`). -/
theorem cerc_detEmb (O : OpaqueWA) {m : U64} {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB (witTcbA cFail) s)}) (view : State Unit → Fl4TimerView) :
    DetEmb (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view) (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)))
      (witSAc cFail wNow m sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU : Outs (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view : SMonad Unit Unit) (witSAc cFail wNow m sl uw)
      (CfOut view m (cefcB (witTcbA cFail) (witSAc cFail wNow m sl uw))) :=
    Outs.bind1 (hb (witSAc cFail wNow m sl uw) rfl) (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) rfl) O.nd kLimitA view)
  have eD : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSAc cFail wNow m sl uw)) (CfOut (fun s => view (trunc s)) m (cefcB (witTcbA cFail) (emb (witSAc cFail wNow m sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSAc cFail wNow m sl uw)) rfl)
      (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) (s := emb (witSAc cFail wNow m sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow m sl uw))) with reprogramTimer := false},
      (eD _).2 ⟨((), cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow m sl uw)))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow m sl uw))) with machineState := ms'}) : State DetExt) with
        reprogramTimer := false},
      (eD _).2 ⟨((), {cefiSw (cefcB (witTcbA cFail) (emb (witSAc cFail wNow m sl uw))) with machineState := ms'}),
        Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

/-- **The `DetExt` two-run relation of such an entry.** -/
theorem cerc_hEV (O : OpaqueWA) {mt mt' : U64} {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSAc cFail wNow mt sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB (witTcbA cFail) s)})
    (hb' : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSAc cFail wNow mt' sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), cefcB (witTcbA cFail) s)})
    (aag : PASA L) (l : L) (hRE : ReadsEquiv aag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw)) (view view' : State Unit → Fl4TimerView) :
    ∀ x ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s))) (emb (witSAc cFail wNow mt sl uw))).1,
      ∀ y ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s))) (emb (witSAc cFail wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSAc cFail wNow mt sl uw)) (CfOut (fun s => view (trunc s)) mt (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSAc cFail wNow mt sl uw)) rfl)
      (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) (s := emb (witSAc cFail wNow mt sl uw)) rfl) O.nd kLimitA _)
  have eD₂ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s)) : SMonad DetExt Unit)
      (emb (witSAc cFail wNow mt' sl uw)) (CfOut (fun s => view' (trunc s)) mt' (cefcB (witTcbA cFail) (emb (witSAc cFail wNow mt' sl uw)))) :=
    Outs.bind1 (hb' (Z := DetExt) (emb (witSAc cFail wNow mt' sl uw)) rfl)
      (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) (s := emb (witSAc cFail wNow mt' sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨r₁, h₁⟩ := cefc_cfOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := cefc_cfOut_mr ((eD₂ y).1 hy)
  obtain ⟨hb1, ha1⟩ := cerc_equiv hRE hAE
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb1.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha1.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

end

/-! ### The closed pair -/

section
variable {sl : U64} {uw : U64 → U64}

/-- **The closed Rust-level two-run non-interference theorem of the receive family** (`Recv`, `NBRecv`, `Wait`, `NBWait`; cap-fault arm, no handler):
P3's `wit_recv_top` at both Rust stores `witSc cFail … mt` / `mt'`, `conf2_spec` at the policy `aagW` and label `mid`, `DetEmb` (`cerc_detEmb`) and `hEV`
(`cerc_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_recv_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep call)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep call)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  refine ⟨cerc_rust_ne h, cerc_refined _, cerc_refined _, cerc_reads, cerc_affects, ?_⟩
  obtain ⟨-, H₁⟩ := wit_recv_top (r := r) (mt := mt) (uw := uw) O hsl hr a ha number rep call hnum hc
  obtain ⟨-, H₂⟩ := wit_recv_top (r := r) (mt := mt') (uw := uw) O hsl hr a' ha' number rep call hnum hc
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z),
      s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState →
      Outs (cercBd (Z := Z) rep call) s {((), cefcB (witTcbA cFail) s)} := fun s hW => cerc_body O hsl hW rep call hc
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep call) (hb (m := mt)) _)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep call) (hb (m := mt')) _)
    (cerc_hEV O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep call) (hb (m := mt)) (hb (m := mt')) aagW Lb3.mid
      cerc_reads cerc_affects _ _)

/-- **`Recv`** (blocking, can reply) at the pair. -/
theorem witPair_recv_call_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysRecv) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysRecv)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysRecv)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysRecv)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysRecv)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ :=
  witPair_recv_closed O hsl hr h a a' ha ha' number rep .sysRecv hnum (Or.inl rfl)

/-- **`NBRecv`** at the pair. -/
theorem witPair_nbrecv_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysNBRecv) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBRecv)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBRecv)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysNBRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBRecv)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysNBRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBRecv)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ :=
  witPair_recv_closed O hsl hr h a a' ha ha' number rep .sysNBRecv hnum (Or.inr (Or.inl rfl))

/-- **`Wait`** at the pair. -/
theorem witPair_wait_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysWait) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysWait)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysWait)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysWait)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysWait)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ :=
  witPair_recv_closed O hsl hr h a a' ha ha' number rep .sysWait hnum (Or.inr (Or.inr (Or.inl rfl)))

/-- **`NBWait`** at the pair. -/
theorem witPair_nbwait_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysNBWait) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBWait)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBWait)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysNBWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBWait)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysNBWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBWait)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ :=
  witPair_recv_closed O hsl hr h a a' ha ha' number rep .sysNBWait hnum (Or.inr (Or.inr (Or.inr rfl)))

end

end

end Fl4ProofsA64.P4
