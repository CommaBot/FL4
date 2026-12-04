/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the timeout fault send of the current thread after the charge head**
(`SchedSRB … t`: `released_ipc_queues` at every TCB but the sender, whose SC is exhausted).

The send of a timeout fault of a sender with an SC (`EpFaultXferA.FaultOKA` excludes it: the transfer also writes
the sender's SC, `update_consumed`), from `SchedSRB` (lead ruling, option A):

* `RdExA.stepA`, `SchedSRB.blockExA`: `RdA.step` / `SchedSRA.block` for the relation excepting `p`; blocking `p`
  itself (a state outside `inClassR`) closes back to `SchedSRA`.
* `SRBtA`: `SchedSRB … t` with `t` runnable. **`schedOpsE0_srbA`**, **`schedFootE0_srbA`**, **`timeoutScOp_srbA`**: the
  dequeue, the transfer (with `update_consumed`) and the receiver's reply unlink under `SRBtA` (`SchedOpsE0A`,
  `SchedFootE0A`, `TimeoutScOpA`).
* `set_thread_state_blockBA` (the `Inactive` branch) and `reply_push_noDonate_BA` (the push branch): the sender
  blocked, from `SRBtA` to `IpcSchedRelA`.
* `doIpcTransfer_tmo_msA`, `specSendTailA_msA`: the timeout message goes to registers only.
* **`send_ipc_recv_tmoBA`**: the send to a waiting receiver (reply push or `Inactive`): one spec outcome, the
  relations, the write set, and the spec's machine state kept.

Named premises: [P] `hmax`, `htu` (as `ipcSchedOpsA`). New module.
-/
import Fl4ProofsA64.P3.EpFaultTmoA
import Fl4ProofsA64.P3.EpReplyPushA
import Fl4ProofsA64.P3.IpcScSendPushA
import Fl4ProofsA64.P3.IpcScEndpointPushSpecA
import Fl4ProofsA64.P3.IpcScEndpointPushProgramA
import Fl4ProofsA64.P3.IpcXferLoopA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.ScCancelYieldBA
import Fl4ProofsA64.P3.TcbRestartTailA
import Fl4ProofsA64.P3.SpecDetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

/-- `RdA.step` for `RdExA`. -/
theorem RdExA.stepA {σ σ' : State Unit} {p : ObjRef} (h : RdExA σ p) (hS : SStepA σ σ') (hb : NoBlockESc σ σ') :
    RdExA σ' p := by
  intro u y hu hy hcls
  obtain ⟨x, hx⟩ := hS.tcbBack u y hy
  rcases hb u x y hx hy with ⟨-, hc⟩ | ⟨-, -, hc | hc⟩ | ⟨e, -, -⟩
  · exact (h u x hu hx (hc hcls)).step hS hx
  · exact (h u x hu hx hc).step hS hx
  · exact hc.step hS hx
  · exfalso
    rcases hcls with hc | ⟨_, hc⟩ | ⟨_, _, hc, -⟩ | ⟨_, _, _, hc⟩ <;> rw [e] at hc <;> simp [runnable] at hc

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `SchedSRA.block` from `SchedSRB … p`, blocking `p` itself: `p` outside `inClassR` after, so `SchedSRA`. -/
theorem SchedSRB.blockExA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    {p : ObjRef} (H : SchedSRB st Z m κ s σ p) {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hW : ∀ a, W a → ¬ SReadA st Z m s σ a) (hS : SStepA σ σ')
    (hnq : (∀ d q, p ∉ σ.readyQueues d q) ∧ p ∉ σ.releaseQueue)
    (hk : ∀ u x y, σ.kheap u = some (.tcb x) → σ'.kheap u = some (.tcb y) → u ≠ p →
      y.tcbState = x.tcbState ∧ (inClassRSc y.tcbState y.tcbFault → inClassRSc x.tcbState x.tcbFault))
    {y : Tcb} (hy : σ'.kheap p = some (.tcb y)) (hc : ¬ inClassRSc y.tcbState y.tcbFault) :
    SchedSRA st Z m κ s' σ' := by
  have k : ∀ u, u ≠ p → (∃ x, σ.kheap u = some (.tcb x) ∧ runnable x.tcbState = true) →
      ∃ y, σ'.kheap u = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro u hu ⟨x, hx, hr⟩
    obtain ⟨y, hy, -⟩ := hS.tcb u x hx
    exact ⟨y, hy, by rw [(hk u x y hx hy hu).1]; exact hr⟩
  refine (H.stableExBA hw hW hS ⟨fun d q u hu => ?_, fun u hu => ?_⟩ ?_).toA_ncA hy hc
  · rw [hS.rq] at hu
    exact k u (fun e => hnq.1 d q (e ▸ hu)) (H.run.1 d q u hu)
  · rw [hS.rel] at hu
    exact k u (fun e => hnq.2 (e ▸ hu)) (H.run.2 u hu)
  · intro u y' hu hy' hcls
    obtain ⟨x, hx⟩ := hS.tcbBack u y' hy'
    exact (H.rdEx u x hu hx ((hk u x y' hx hy' hu).2 hcls)).step hS hx

end

end

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-! ## The spec's machine state: the timeout message goes to registers only -/

section Machine
open Fl4Spec

theorem getsThe_msA {α : Type} (f : State Unit → Option α) :
    NdMsA (Fl4Spec.NonDet.getsThe f : Fl4Spec.NonDet (State Unit) α) :=
  NdMsA.ro fun σ r h => (PresR.getsThe (R := @Eq (State Unit)) f σ r h).symm

theorem NdMsA.bpureA {α β : Type} {a : α} {f : α → Fl4Spec.NonDet (State Unit) β} (h : NdMsA (f a)) :
    NdMsA (Pure.pure a >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain rfl : x = (a, σ) := hx
  exact h σ r hr

theorem asUser_msA {α : Type} (t : ObjRef) (f : UserMonad α) : NdMsA (asUser (Z := Unit) t f) := by
  unfold asUser
  refine NdMsA.bind (getsThe_msA _) fun tcb => NdMsA.bpureA (NdMsA.bind (NdMsA.selectF _) fun x => ?_)
  obtain ⟨a, uc⟩ := x
  exact NdMsA.bpureA (NdMsA.bind (setObject_msA _ _) fun _ => NdMsA.pure _)

/-- `set_mrs` of a message that fits in the message registers writes no user memory. -/
theorem setMrs_short_msA (t : ObjRef) (buf : Option ObjRef) {msgs : List Message}
    (h : msgs.length ≤ msg_registers.length) : NdMsA (setMrs (Z := Unit) t buf msgs) := by
  unfold setMrs
  refine NdMsA.bind (getsThe_msA _) fun tcb =>
    NdMsA.bpureA (NdMsA.bpureA (NdMsA.bind (setObject_msA _ _) fun _ => NdMsA.bpureA ?_))
  rw [List.drop_eq_nil_of_le h]
  cases buf with
  | none => exact NdMsA.pure _
  | some p =>
    refine NdMsA.bind ?_ (fun _ => NdMsA.pure _)
    cases List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1)) <;>
      exact NdMsA.pure _

theorem schedContextUpdateConsumed_msA (sc : ObjRef) : NdMsA (schedContextUpdateConsumed (Z := Unit) sc) := by
  have w : ∀ v, NdMsA (updateSchedContext (Z := Unit) sc v) := fun v σ r hr => by
    obtain ⟨y, n, -, e⟩ := updateSchedContext_memA sc v hr
    rw [e]
  unfold schedContextUpdateConsumed
  refine NdMsA.bind (fun σ r hr => by rw [← getSchedContext_eqPres sc σ r hr]) fun y => NdMsA.bpureA ?_
  split_ifs <;> exact NdMsA.bind (w _) fun _ => NdMsA.pure _

theorem makeFaultMsg_tmo_msA (b : Data) (t : ObjRef) (σ : State Unit) (r : (Data × List Data) × State Unit)
    (hr : r ∈ (makeFaultMsg (Z := Unit) (.timeout b) t σ).1) :
    r.2.machineState = σ.machineState ∧ r.1.2.length ≤ 2 := by
  simp only [makeFaultMsg] at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have e : σ = x.2 := PresR.getsThe (R := @Eq (State Unit)) _ σ x hx
  cases hs : x.1.tcbSchedContext with
  | none =>
    rw [hs] at hr
    obtain rfl : r = ((5, [b]), x.2) := hr
    exact ⟨by rw [← e], by simp⟩
  | some sc =>
    rw [hs] at hr
    obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
    obtain rfl : r = ((5, b :: wordsFromTime c.1), c.2) := hr
    exact ⟨(schedContextUpdateConsumed_msA sc x.2 c hc).trans (by rw [← e]), by simp [wordsFromTime]⟩

/-- The transfer of a timeout fault keeps the spec's machine state. -/
theorem doIpcTransfer_tmo_msA {σ τ : State Unit} {t d : ObjRef} {x xd : Tcb} {b : Data}
    (hk : σ.kheap t = some (.tcb x)) (hkd : σ.kheap d = some (.tcb xd)) (hf : x.tcbFault = some (.timeout b))
    {ep : Option ObjRef} {badge : Badge} {g : Bool}
    (hT : doIpcTransfer (Z := Unit) t ep badge g d σ = ({((), τ)}, False)) : τ.machineState = σ.machineState := by
  have e : doIpcTransfer (Z := Unit) t ep badge g d σ =
      doFaultTransfer (Z := Unit) badge t d (ipcBufOfA true xd) σ := by
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eqA hkd true), nd_bind_one (threadGet_eq _ hk), hf]
  have hr : ((), τ) ∈ (doFaultTransfer (Z := Unit) badge t d (ipcBufOfA true xd) σ).1 := by
    rw [← e, hT]; exact Set.mem_singleton _
  unfold doFaultTransfer at hr
  rw [nd_bind_one (threadGet_eq _ hk), hf] at hr
  dsimp only at hr
  rw [nd_pure_bind'] at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨m1, l1⟩ := makeFaultMsg_tmo_msA b t σ y hy
  obtain ⟨⟨label, msg⟩, σy⟩ := y
  have rest : NdMsA (setMrs (Z := Unit) d (ipcBufOfA true xd) msg >>= fun sent =>
      setMessageInfo (Z := Unit) d ⟨sent, 0, 0, label⟩ >>= fun _ =>
        asUser (Z := Unit) d (setRegister badge_register badge)) :=
    NdMsA.bind (setMrs_short_msA d _ (le_trans l1 (by decide))) fun _ =>
      NdMsA.bind (asUser_msA _ _) fun _ => asUser_msA _ _
  exact (rest σy _ hr).trans m1

theorem specSendTailA_msA (d : ObjRef) : NdMsA (specSendTailA d) := by
  have sw : NdMsA (possibleSwitchTo (Z := Unit) d) := fun σ r hr => by
    have h := (possibleSwitchTo_memA d hr).1.1
    have h' := congrArg (fun k : State Unit => k.machineState) h
    exact h'.trans rfl
  have rc : ∀ o, NdMsA (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true)) := fun o σ r hr => by
    have h := (ifCondRefillUnblockCheck_refK o (some false) (some true) σ r hr).1
    have h' := congrArg (fun k : State Unit => k.machineState) h
    exact h'.trans rfl
  unfold specSendTailA getTcbObjRef
  refine NdMsA.bind (fun σ r hr => by rw [← threadGet_eqPres _ d σ r hr]) fun o => NdMsA.bind ?_ fun _ => sw
  rw [test_eq_assertA]
  exact rc o

end Machine

/-- One outcome and no failure: the outcome set is that outcome. -/
theorem nd_singleton_of_detA {σ α : Type} {m : Fl4Spec.NonDet σ α} {s : σ} {x : α × σ} (hd : Det.DetAt m s)
    (hf : ¬ (m s).2) (hx : x ∈ (m s).1) : m s = ({x}, False) :=
  Prod.ext (Set.ext fun y => ⟨fun hy => Set.mem_singleton_iff.2 (hd y x hy hx),
    fun hy => (Set.mem_singleton_iff.1 hy) ▸ hx⟩) (eq_false hf)

theorem det_specSendTailA (d : ObjRef) : Det.Det (specSendTailA d) := by
  unfold specSendTailA getTcbObjRef
  exact Det.det_bind (Det.det_threadGet _ _) fun _ =>
    Det.det_bind (Det.det_ifCondRefillUnblockCheck _ _ _) fun _ => Det.det_possibleSwitchTo _

variable (st) in
/-- The relation between the dequeue and the sender's block: `SchedSRB … t`, `t` runnable. -/
def SRBtA (Z : XSetsA) (m : McState) (κ : U64 → U64) (t : U64) (s : S) (σ : State Unit) : Prop :=
  SchedSRB st Z m κ s σ (specPtr t) ∧ ∀ x, σ.kheap (specPtr t) = some (.tcb x) → runnable x.tcbState = true

theorem schedOpsE0_srbA (P : IpcSchedPlacementA Z.th N E R Bf) (t : U64) :
    SchedOpsE0A st Z.T E R Bf (SRBtA st Z m κ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s s' σ σ' ⟨H, hr⟩ hw hs hb
    have hS := endpSchedStep hs
    refine ⟨H.stableExBA hw (fun _ h => endpWriteOffRead H.toSchedSRN P h) hS (H.run.step hS hb)
      (H.rdEx.stepA hS hb), fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hS.tcbBack _ y hy
    exact NoBlockESc.run_keep hb hx hy (hr x hx)
  · rintro s σ u hRel ⟨H, hr⟩ _
    refine WP.spec_mono (schedule_tcb_exA H u (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨hw, H'⟩
    have swB : MWrA (st := st) Z m σ s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
      Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
    refine ⟨fun b hb hf => hw.mem_eq hb (fun eq => endpFootOffWrite H.toSchedSRN P hf (eq.symm ▸ swB)), H',
      fun y hy => hr y (by rwa [stsAct_kheap] at hy)⟩
  · rintro s σ u x e r d ⟨H, hr⟩ hk hst
    have hne : u ≠ specPtr t := fun h => by
      subst h
      have := hr x hk
      rw [hst] at this
      cases this
    exact H.rdEx u x hne hk (Or.inr (Or.inr (Or.inr ⟨e, r, d, hst⟩)))

theorem schedFootE0_srbA (t : U64) :
    SchedFootE0A st Z.T E R Bf (SRBtA st Z m κ t) (fun σ s => MWrA (st := st) Z m σ s) := by
  refine ⟨fun hz hk h => mwr_back rfl rfl hz hk h, ?_⟩
  rintro s σ u hRel ⟨H, -⟩ _
  refine WP.spec_mono (schedule_tcb_exA H u (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
  rintro s' ⟨hw, -⟩
  have swB : MWrA (st := st) Z m σ s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
    Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
  exact hw.mono fun b hb => hb ▸ swB

/-- `timeoutScOpA_of_sched` for `SRBtA` (`SchedSRB.scObjBA`). -/
theorem timeoutScOp_srbA (P : IpcSchedPlacementA Z.th N E R Bf) (t : U64)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    TimeoutScOpA st ar Z.T E R Bf (SRBtA st Z m κ t)
      (fun u => ∀ c < fl4A64Platform.numNodes, specPtr u ≠ m.idleThreadOf c) := by
  constructor
  rintro s a σ u _ ⟨H, hr⟩ hu hni h0
  obtain ⟨x0, hx0, hp0⟩ := H.sch.tcb u hu
  have hname : scNameA m (L.mem s (scA u)) = specPtr (L.mem s (scA u)) :=
    H.inv.scName_of_notIdle hx0 (by rw [hp0]; unfold optScA; rw [if_neg h0]; rfl) hni
  have hc := H.rest.scMem u hu h0
  have hup := updateConsumedWith_genA (Rel := fun s' σ' => SchedSRB st Z m κ s' σ' (specPtr t)) H.toSchedSRN a hc
    (fun hk hw hx' e1 e2 e3 e4 hcc => H.scObjBA hc hk hw hx' e1 e2 e3 e4 hcc) maxTicksToUs ticksToUs hmax (htu a)
  simp only [schedContextUpdateConsumedWith_eq_l4v] at hup
  refine WP.spec_mono hup ?_
  rintro r ⟨y, n, v, hky, hspec, _, hw, H'⟩
  have hwk : ∀ y2 n2, σ.kheap (specPtr (L.mem s (scA u))) = some (.schedContext y2 n2) → WritesIn st s r.2
      (fun b => (L.mem s (scA u)).val ≤ b.val ∧ b.val < (L.mem s (scA u)).val + 2 ^ (n2 + minSchedContextBits)) := by
    intro y2 n2 h2
    rw [← hname, hky] at h2
    cases h2
    exact hw
  let p := scNameA m (L.mem s (scA u))
  let σ' := updKSc σ p (.schedContext { y with scConsumed := v.bv } n)
  have hkeep : ∀ q o, σ.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → σ'.kheap q = some o := by
    intro q o hq ho
    have hne : q ≠ p := by
      intro eq
      change σ.kheap p = _ at hky
      rw [eq, hky] at hq
      cases hq
      exact ho y n rfl
    simp [σ', updKSc, hne, hq]
  have hview : KView σ σ' := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · exact fun q z hz => hkeep q _ hz (by intro z k e; cases e)
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl⟩
    · exact fun q z hz => ⟨z, hkeep q _ hz (by intro z k e; cases e), rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨σ', ?_, ?_, hview, ⟨H', fun z hz => ?_⟩, hwk⟩
  · rw [← hname]; exact hspec
  · intro w hwA hwE
    exact hw.2.2 w hwA (fun hwSc => endpFootOffWrite H.toSchedSRN P hwE
      (Or.inl ⟨_, H.rest.scMem u hu h0, y, n, hky, hwSc⟩))
  · have hz0 : σ.kheap (specPtr t) = some (.tcb z) := by
      by_cases e : specPtr t = p
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    exact hr z hz0

/-- `set_thread_state_blockA` (with `set_thread_state_block_fpA`'s write set) of the excepted thread `t` set
`Inactive`, from `SchedSRB … t` to `IpcSchedRelA`. -/
theorem set_thread_state_blockBA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) (s : S)
    (σ : State Unit) (hR : EpStateRel Z.T E R Bf (L.mem s) σ) {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t))
    (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hNQ : NotQueued σ (specPtr t)) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      EpStateRel Z.T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      IpcSchedRelA st Z m κ s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      WritesIn st s s' (fun b => b = stA t ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel PE s σ hR ht hk hq .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
  have hk1 : (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })).kheap (specPtr t) =
      some (.tcb { x with tcbState := .inactive }) := by rw [updK_kheap, Function.update_self]
  have hSR1 : IpcSchedRelA st Z m κ (L.wr s (stA t) sched.TS_INACTIVE)
      (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) :=
    ⟨Z.Q, Z.R, H.blockExA hW1 (fun _ h => endpWriteOffRead H.toSchedSRN P h) (endpSchedStep hS1) hNQ
      (fun u x' y' h1 h2 hu => by
        rw [updK_kheap, Function.update_of_ne hu, h1] at h2
        injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩)
      hk1 (by simp [inClassRSc, runnable])⟩
  have hw1 : WritesIn st s (L.wr s (stA t) sched.TS_INACTIVE) (fun b => b = stA t) :=
    writesIn_wr (a_st (PE.tcb t ht)).1
  refine WP.spec_mono (WP.spec_and (O.scheduleTcb _ _ t hR1 hSR1 ht) (F.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hw⟩
  exact ⟨hR1.frame PE hf (KView.stsAct' _ _), hS,
    (WritesIn.trans (st := st) hw1 hw).mono fun b h => h.imp id (F.back (ssz_updK_tcb σ _ _) hw1.1)⟩

/-- The non-donating `reply_push` of the excepted thread `t`: the reply linked, `t` blocked on it, from `SRBtA … t` to
`IpcSchedRelA`. -/
theorem reply_push_noDonate_BA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) (s : S) (a : A)
    (σ : State Unit) (hR : EpStateRel Z.T E R Bf (L.mem s) σ) {t d r : U64} (hSR : SRBtA st Z m κ t s σ)
    (ht : t ∈ Z.T) (hd : d ∈ Z.T) (hr : r ∈ R) {x : Tcb} {xr : Reply}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr t)) :
    ipc.reply_push st ar s a t d r false ⦃ out => out.2 = a ∧ ∃ σ',
      σ' = stsAct (updK (updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr t) })) (specPtr t)
        (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t) ∧
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      WritesIn st s out.1 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have O0 := schedOpsE0_srbA (st := st) (m := m) (κ := κ) P t
  obtain ⟨xd, hkd, _⟩ := hR.tcb d hd
  have htr := kheap_ne hk hkr (by intro o e f; rw [← e] at f; cases f)
  let σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr t) })
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := by
    simp [σ1, htr, hk]
  have hEp1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    by_cases h : specPtr e = specPtr r
    · simp [σ1, h] at hz
    · exact hEp e he z (by simpa [σ1, h] using hz)
  have hsp : replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ =
      ({((), stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t))},
        False) := by
    unfold replyPush
    rw [nd_bind_one (getTcbObjRef_eq _ hk), nd_bind_one (getTcbObjRef_eq _ hkd),
      nd_bind_one (setReplyTcb_eq _ hkr), nd_bind_one (setThreadState_eq _ hkt1)]
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, σ1]
  unfold ipc.reply_push
  refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s t) ?_
  rintro sc _
  have haR := a_rtcb PE hr
  have hW1 : WritesIn st s (L.wr s (rTcbA r) t) (fun b => b = rTcbA r) := writesIn_wr haR.1
  have hl : obj.Reply.set_tcb st r s t ⦃ s1 => s1 = L.wr s (rTcbA r) t ∧
      EpStateRel Z.T E R Bf (L.mem s1) σ1 ∧ SRBtA st Z m κ t s1 σ1 ⦄ :=
    WP.spec_mono (WP.spec_and (obj.Reply.set_tcb.spec (L := L) s r t) (linkReplyA O0 PE hR hSR ht hr hkr))
      fun _ h => ⟨h.1, h.2⟩
  refine WP.spec_bind hl ?_
  rintro s1 ⟨hs1, hR1, hS1⟩
  have hz1 : SSzA σ σ1 := ssz_updK_reply _ _ _
  have hk1 : L.ksb s1 = L.ksb s := by rw [hs1]; exact hW1.1
  have hw1 : WritesIn st s s1 (fun b => b = rTcbA r) := by rw [hs1]; exact hW1
  have htA := PE.tcb t ht
  have hs := a_st htA
  have hra := a_reply htA
  have hb : sched.set_blocked_on_reply st s1 t r ⦃ s2 =>
      EpStateRel Z.T E R Bf (L.mem s2)
        (stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      IpcSchedRelA st Z m κ s2
        (stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      WritesIn st s1 s2 (fun b => b = stA t ∨ b = tReplyA t ∨ MWrA (st := st) Z m σ1 s1 b) ⦄ := by
    unfold sched.set_blocked_on_reply
    refine WP.spec_bind (obj.Tcb.set_state.spec (L := L) s1 t _) ?_
    rintro s2 rfl
    refine WP.spec_bind (obj.Tcb.set_reply_obj.wr (L := L) _ t r) ?_
    rintro s3 rfl
    obtain ⟨hAgree, hFields, hst, hrep, hW⟩ := blockOnReplyWrites (st := st) PE (s := s1) (r := r) ht
    have hwn : WritesIn st s1 (L.wr (L.wr s1 (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)
        (fun b => b = stA t ∨ b = tReplyA t) :=
      (WritesIn.trans (st := st) (writesIn_wr (st := st) (s := s1) (v := sched.TS_BLOCKED_ON_REPLY) hs.1)
        (writesIn_wr (st := st) (v := r) hra.1)).mono fun _ h => h
    let y : Tcb := { x with tcbState := .blockedOnReply (specPtr r) }
    have hX : TcbRelE R (L.mem (L.wr (L.wr s1 (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)) t y := by
      refine (hR1.at_tcb ht hkt1).restateA (PE.tcb t ht) hFields rfl rfl rfl rfl hst ?_ ?_ ?_ ?_
      · intro e h
        cases h
      · intro e d h
        cases h
      · intro e r d h
        cases h
      · intro r' h
        cases h
        rw [hrep]
    have hRel := hR1.upd_tcb PE ht y hAgree (Or.inl hEp1) hX
    have hy : (updK σ1 (specPtr t) (.tcb y)).kheap (specPtr t) = some (.tcb y) := by
      rw [updK_kheap, Function.update_self]
    have hS : IpcSchedRelA st Z m κ (L.wr (L.wr s1 (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)
        (updK σ1 (specPtr t) (.tcb y)) :=
      ⟨Z.Q, Z.R, hS1.1.blockExA hW (fun _ h => endpWriteOffRead hS1.1.toSchedSRN P h)
        (endpSchedStep (EpStep.tcb hkt1 y.tcbState x.tcbArch)) hQ
        (fun p x' y' h0 h1 hp => by
          rw [updK_kheap, Function.update_of_ne hp, h0] at h1
          cases h1
          exact ⟨rfl, id⟩) hy (by simp [y, inClassRSc, runnable])⟩
    refine WP.spec_mono (WP.spec_and (O.scheduleTcb _ _ _ hRel hS ht) (F.scheduleTcb _ _ _ hRel hS ht)) ?_
    rintro s4 ⟨⟨hf, hnew⟩, hw⟩
    refine ⟨hRel.frame PE hf (KView.stsAct' _ _), hnew,
      (WritesIn.trans (st := st) hwn hw).mono fun b h => ?_⟩
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (F.back (ssz_updK_tcb σ1 _ _) hwn.1 h))
  refine WP.spec_bind hb ?_
  rintro s2 ⟨hR2, hS2, hw2⟩
  have hw02 : WritesIn st s s2 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ MWrA (st := st) Z m σ s b) :=
    (WritesIn.trans (st := st) hw1 hw2).mono fun b h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (F.back hz1 hk1 h)))
  have done : ∀ out : S × A, out = (s2, a) → out.2 = a ∧ ∃ σ',
      σ' = stsAct (updK σ1 (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t) ∧
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      WritesIn st s out.1 (fun b => b = rTcbA r ∨ b = stA t ∨ b = tReplyA t ∨ MWrA (st := st) Z m σ s b) := by
    rintro _ rfl
    exact ⟨rfl, _, rfl, hsp, hR2, hS2, hw02⟩
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro b hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s2 d) ?_
    rintro dsc _
    split_ifs <;> exact (WP.spec_ok _).2 (done _ rfl)
  · exact (WP.spec_ok _).2 (done _ rfl)

set_option maxHeartbeats 1000000 in
/-- **The timeout fault send to a waiting receiver, from `SchedSRB … t`** (module docstring): the timeout fault sender `t` is excepted from
`released_ipc_queues` until it blocks (reply push or `Inactive`).

Case selectors: `hf` / `hsc0` (a timeout fault and an SC), `hni` (the SC is not an idle SC), `hon` (the receiver is
on the current core). [P] `hmax`, `htu`. -/
theorem send_ipc_recv_tmoBA {s : S} {σ : State Unit} (a : A)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ)
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr blk : Bool) {bd : Word} (hf : xt.tcbFault = some (.timeout bd))
    (hni : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c) (hsc0 : L.mem s (scA t) ≠ 0#u64)
    (hsc : xt.tcbSchedContext = some (specPtr (L.mem s (scA t)))) {y : SchedContext} {n : Nat}
    (hky : σ.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n)) :
    endpoint.send_ipc st ar s a blk false badge g gr false t e ⦃ out => out.2 = a ∧
      ∃ σ', sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ∧ σ'.machineState = σ.machineState ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have O0 := schedOpsE0_srbA (st := st) (m := m) (κ := κ) P t
  have F0 := schedFootE0_srbA (st := st) (Z := Z) (m := m) (κ := κ) (E := E) (R := R) (Bf := Bf) t
  have hTO := timeoutScOp_srbA (st := st) (ar := ar) (m := m) (κ := κ) P t hmax htu
  have hSR : SRBtA st Z m κ t s σ := ⟨H, fun x hx => by rw [hkt] at hx; cases hx; exact hRun.1⟩
  have hscT : xt.tcbSchedContext = optScA m (L.mem s (scA t)) := by
    obtain ⟨y0, hy0, hs0⟩ := H.sch.tcb t ht
    exact (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hkt.symm.trans hy0)))).trans hs0
  have hnb : tsCode xt.tcbState ≠ 3 := (runnable_codeA hRun.1).1
  have hth := (H.thT t).2 ht
  have hdh := (H.thT d).2 hd
  obtain ⟨hst2, xs, hxs0, hq, hQ, hB⟩ := HE.at_ep he hk
  obtain ⟨d', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : d = d' := specPtr_inj hd'
  subst hdd
  have hda := PE.tcb d hd
  have hxd := HE.at_tcb hd hkd
  have hxt := HE.at_tcb ht hkt
  have hd3 : (L.mem s (stA d)).val = 3 := (hB d (by simp)).1
  have hdb : L.mem s (tBlockA d) = e := (hB d (by simp)).2
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (hxd.st.symm.trans hd3)
  have he' : e' = specPtr e := by
    have := hxd.blk e' (by rw [hstd]; rfl); rw [hdb] at this; exact this.symm
  subst he'
  have htd : t ≠ d := by intro h; subst h; exact hnb (hxt.st.symm.trans hd3)
  have hde : specPtr d ≠ specPtr e := kheap_ne hkd hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  have hdw : specPtr d ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkd; cases hkd
  have htw : specPtr t ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkt; cases hkt
  have hwe : specPtr (L.mem s (scA t)) ≠ specPtr e := fun h => by rw [h, hk] at hky; cases hky
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq, hst2] at hst0
  subst hst0
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.1]; decide)]
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = d := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  -- the dequeue
  have hdq : specPtr d ∈ (Endpoint.recvEP (specPtr d :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw PE s σ HE he hk hdq)
    (ep_dequeue_full PE s he d (d :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
  have hS1 := O0.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  set σ1 := updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) with hσ1
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by rw [hσ1, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd1 : σ1.kheap (specPtr d) = some (.tcb xd) := by rw [hσ1, updK_kheap, Function.update_of_ne hde, hkd]
  have hky1 : σ1.kheap (specPtr (L.mem s (scA t))) = some (.schedContext y n) := by
    rw [hσ1, updK_kheap, Function.update_of_ne hwe, hky]
  have hsc1 : L.mem s1 (scA t) = L.mem s (scA t) :=
    hW1.2.2 _ (field_aligned (PE.tcb t ht) (by simp) (by simp))
      (not_ew_offA PE ht (K := 3464#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  have hmem : ∀ z, IsSlotA Z.th z → L.mem s1 z = L.mem s z ∧
      L.mem s1 (core.num.U64.wrapping_add z 8#u64) = L.mem s (core.num.U64.wrapping_add z 8#u64) := by
    intro z hz
    have hal : Aligned z := by have := (IsSlotA.al32 hPl hz).1; unfold Aligned; omega
    exact ⟨hW1.2.2 z hal (hoff z hz).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff z hz).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.recvEP (specPtr d :: q)) (specPtr d))
  have hC1 : BufCover st Z.T Bf s1 σ1 :=
    BufCover.ewA PE hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, hσ1, updK_kheap, Function.update_self] at hx; cases hx
      rwa [hσ1, updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1 :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  -- the transfer
  have hfr1 := (hR1.at_tcb ht hkt1).faultR
  unfold FaultRel at hfr1
  rw [hf] at hfr1
  have htr : ipc.do_ipc_transfer st ar s1 a t e badge g d ⦃ s2 => ∃ σ2,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d) σ1 = ({((), σ2)}, False) ∧
      EpStateRel Z.T E R Bf (L.mem s2) σ2 ∧ SRBtA st Z m κ t s2 σ2 ∧
      (∃ s0, FootEq Z.T E R Bf (L.mem s1) (L.mem s0) ∧ WritesIn st s0 s2 (EWrite Z.T E R Bf) ∧
        WritesIn st s1 s0 (fun b => (L.mem s1 (scA t)).val ≤ b.val ∧
          b.val < (L.mem s1 (scA t)).val + 2 ^ (n + minSchedContextBits)) ∧
        Agree (L.mem s0) (L.mem s2) (fun b => ¬ RcvRegA d b ∧ ¬ BufW Bf b)) ∧
      (σ2.readyQueues = σ1.readyQueues ∧ σ2.releaseQueue = σ1.releaseQueue ∧ σ2.idleThread = σ1.idleThread ∧
        σ2.schedulerAction = σ1.schedulerAction) ∧
      (∃ y', σ2.kheap (specPtr (L.mem s1 (scA t))) = some (.schedContext y' n)) ∧
      (∀ p, p ≠ specPtr d → p ≠ specPtr (L.mem s1 (scA t)) → σ2.kheap p = σ1.kheap p) ∧
      ∃ x', σ2.kheap (specPtr d) = some (.tcb x') ∧ x' = { xd with tcbArch := x'.tcbArch } ⦄ := by
    have hspec : doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d) σ1 =
        doFaultTransfer (Z := Unit) badge.bv (specPtr t) (specPtr d) (ipcBufOfA true xd) σ1 := by
      unfold doIpcTransfer
      rw [nd_bind_one (lookupIpcBuffer_eqA hkd1 true), nd_bind_one (threadGet_eq _ hkt1), hf]
    unfold ipc.do_ipc_transfer
    refine WP.spec_bind (lookup_buf_full s1 σ1 hSt1 hdh hd hkd1 hC1 (hNative.ewA PE hW1) true) ?_
    rintro rbw ⟨hrw0, hrwB⟩
    step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
    have hft0 : ¬ ft = fl4_abi.consts.fault.NullFault := by
      intro h
      have : L.mem s1 (tFaultA t) = 0#u64 := by rw [← hft, h]; unfold fl4_abi.consts.fault.NullFault; rfl
      rw [(hR1.at_tcb ht hkt1).fault0.1 this] at hf; cases hf
    rw [if_neg hft0]
    refine WP.spec_mono (do_fault_transfer_timeoutScA hTO O0 PE s1 a σ1 hR1 hS1 ht hd htd hkt1 hkd1 hf
      (by rw [hsc1]; exact hsc) hni (by rw [hsc1]; exact hsc0) (by rw [hsc1]; exact hky1)
      (buf_caseA hrw0 hrwB) badge) ?_
    rintro s2 ⟨σ2, h1, b1, b2, ⟨s0, c1, c2, c3, c4⟩, ⟨q1, q2, q3, q4⟩, b5, b6, b7⟩
    exact ⟨σ2, hspec.trans h1, b1, b2, ⟨s0, c1, c2, c3, c4⟩, q1, q2, q3, q4, b5, b6, b7⟩
  refine WP.spec_bind htr ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨s0, -, hW2, hWsc, hAg⟩, ⟨hq1', hq2', hq3', hq4'⟩, ⟨y', hky2⟩, hfr2, x2, hkd2, hx2⟩
  rw [hsc1] at hky2 hfr2 hWsc
  have hm2 : σ2.machineState = σ.machineState := by
    have h := doIpcTransfer_tmo_msA (σ := σ1) (τ := σ2) (t := specPtr t) (d := specPtr d) hkt1 hkd1 hf hT
    have e : σ1.machineState = σ.machineState := by rw [hσ1]; rfl
    exact h.trans e
  have hscF : ∀ b : U64, (L.mem s (scA t)).val ≤ b.val ∧
      b.val < (L.mem s (scA t)).val + 2 ^ (n + minSchedContextBits) → MWrA (st := st) Z m σ s b := by
    intro b hb
    have hname : scNameA m (L.mem s (scA t)) = specPtr (L.mem s (scA t)) := by
      have h := hscT.symm.trans hsc
      rw [optScA, if_neg hsc0] at h
      exact Option.some.inj h
    exact Or.inl ⟨_, H.rest.scMem t ht hsc0, y, n, by rw [hname]; exact hky, hb⟩
  have hfp : WritesIn st s s2 (DonFpA st Z m R Bf σ s t e d) := by
    refine ⟨hW2.1.trans (hWsc.1.trans hW1.1), hW2.2.1.trans (hWsc.2.1.trans hW1.2.1), fun b hb hn => ?_⟩
    have a1 : L.mem s2 b = L.mem s0 b := hAg b hb
      ⟨fun h => hn (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))),
        fun h => hn (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h)))))⟩
    have a2 : L.mem s0 b = L.mem s1 b := hWsc.2.2 b hb fun h => hn (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (hscF b h))))))
    have a3 : L.mem s1 b = L.mem s b := hQA b hb ⟨fun h => hn (Or.inl (Or.inl (Or.inl h))),
      fun ⟨w, hw, hl⟩ => hn (Or.inl (Or.inl (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩))))⟩
    exact a1.trans (a2.trans a3)
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb xt) := by rw [hfr2 _ htd' htw, hkt1]
  have hst2' : x2.tcbState = .blockedOnReceive (specPtr e) rep dd := by rw [hx2]; exact hstd
  have hdb1 : L.mem s1 (tBlockA d) = e := by rw [hA1 _ (a_blk hda).1 ⟨d, hd, (a_blk hda).2⟩, hdb]
  have hk1e : σ1.kheap (specPtr e) = some (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) := by
    rw [hσ1, updK_kheap, Function.update_self]
  have hq1 := dequeued_not_queued hR1 he hdb1 hk1e
    (epDeq_not_mem (z := .recvEP (specPtr d :: q)) (xs := d :: xs') (by rw [hq']; rfl) hQ.nodup d)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr d := by intro h; rw [h, hkd2] at hz; cases hz
    have hnw : specPtr e'' ≠ specPtr (L.mem s (scA t)) := by intro h; rw [h, hky2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne hnw] at hz)
  have hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d) := by
    intro r hr
    obtain ⟨xr, hkr, hb⟩ := hrep xd hkd _ _ _ (by rw [hstd, hr])
    have hre : r ≠ specPtr e := fun h => by rw [h, hk] at hkr; cases hkr
    have hrd : r ≠ specPtr d := fun h => by rw [h, hkd] at hkr; cases hkr
    have hrw : r ≠ specPtr (L.mem s (scA t)) := fun h => by rw [h, hky] at hkr; cases hkr
    exact ⟨xr, by rw [hfr2 _ hrd hrw, hσ1, updK_kheap, Function.update_of_ne hre, hkr], hb⟩
  have hK2 : SchedKeepA σ σ2 :=
    ⟨hq1'.trans rfl, hq2'.trans rfl, hq3'.trans rfl, Or.inl (hq4'.trans rfl)⟩
  have hz2 : SSzA σ σ2 := by
    intro p z k hz
    by_cases hpw : p = specPtr (L.mem s (scA t))
    · rw [hpw, hky2] at hz
      cases hz
      exact ⟨y, by rw [hpw]; exact hky⟩
    have hpd : p ≠ specPtr d := fun h => by rw [h, hkd2] at hz; cases hz
    rw [hfr2 p hpd hpw, hσ1, updK_kheap, Function.update_apply] at hz
    split_ifs at hz
    · cases hz
    · exact ⟨z, hz⟩
  -- the reply word and the unlink
  change sendRecvAfterTransferA (st := st) (ar := ar) s2 a t d false g gr false ⦃ _ ⦄
  unfold sendRecvAfterTransferA
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hd hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (WP.spec_and
    (send_recv_replyA O0 F0 PE hS2 hR2 hS2 (WritesIn.refl _ _) (EpStep.refl _) hd (fun _ _ => rfl) htd' hkt2 hkd2 hkd2
      hst2' hst2' hrr hq2 i hi)
    (send_recv_reply_fpA O0 F0 PE hS2 hR2 (WritesIn.refl _ _) (EpStep.refl _) hd (fun _ _ => rfl) htd' hkd2 hkd2
      hst2' hst2' hrr hq2 i hi)) ?_
  rintro s3 ⟨⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, -⟩, hw3⟩
  have hzσ3 : SSzA σ σ3 := hz2.trans hz3
  have hm3 : σ3.machineState = σ.machineState := by
    refine Eq.trans ?_ hm2
    cases hr : rep with
    | none =>
      rw [hr] at hU
      have e : σ3 = σ2 := (nd_one_injA (hU.symm.trans
        (show Fl4Spec.NonDet.maybeM (replyUnlinkTcb (Z := Unit) (specPtr d)) none σ2 = ({((), σ2)}, False) from rfl))).2
      rw [e]
    | some r =>
      obtain ⟨xr, hkr, hb⟩ := hrr r hr
      rw [hr] at hU hst2'
      have e := (nd_one_injA ((show replyUnlinkTcb (Z := Unit) (specPtr d) r σ2 = ({((), σ3)}, False) from hU).symm.trans
        (replyUnlinkTcb_eq hkr hb hkd2 hst2'))).2
      have e5 : ∀ (τ : State Unit) (p p' : ObjRef) (o o' : KernelObject),
          (stsAct (updK (updK τ p o) p' o') p').machineState = τ.machineState := fun τ p p' o o' => by
        rw [stsAct_ms]; rfl
      rw [e, e5]
  have hw03 : WritesIn st s s3 (DonFpA st Z m R Bf σ s t e d) :=
    (WritesIn.trans (st := st) hfp hw3).mono fun b h => by
      rcases h with h | h | h | h
      · exact h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz2 hfp.1 h)))))
  have hRun3 := hRun.keep (hK2.trans hK3)
  have hf0 : L.mem s3 (tFaultA t) ≠ fl4_abi.consts.fault.NullFault := by
    intro h
    unfold fl4_abi.consts.fault.NullFault at h
    rw [(hR3.at_tcb ht hkt3).fault0.1 h] at hf; cases hf
  have hfne : xt.tcbFault ≠ none := by rw [hf]; simp
  by_cases hpush : (g = true ∨ gr = true) ∧ rep ≠ none
  · -- the reply push
    obtain ⟨hg, hrep0⟩ := hpush
    obtain ⟨r0, hr0⟩ := Option.ne_none_iff_exists'.1 hrep0
    subst hr0
    obtain ⟨hrw, hrR⟩ := (hR2.at_tcb hd hkd2).recv _ _ _ hst2'
    obtain ⟨hi00, hr0eq⟩ := optRef_some hrw
    have hiR : i ∈ R := by rw [hi]; exact hrR (by simp)
    have hr0i : r0 = specPtr i := by rw [hi]; exact hr0eq.symm
    subst hr0i
    have hine : i ≠ 0#u64 := by rw [hi]; exact hi00
    obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
    have hUe := replyUnlinkTcb_eq hkr hback hkd2 hst2'
    have hU' : replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr i) σ2 = ({((), σ3)}, False) := hU
    have e3 := (nd_one_injA (hU'.symm.trans hUe)).2
    have hir : specPtr i ≠ specPtr t := kheap_ne hkr hkt2 (fun _ h1 h2 => by subst h1; cases h2)
    have hid : specPtr i ≠ specPtr d := kheap_ne hkr hkd2 (fun _ h1 h2 => by subst h1; cases h2)
    have hkr3 : σ3.kheap (specPtr i) = some (.reply { xr with replyTcb := none }) := by
      rw [e3, stsAct_kheap, updK_kheap, Function.update_of_ne hid, updK_kheap, Function.update_self]
    have hx3 : x3.tcbState = .inactive := by
      have h := hkd3
      rw [e3, stsAct_kheap, updK_kheap, Function.update_self] at h
      cases h
      rfl
    have hRelD : RelIfBound σ3 (specPtr d) := hcls3.resolve_left fun h => by
      rw [hx3] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · cases h
      all_goals cases h
    rw [sendRecvSelectedPushA s3 a t d i false g gr false hine hg (Or.inr hf0)]
    have hEp := not_queued_codeA hR3 ht hkt3 (runnable_codeA hRun3.1)
    refine WP.spec_bind (reply_push_noDonate_BA P PE s3 a σ3 hR3 hS3 ht hd hiR hkt3 hkr3 hEp hRun3.2.1) ?_
    rintro ⟨s4, a4⟩ ⟨ha4, σ4, e4, hp, hR4, hS4, hw4⟩
    dsimp only at ha4 hR4 hS4 hw4 ⊢
    subst a4
    have hdt : specPtr d ≠ specPtr t := htd'.symm
    have hk4 : σ4.kheap (specPtr d) = some (.tcb x3) := by
      rw [e4, stsAct_kheap, updK_kheap, Function.update_of_ne hdt, updK_kheap, Function.update_of_ne hid.symm, hkd3]
    have hq4 : ∀ e ∈ E, ∀ z, σ4.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
      intro e'' he'' z hz
      rw [e4, stsAct_kheap, updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      rw [updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      exact hq3 e'' he'' z hz
    have hRel4 : RelIfBound σ4 (specPtr d) := by
      refine RelIfBound.keep hRelD (by rw [e4, stsAct_releaseQueue]; rfl) (by rw [e4, stsAct_curTime]; rfl)
        (fun x' hx' => ⟨x', by rwa [hk4, ← hkd3] at hx', rfl⟩) (fun p z k hz => ?_)
      rw [e4, stsAct_kheap, updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      rw [updK_kheap, Function.update_apply] at hz
      split_ifs at hz
      · cases hz
      exact hz
    have hz4 : SSzA σ σ4 := by
      refine hzσ3.trans ?_
      rw [e4]
      exact (ssz_updK_reply _ _ _).trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))
    have hnI : x3.tcbState ≠ .idleThreadState := by rw [hx3]; decide
    have hnr4 : runnable x3.tcbState = false := by rw [hx3]; rfl
    have hNB := NoBlockE.updT hk4 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hnI, Or.inr hRel4⟩))
    have hon4 : L.mem s4 (affA d) = L.cpu s4 := by
      obtain ⟨Q4, R4, H4⟩ := hS4
      rw [H.toSchedSRN.aff_eqN H4.toSchedSRN hd hd, H.toSchedSRN.cpu_eqN H4.toSchedSRN, hon]
    unfold wakeAfterReplyPushA
    refine WP.spec_bind (WP.spec_and
      (set_thread_state_relF O F PE s4 σ4 hR4 hS4 hd hk4 hq4 .running (by decide) sched.TS_RUNNING
        (by unfold sched.TS_RUNNING; rfl) hNB)
      (set_thread_state_fpA O.to0 F.to0 PE hS4 s4 σ4 hR4 (WritesIn.refl _ _) (EpStep.refl _) hd hk4 hq4 .running
        (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
    rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
    have hz5 : SSzA σ (stsAct (updK σ4 (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)) :=
      hz4.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))
    refine WP.spec_mono (WP.spec_and
      (send_tail_fromA O F PE a hS4 hd hon4 hS4 hk4 hnr4 hq4 hR5 hS5 (FpA.refl _ _) hz5)
      (send_tail_fpA O F a hS4 hd hon4 hS4 hk4 hnr4 hq4 hR5 hS5)) ?_
    rintro out ⟨⟨ha, hnf, σ', hm, hR', hS', -⟩, hw6⟩
    have spec : sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ =
        specSendTailA (specPtr d) (stsAct (updK σ4 (specPtr d) (.tcb { x3 with tcbState := .running }))
          (specPtr d)) := by
      rw [sendIpc_recv_pushSpecA hk hkd hde hstd blk false badge.bv g gr false hT hU' hkt3 hkd3 (Or.inr hfne) hg,
        nd_bind_one hp, nd_bind_one (setThreadState_eq _ hk4)]
    have hm' : σ'.machineState = σ.machineState := by
      have h := specSendTailA_msA _ _ _ hm
      have e5 : ∀ (τ : State Unit) (p : ObjRef) (o : KernelObject),
          (stsAct (updK τ p o) p).machineState = τ.machineState := fun τ p o => by rw [stsAct_ms]; rfl
      have e6 : σ4.machineState = σ3.machineState := by rw [e4, stsAct_ms]; rfl
      dsimp only at h
      rw [e5, e6] at h
      exact h.trans hm3
    refine ⟨ha, σ', by rw [spec]; exact nd_singleton_of_detA ((det_specSendTailA _).at _) hnf hm, hR', hS', ?_, hm'⟩
    have w4 : WritesIn st s s4 (DonFpA st Z m R Bf σ s t e d) :=
      (WritesIn.trans (st := st) hw03 hw4).mono fun b h => by
        rcases h with h | h | h | h | h
        · exact h
        · refine Or.inr (Or.inl ⟨i, hiR, ?_⟩)
          rw [h, Endp.rTcbA_val]
          omega
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hzσ3 hw03.1 h)))))
    have w5 : WritesIn st s s5 (DonFpA st Z m R Bf σ s t e d) :=
      (WritesIn.trans (st := st) w4 hw5).mono fun b h => by
        rcases h with h | h | h
        · exact h
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz4 w4.1 h)))))
    exact (WritesIn.trans (st := st) w5 hw6).mono fun b h => h.elim id fun h =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz5 w5.1 h)))))
  · -- no push: the sender becomes inactive
    have hnp' : (g = false ∧ gr = false) ∨ rep = none := by
      by_cases hr : rep = none
      · exact Or.inr hr
      · refine Or.inl ?_
        cases g with
        | true => exact absurd ⟨Or.inl rfl, hr⟩ hpush
        | false =>
          cases gr with
          | true => exact absurd ⟨Or.inr rfl, hr⟩ hpush
          | false => exact ⟨rfl, rfl⟩
    have spec := sendIpc_recv_blockA hk hkd hde hstd blk false badge.bv g gr false hT hU hkt3 hkd3 htd'
      (Or.inr hfne) hnp'
    have htail : (do
        let (s4, a1) ← (do
          let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
          ok (s5, a))
        let s5 ← sched.set_thread_state st s4 d sched.TS_RUNNING
        let s6 ← endpoint.unblock_sporadic st s5 d
        let s7 ← sched.possible_switch_to st s6 d
        ok (s7, a1)) ⦃ out => out.2 = a ∧
        ∃ σ', sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
          EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
          WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ∧ σ'.machineState = σ.machineState ⦄ := by
      rw [spec]
      have hdt' : specPtr d ≠ specPtr t := htd'.symm
      have hqt := not_queued_codeA hR3 ht hkt3 (runnable_codeA hRun3.1)
      have hA : (do
          let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
          ok (s5, a)) ⦃ r => r.2 = a ∧ EpStateRel Z.T E R Bf (L.mem r.1)
            (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) ∧
            IpcSchedRelA st Z m κ r.1
              (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) ∧
            WritesIn st s3 r.1 (fun b => b = stA t ∨ MWrA (st := st) Z m σ3 s3 b) ⦄ :=
        WP.spec_bind (set_thread_state_blockBA (m := m) (κ := κ) P PE s3 σ3 hR3 hS3.1 ht hkt3 hqt hRun3.2.1)
          fun s5 h5 => by rw [WP.spec_ok]; exact ⟨rfl, h5⟩
      refine WP.spec_bind hA ?_
      rintro ⟨s4, a1⟩ ⟨ha1, hR4, hS4, hw4⟩
      dsimp only at ha1 hR4 hS4 hw4 ⊢
      subst ha1
      have hk4 : (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)).kheap
          (specPtr d) = some (.tcb x3) := by rw [stsAct_kheap, updK_kheap, Function.update_of_ne hdt', hkd3]
      have hq4 : ∀ e ∈ E, ∀ z, (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive }))
          (specPtr t)).kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
        intro e he z hz
        rw [stsAct_kheap, updK_kheap] at hz
        by_cases hne : specPtr e = specPtr t
        · rw [hne, Function.update_self] at hz; cases hz
        · rw [Function.update_of_ne hne] at hz; exact hq3 e he z hz
      have hcls4 : inClassR x3.tcbState x3.tcbFault ∨ RelIfBound (stsAct (updK σ3 (specPtr t)
          (.tcb { xt with tcbState := .inactive })) (specPtr t)) (specPtr d) :=
        hcls3.imp id fun h => RelIfBound.keep h (by rw [stsAct_releaseQueue]; rfl) (by rw [stsAct_curTime]; rfl)
        (fun x' hx' => ⟨x', by rwa [stsAct_kheap, updK_kheap, Function.update_of_ne hdt'] at hx', rfl⟩)
        (fun q y n hq' => by
          rw [stsAct_kheap, updK_kheap, Function.update_apply] at hq'
          split_ifs at hq' <;> first | exact hq' | cases hq')
      have hNB := NoBlockE.updT (σ := stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive }))
        (specPtr t)) hk4 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hni3, hcls4⟩))
      have hz4 : SSzA σ3 (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t)) :=
        (ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)
      have hon4 : L.mem s4 (affA d) = L.cpu s4 := by
        obtain ⟨Q4, R4, H4⟩ := hS4
        rw [H.toSchedSRN.aff_eqN H4.toSchedSRN hd hd, H.toSchedSRN.cpu_eqN H4.toSchedSRN, hon]
      refine WP.spec_bind (WP.spec_and
        (set_thread_state_relF O F PE s4 _ hR4 hS4 hd hk4 hq4 .running (by decide)
          sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)
        (set_thread_state_fpA O.to0 F.to0 PE hS4 s4 _ hR4 (WritesIn.refl _ _) (EpStep.refl _) hd hk4 hq4 .running
          (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
      rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
      have hz5 : SSzA (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t))
          (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { xt with tcbState := .inactive })) (specPtr t))
            (specPtr d) (.tcb { x3 with tcbState := .running })) (specPtr d)) :=
        (ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)
      refine WP.spec_mono (WP.spec_and
        (send_tail_fromA O F PE a1 hS4 hd hon4 hS4 hk4 hnr3 hq4 hR5 hS5 (FpA.refl _ _) hz5)
        (send_tail_fpA O F a1 hS4 hd hon4 hS4 hk4 hnr3 hq4 hR5 hS5)) ?_
      rintro out ⟨⟨ha, hnf, σ', hm, hR', hS', -⟩, hw6⟩
      have hm' : σ'.machineState = σ.machineState := by
        have h := specSendTailA_msA _ _ _ hm
        have e5 : ∀ (τ : State Unit) (p : ObjRef) (o : KernelObject),
            (stsAct (updK τ p o) p).machineState = τ.machineState := fun τ p o => by rw [stsAct_ms]; rfl
        dsimp only at h
        rw [e5, e5] at h
        exact h.trans hm3
      refine ⟨ha, σ', nd_singleton_of_detA ((det_specSendTailA _).at _) hnf hm, hR', hS', ?_, hm'⟩
      have w4 : WritesIn st s s4 (DonFpA st Z m R Bf σ s t e d) :=
        (WritesIn.trans (st := st) hw03 hw4).mono fun b h => by
          rcases h with h | h | h
          · exact h
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hzσ3 hw03.1 h)))))
      have w5 : WritesIn st s s5 (DonFpA st Z m R Bf σ s t e d) :=
        (WritesIn.trans (st := st) w4 hw5).mono fun b h => by
          rcases h with h | h | h
          · exact h
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl (hzσ3.trans hz4) w4.1 h)))))
      exact (WritesIn.trans (st := st) w5 hw6).mono fun b h => h.elim id fun h =>
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl ((hzσ3.trans hz4).trans hz5) w5.1 h)))))
    unfold sendRecvAfterUnlinkA
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
    have hb1 : (i1 != fl4_abi.consts.fault.NullFault) = true := by rw [bne_iff_ne, hi1]; exact hf0
    simp only [hb1, ↓reduceIte]
    rcases hnp' with ⟨rfl, rfl⟩ | hrn
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
      exact htail
    · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact htail


end

end

end Fl4ProofsA64.P3.Endp
