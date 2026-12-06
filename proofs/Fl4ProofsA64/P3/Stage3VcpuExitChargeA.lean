/-
P3 (aarch64, A64-P6 guest-A, part A2): **budget exhaustion on a guest exit** (`handle_vcpu_run_exit` /
`handle_vcpu_run_vppi`: `update_timestamp`, `complete_run`, `check_budget`, then `finish`).

The exit's `check_budget` runs at the state `complete_run` leaves. Before this module the exit tops assumed the head
refill sufficient there (`VcpuExitInA.hScPost`'s last conjunct); here the exhausted head is the charge
(`JStage3A.checkBudgetNoSendA` / `checkBudgetSendRecvA` / `checkBudgetSendBlkA`, at the record), and the sufficient head is
kept.

* `fl4CompleteRun_cases`: the spec's `complete_run` is a no-op without a run link, and otherwise a `DlA` prefix with exact
  TCB scheduling-context bindings (`SBindA`, `P3/Stage3SchedBindA`) followed by `set_thread_state ct Running`.
* `completeRunPostA`: the caller after `complete_run` is `running` or `restart`, bound to the same SC, the scheduler
  action is unchanged (the caller is schedulable, so `set_thread_state` does not reschedule).
* `ChargeEntryA.ofVmExitA`: the budget entry facts at the state `complete_run` leaves (derived: the action word is
  `resume`, the caller is not in `TS_RUNNING_VM`, its SC is the current SC, it is in no release queue).
* `JStage3A.exitBudgetA`: `check_budget` at that record, ending in `JStage3QA` and `Sched.BodyOKA` on both answers.

Named premises: [P] `hLim` (FL4's release-time limit is l4v's: the exit's spec is l4v's `checkBudget`), `hmb`, `hLimit`,
`hconv`, `hmax`, `htu`, `hA`; [S] `hCs`, `numNodes = 1`; [J] `hX` (`BufOffXA`, which the exit wiring takes from the record). New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.Stage3SchedBindA
import Fl4ProofsA64.P3.Stage3KEntrySendBlkA
import Fl4ProofsA64.P3.Stage3KEntryIrqBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## `SBindA` across the VCPU operations of `complete_run` -/

section sbind

theorem setObject_bindA (p : ObjRef) (o : KernelObject) (ht : ∀ x, o ≠ .tcb x)
    (hs : ∀ y n, o ≠ .schedContext y n) : BPresA (setObject (Z := Unit) p o) := by
  intro σ r hr
  obtain ⟨-, -, hr2⟩ := setObject_memA hr
  rw [hr2]
  refine ⟨rfl, fun q z hz => ?_, fun q z k hz => ?_⟩
  · by_cases c : q = p
    · subst c
      simp only [Function.update_self, Option.some.injEq] at hz
      exact absurd hz (ht z)
    · exact ⟨z, by simpa [Function.update_of_ne c] using hz, rfl⟩
  · by_cases c : q = p
    · subst c
      simp only [Function.update_self, Option.some.injEq] at hz
      exact absurd hz (hs z k)
    · exact ⟨z, by simpa [Function.update_of_ne c] using hz, rfl, rfl⟩

theorem mapMx_bindA {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, BPresA (f a)) :
    ∀ l : List α, BPresA (NonDet.mapMx f l)
  | [] => PresR.pure _
  | a :: l => PresR.bind (h a) fun _ => mapMx_bindA h l

instance {α : Type} {f : α → SMonad Unit Unit} [hf : ∀ a, BPresInst (f a)] (l : List α) :
    BPresInst (NonDet.mapMx f l) := ⟨mapMx_bindA (fun a => (hf a).pres) l⟩

instance {γ α : Type} (g : State Unit → γ → Option α) (p : γ) :
    BPresInst (NonDet.getsMap g p : SMonad Unit α) :=
  ⟨PresR.bind (PresR.gets _) fun _ => PresR.assertOpt _⟩

instance (p : ObjRef) : BPresInst (getVcpu (Z := Unit) p) := ⟨by unfold getVcpu; exact BPresInst.pres⟩

instance (p : ObjRef) (v : Vcpu) : BPresInst (setVcpu (Z := Unit) p v) :=
  ⟨by unfold setVcpu; exact setObject_bindA _ _ (fun _ h => nomatch h) (fun _ _ h => nomatch h)⟩

instance (p : ObjRef) (f : Vcpu → Vcpu) : BPresInst (vcpuUpdate (Z := Unit) p f) :=
  ⟨by unfold vcpuUpdate; bpres⟩
instance (p : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) : BPresInst (vgicUpdate (Z := Unit) p f) :=
  ⟨by unfold vgicUpdate; bpres⟩
instance (p : ObjRef) (i : Nat) (v : Virq) : BPresInst (vgicUpdateLr (Z := Unit) p i v) :=
  ⟨by unfold vgicUpdateLr; bpres⟩
instance (p : ObjRef) (r : VCPUReg) : BPresInst (vcpuSaveReg (Z := Unit) p r) :=
  ⟨by unfold vcpuSaveReg; bpres⟩
instance (p : ObjRef) (a b : VCPUReg) : BPresInst (vcpuSaveRegRange (Z := Unit) p a b) :=
  ⟨by unfold vcpuSaveRegRange; bpres⟩
instance (o : Option ObjRef) : BPresInst (disableVirtTimer (Z := Unit) o) :=
  ⟨by unfold disableVirtTimer; bpres⟩
instance (o : Option ObjRef) : BPresInst (vcpuDisable (Z := Unit) o) :=
  ⟨by unfold vcpuDisable; bpres⟩
instance : BPresInst (vcpuInvalidateActive (Z := Unit)) := ⟨by unfold vcpuInvalidateActive; bpres⟩
instance (vb : Option (ObjRef × Bool)) : BPresInst (vcpuSave (Z := Unit) vb) := ⟨by unfold vcpuSave; bpres⟩
instance : BPresInst (vcpuFlush (Z := Unit)) := ⟨by unfold vcpuFlush; bpres⟩
instance (vc : ObjRef) : BPresInst (fl4VcpuFlush (Z := Unit) vc) := ⟨by unfold fl4VcpuFlush; bpres⟩
instance (vc : ObjRef) (f : ExtVcpu → ExtVcpu) : BPresInst (fl4VcpuExtUpdate (Z := Unit) vc f) :=
  ⟨by unfold fl4VcpuExtUpdate; bpres⟩
instance (vc : ObjRef) (i : Nat) : BPresInst (fl4VcpuGet (Z := Unit) vc i) := ⟨by unfold fl4VcpuGet; bpres⟩
instance (p : ObjRef) (k : Nat) (w : Word) : BPresInst (storeWordOffs (Z := Unit) p k w) :=
  ⟨by unfold storeWordOffs; bpres⟩
instance (vc fr : ObjRef) (rs : List Nat) : BPresInst (copyRegsToFrame (Z := Unit) vc fr rs) :=
  ⟨by unfold copyRegsToFrame; bpres⟩
instance (vc fr : ObjRef) (m : Word) : BPresInst (fl4ReadStateToFrame (Z := Unit) vc fr m) :=
  ⟨by unfold fl4ReadStateToFrame; bpres⟩
instance (v : Option ObjRef) :
    TcbBFn (fun tcb : Tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := v } }) := ⟨fun _ => rfl⟩
instance (t : ObjRef) (v : Option ObjRef) : BPresInst (setRunVcpu (Z := Unit) t v) :=
  ⟨by unfold setRunVcpu; bpres⟩
instance (t : ObjRef) : BPresInst (getRunVcpu (Z := Unit) t) := ⟨by unfold getRunVcpu; bpres⟩
instance (t : ObjRef) (i : MessageInfo) : BPresInst (setMessageInfo (Z := Unit) t i) :=
  ⟨by unfold setMessageInfo; bpres⟩

end sbind

/-! ## The shape of the spec's `complete_run` -/

section crShape

/-- A computation that ends in `set_thread_state ct Running`, after a prefix that is a `DlA` step keeping every TCB's
scheduling context. -/
def EndsRunA (ct : ObjRef) (m : SMonad Unit Unit) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → ∃ σ', DlA σ σ' ∧ SBindA σ σ' ∧
    ((), r.2) ∈ (Fl4SpecA64.setThreadState (Z := Unit) ct .running σ').1

theorem EndsRunA.last (ct : ObjRef) : EndsRunA ct (Fl4SpecA64.setThreadState (Z := Unit) ct .running) := by
  intro σ r hr
  rcases r with ⟨⟨⟩, b⟩
  exact ⟨σ, dlA_refl σ, PreO.refl σ, hr⟩

theorem EndsRunA.bind {α : Type} {ct : ObjRef} {m : SMonad Unit α} {f : α → SMonad Unit Unit}
    (hd : NdDlA m) (hb : BPresA m) (hf : ∀ a, EndsRunA ct (f a)) : EndsRunA ct (m >>= f) := by
  intro σ r hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨σ', d, b, h⟩ := hf x.1 x.2 r hr
  exact ⟨σ', dlA_trans (hd σ x hx) d, PreO.trans (hb σ x hx) b, h⟩

/-- The body of `fl4CompleteRun` once the thread has a run link. -/
def crTail (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) (vc : ObjRef) : SMonad Unit Unit := do
  fl4VcpuFlush vc
  let v ← getVcpu vc
  let offset := v.vcpuExt.runOffset
  let outMask := v.vcpuExt.runOutMask
  NonDet.when (outMask ≠ 0) do
    let buf ← getCap (ct, tcbCnodeIndex 2)
    match frameRightsDev buf, stateWindow buf offset with
    | some (R, false), some (some frame) =>
      NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame outMask
    | _, _ => pure ()
  fl4VcpuExtUpdate vc fun e => { e with runCaller := none }
  setRunVcpu ct none
  asUser ct (setRegister badge_register 0)
  asUser ct do
    setRegister .x2 stop.word
    setRegister .x3 w1
    setRegister .x4 w2
    setRegister .x5 w3
  setMessageInfo ct ⟨4, 0, 0, 0⟩
  asUser ct do
    let ip ← getRegister nextInstructionRegister
    setRegister faultRegister ip
  setThreadState ct .running

theorem fl4CompleteRun_eq (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) :
    fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 = (getRunVcpu ct >>= fun o =>
      match o with
      | none => pure ()
      | some vc => crTail ct stop w1 w2 w3 vc) := rfl

theorem crTail_ends (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) (vc : ObjRef) :
    EndsRunA ct (crTail ct stop w1 w2 w3 vc) := by
  unfold crTail
  refine EndsRunA.bind (fl4VcpuFlush_dlA _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (getVcpu_dlA _) BPresInst.pres fun _ => ?_
  dsimp only
  refine EndsRunA.bind ?_ ?_ fun _ => ?_
  · refine NdDlA.when (NdDlA.bind (getCap_dlA _) fun buf => ?_)
    split
    · exact NdDlA.when (fl4ReadStateToFrame_dlA _ _ _)
    · exact NdDlA.pure _
  · bpres
  refine EndsRunA.bind (fl4VcpuExtUpdate_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (setRunVcpu_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (setMessageInfo_dlA _ _) BPresInst.pres fun _ => ?_
  refine EndsRunA.bind (asUser_dlA _ _) BPresInst.pres fun _ => ?_
  exact EndsRunA.last ct

/-- **The spec's `complete_run`**: a no-op without a run link, otherwise a `DlA` prefix keeping every TCB's scheduling
context, then `set_thread_state ct Running`. -/
theorem fl4CompleteRun_cases (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) {σ : State Unit} {x : Tcb}
    (hx : σ.kheap ct = some (.tcb x)) {r : Unit × State Unit}
    (hr : r ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ).1) :
    (x.tcbExt.tcbRunVcpu = none ∧ r.2 = σ) ∨
    (x.tcbExt.tcbRunVcpu ≠ none ∧ ∃ σ', DlA σ σ' ∧ SBindA σ σ' ∧
      ((), r.2) ∈ (Fl4SpecA64.setThreadState (Z := Unit) ct .running σ').1) := by
  rw [fl4CompleteRun_eq] at hr
  obtain ⟨⟨o, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  rw [getRunVcpu_eqA hx] at h1
  have e : (o, σ1) = (x.tcbExt.tcbRunVcpu, σ) := h1
  obtain ⟨ho, hs1⟩ := Prod.mk.inj e
  cases o with
  | none =>
    left
    refine ⟨ho.symm, ?_⟩
    obtain rfl : r = ((), σ1) := Set.mem_singleton_iff.1 h2
    exact hs1
  | some vc =>
    right
    refine ⟨(by rw [← ho]; exact fun h => nomatch h), ?_⟩
    have := crTail_ends ct stop w1 w2 w3 vc σ1 r h2
    rw [hs1] at this
    exact this

/-- **The caller after `complete_run`** (module docstring): still bound to the same SC, `running` or `restart`, and the
scheduler action is unchanged. -/
theorem completeRunPostA (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) {σ1 σ2 : State Unit} {x : Tcb}
    (hx : σ1.kheap ct = some (.tcb x)) (hsc : x.tcbSchedContext = some σ1.curSc)
    (hact : ∃ y k, σ1.kheap σ1.curSc = some (.schedContext y k) ∧ scActive y = true)
    (hnr : ct ∉ σ1.releaseQueue)
    (hrun : x.tcbState = .running ∨ x.tcbState = .restart ∨
      (x.tcbState = .ext .runningVM ∧ x.tcbExt.tcbRunVcpu ≠ none))
    (h : ((), σ2) ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ1).1) :
    σ2.schedulerAction = σ1.schedulerAction ∧ ∃ x2, σ2.kheap ct = some (.tcb x2) ∧
      x2.tcbSchedContext = some σ1.curSc ∧ (x2.tcbState = .running ∨ x2.tcbState = .restart) := by
  rcases fl4CompleteRun_cases ct stop w1 w2 w3 hx h with ⟨hl, e⟩ | ⟨hl, σ', D, B, hs⟩
  · simp only at e
    subst e
    refine ⟨rfl, x, hx, hsc, ?_⟩
    rcases hrun with h | h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hl h
  · unfold Fl4SpecA64.setThreadState at hs
    obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 hs
    obtain ⟨y, hy, ea⟩ := threadSet_memA _ _ ha1
    unfold Fl4SpecA64.setThreadStateAct at h2
    obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
    obtain rfl : d = (a1.2.curThread, a1.2) := hd
    obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
    obtain rfl : e = (a1.2.schedulerAction, a1.2) := he
    obtain ⟨f, hf, h2⟩ := mem_bindA.1 h2
    obtain rfl : f = (schedulable ct a1.2, a1.2) := hf
    obtain ⟨x0, hx0, ey⟩ := B.tcb ct y hy
    rw [hx] at hx0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx0)
    obtain ⟨ysc, k, hk, hao⟩ := hact
    have hne : σ1.curSc ≠ ct := fun e => by rw [e, hx] at hk; cases hk
    have hk' : a1.2.kheap σ1.curSc = some (.schedContext ysc k) := by
      rw [ea]
      show Function.update σ'.kheap ct _ σ1.curSc = _
      rw [Function.update_of_ne hne]
      exact D.scf _ _ _ hk
    have hkt : a1.2.kheap ct = some (.tcb { y with tcbState := .running }) := by
      rw [ea]; exact Function.update_self ..
    have hsch : schedulable ct a1.2 = true :=
      schedulable_of_act ⟨_, σ1.curSc, hkt, ey.trans hsc, ysc, k, hk', hao⟩
        (by rw [ea]; exact fun hm => hnr (D.rel ▸ hm))
        ⟨_, hkt, rfl⟩
    have key : σ2 = a1.2 := by
      unfold NonDet.when at h2
      split at h2
      · rename_i hc
        exact absurd hsch hc.2.2
      · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2
    rw [key]
    refine ⟨by rw [ea]; exact D.act, _, hkt, ey.trans hsc, Or.inl rfl⟩

end crShape

/-! ## The budget entry facts and `check_budget` at the state `complete_run` leaves -/

section budget
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The budget entry facts at the state a guest exit's `complete_run` leaves** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.ChargeEntryA.ofVmExitA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (act : σ.schedulerAction = .resumeCurThread) {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x))
    (hsc : x.tcbSchedContext = some σ.curSc) (hrun : x.tcbState = .running ∨ x.tcbState = .restart)
    (hnr : σ.curThread ∉ σ.releaseQueue) : ChargeEntryA st Ac s := by
  have Y := J.yieldQueueA
  have actW : L.actionW s = 0#u64 := by
    have h := J.sr.sch.act
    rw [act] at h
    unfold actOfA at h
    by_cases h0 : L.actionW s = 0#u64
    · exact h0
    · rw [if_neg h0] at h
      by_cases h1 : L.actionW s = 1#u64
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h; cases h
  have ht := Y.sched.curT
  have hcur := Y.sched.sch.curThread
  obtain ⟨x', kx, ex⟩ := Y.sched.sch.tcb (L.curW s) ht
  have kx' : σ.kheap σ.curThread = some (.tcb x') := by rw [hcur]; exact kx
  rw [hx] at kx'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj kx')
  have hx2 := hsc
  rw [ex] at hx2
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx2; cases hx2
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx2; exact (Option.some.inj hx2).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := Y.sched.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := Y.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have hcw : L.cscW s = L.mem s (scA (L.curW s)) := Y.sched.scp.inj _ Y.sched.cscC _ wC (hcs.symm.trans hs)
  have nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
    have code := (J.ep.at_tcb J.sr.curT kx).st
    intro e
    rw [e] at code
    have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at code
    rcases hrun with h | h <;> rw [h] at code <;> exact absurd code (by decide)
  refine ⟨actW, nvm, by rw [hcw]; exact J.curSc_act actW nz, fun _ => ⟨fun _ => hcw, ?_, nz⟩⟩
  exact Y.sched.relCur.2 (by rw [← hcur]; exact hnr)

set_option maxHeartbeats 4000000 in
/-- **`check_budget` at the state a guest exit's `complete_run` leaves** (module docstring): the sufficient head leaves
the record, the exhausted head is the charge (no timeout send, or a send to a waiting receiver, or a send with none
waiting); the record ends in `JStage3QA` and `Sched.BodyOKA` in both cases. -/
theorem JStage3A.exitBudgetA {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (En : ChargeEntryA st Ac s)
    (V : ValidMachineTimeA σ) (R : OffReadyA σ)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : schedulable σ.curThread σ = true) (clk : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hnd : numDomains = 1) (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : BufOffXA st Z H OS Pp Tb Lv Bf s) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ BodyOKA τ m ⦄ := by
  obtain ⟨b, dec, spec, off⟩ := spec_existsA (entryBudgetDecisionA J.sr.toSchedSRN I J.sinv.mc a (hmb a))
  cases b
  · have hcore := J.curScOnCoreA hCs one
    by_cases hns : NoTimeoutA σ.consumedTime σ
    · refine WP.spec_mono (J.checkBudgetNoSendA noSwitch I Idle hcore hni clk J.entryValidA hag (hmb a) (hLimit a)
        spec hns hA En) ?_
      rintro r ⟨τ, h, Q, -⟩
      exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
    · by_cases hR : TimeoutRecvA st Z E s σ
      · refine WP.spec_mono (J.checkBudgetSendRecvA noSwitch I Idle hcore hni hCs one hag (hmb a) (hLimit a) hmax htu
          hconv hA En hX spec hns hR) ?_
        rintro r ⟨τ, h, Q, -⟩
        exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
      · refine WP.spec_mono (J.checkBudgetSendBlkA noSwitch I Idle hcore hni hCs one hag (hmb a) (hLimit a) hmax htu
          hconv hA En hX spec hns (J.timeoutSelA hns hR)) ?_
        rintro r ⟨τ, h, Q, -⟩
        exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    rw [code, WP.spec_ok]
    exact ⟨σ, cb, J.toQA, ⟨⟨V, fun y n _ _ _ => ⟨R, off rfl R⟩, hct⟩, fun t e => absurd e (noSwitch t), hni,
      fun y k hk _ _ hc o ho => J.ownerA y k hk hc o ho⟩⟩

end budget

end

end Fl4ProofsA64.P3
