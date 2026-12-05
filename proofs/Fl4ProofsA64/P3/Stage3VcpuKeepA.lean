/-
P3 (aarch64, A64-P3 Stage 3, s4w checkpoint a): **the body-end facts of the plain VCPU invocations**
(`ReadState`, `WriteState`, `ReadReg`, `WriteReg`, `InjectIRQ`, `AckVPPI`; `SetTCB` and `Run` are checkpoint b).

`fl4PerformVcpuInv` of a plain invocation (`VcpuPlainA`) is a `DlA` step (`P3/Stage3DelFinVsA`: the current thread / SC,
the time fields, the release queue, the scheduler action, every TCB state and every SC object are kept): its writes are
VCPU objects, frame words (`storeWordOffs`), thread contexts (`asUser`), `armCurrentVcpu` and machine registers, and
`vcpuFlush` (the machine operations keep `lastMachineTime`, `P3/Stage3DelFinVcpuA`).

* `fl4WriteStateFromFrame_dlA`, `fl4PerformVcpuInv_plain_dlA`: the frames.
* `BodyOKA.ofVcpuPlain`: the body-end facts after `Restart`, a plain perform and the spec's reply (`replyFromKernel`
  when the invocation is a call, then the caller `Running`): the caller is `Running` and the scheduler action is kept
  or `choose_new_thread` (`set_thread_state`'s own).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinScA
import Fl4ProofsA64.P3.Stage3T3ArmsVcpuRunA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

theorem loadWord_mlkA (p : Fl4SpecA64.Word) : MlkA (loadWord p) := by unfold loadWord; mlk

theorem loadWordOffs_dlA (p : ObjRef) (k : Nat) : NdDlA (loadWordOffs (Z := Unit) p k) := by
  unfold loadWordOffs; exact NdDlA.machine (loadWord_mlkA _)

theorem fl4VcpuSet_dlA (vc : ObjRef) (i : Nat) (w : Fl4SpecA64.Word) : NdDlA (fl4VcpuSet (Z := Unit) vc i w) := by
  unfold fl4VcpuSet; exact NdDlA.bind (getVcpu_dlA _) fun _ => setVcpu_dlA _ _

theorem copyRegsFromFrame_dlA (vc fr : ObjRef) (rs : List Nat) :
    NdDlA (copyRegsFromFrame (Z := Unit) vc fr rs) := by
  unfold copyRegsFromFrame
  exact NdDlA.mapMx (fun _ => NdDlA.bind (loadWordOffs_dlA _ _) fun _ => fl4VcpuSet_dlA _ _ _) _

macro "vcp_auto" : tactic => `(tactic| repeat' first
  | with_reducible exact copyRegsFromFrame_dlA _ _ _ | with_reducible exact loadWordOffs_dlA _ _
  | with_reducible exact fl4VcpuSet_dlA _ _ _
  | with_reducible exact fl4VcpuFlush_dlA _ | with_reducible exact fl4VcpuGet_dlA _ _
  | with_reducible exact fl4ReadStateToFrame_dlA _ _ _
  | with_reducible exact vcpuUpdate_dlA _ _
  | with_reducible exact getVcpu_dlA _ | with_reducible exact setVcpu_dlA _ _ | with_reducible exact asUser_dlA _ _
  | with_reducible exact NdDlA.pure _ | with_reducible exact NdDlA.npure _
  | with_reducible refine NdDlA.mapMx (fun _ => ?_) _ | with_reducible refine NdDlA.when ?_
  | with_reducible refine NdDlA.bind ?_ (fun _ => ?_) | dsimp only | split)

set_option maxHeartbeats 1000000 in
theorem fl4WriteStateFromFrame_dlA (vc fr : ObjRef) (m : Fl4SpecA64.Word) (vg : Fl4SpecA64.Word × List Fl4SpecA64.Word) :
    NdDlA (fl4WriteStateFromFrame (Z := Unit) vc fr m vg) := by
  unfold fl4WriteStateFromFrame
  vcp_auto

/-- **The plain VCPU performs are `DlA` steps.** -/
theorem fl4PerformVcpuInv_plain_dlA {i : Fl4VcpuInvocation} (h : VcpuPlainA i) :
    NdDlA (fl4PerformVcpuInv (Z := Unit) i) := by
  cases i with
  | setTcb _ _ => exact h.elim
  | run _ _ _ _ _ _ _ => exact h.elim
  | stateTransfer vc fr m toFrame vg =>
    unfold fl4PerformVcpuInv
    vcp_auto
    exact fl4WriteStateFromFrame_dlA _ _ _ _
  | readReg vc field => unfold fl4PerformVcpuInv; vcp_auto
  | writeReg vc field val => unfold fl4PerformVcpuInv; vcp_auto
  | injectIrq vc index lr => unfold fl4PerformVcpuInv; vcp_auto
  | ackVppi vc => unfold fl4PerformVcpuInv; vcp_auto

theorem fl4ArchPerform_vcpuPlain_dlA {i : Fl4VcpuInvocation} (h : VcpuPlainA i) :
    NdDlA (fl4ArchPerformInvocation (Z := Unit) (.vcpu i)).run :=
  NdDlA.liftE (fl4PerformVcpuInv_plain_dlA h)

theorem DlA.toKeep {σ σ' : State Unit} (h : DlA σ σ') : Sched.BodyKeepA σ σ' :=
  ⟨h.act, h.time, h.last, h.cur, h.csc, h.cons, h.rel, h.sc, h.tcb⟩

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ4 σ3 : State Unit} {m : McState}

/-- **The body-end facts after a `DlA` step and `set_thread_state ct Running`** on the current thread. -/
theorem Sched.BodyOKA.ofDlRunning
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : DlA (stUpdA σ σ.curThread x .restart) σ4)
    (hr : ((), σ3) ∈ (Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running σ4).1) :
    Sched.BodyOKA σ3 m ∧ σ3.curThread = σ.curThread := by
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y, j, hy'⟩ := J.curInv.sc
    rw [e, hk] at hy'; cases hy'
  unfold Fl4SpecA64.setThreadState at hr
  obtain ⟨a1, ha1, h2⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, ea⟩ := threadSet_memA _ _ ha1
  unfold Fl4SpecA64.setThreadStateAct at h2
  obtain ⟨d, hd, h2⟩ := mem_bindA.1 h2
  obtain rfl : d = (a1.2.curThread, a1.2) := hd
  obtain ⟨e, he, h2⟩ := mem_bindA.1 h2
  obtain rfl : e = (a1.2.schedulerAction, a1.2) := he
  obtain ⟨f, hf, h2⟩ := mem_bindA.1 h2
  obtain rfl : f = (schedulable σ.curThread a1.2, a1.2) := hf
  have key : σ3 = a1.2 ∨ σ3 = { a1.2 with schedulerAction := .chooseNewThread } := by
    unfold NonDet.when at h2
    split at h2
    · right
      unfold setSchedulerAction at h2
      have h3 : ((), σ3) = ((), { a1.2 with schedulerAction := .chooseNewThread }) := Set.mem_singleton_iff.1 h2
      exact (Prod.mk.inj h3).2
    · left
      have h3 : ((), σ3) = ((), a1.2) := Set.mem_singleton_iff.1 h2
      exact (Prod.mk.inj h3).2
  have kh : σ3.kheap = Function.update σ4.kheap σ.curThread (some (.tcb { y with tcbState := .running })) := by
    rcases key with h | h <;> rw [h, ea]
  have hf : σ3.curTime = σ4.curTime ∧ σ3.machineState = σ4.machineState ∧ σ3.curThread = σ4.curThread ∧
      σ3.curSc = σ4.curSc ∧ σ3.consumedTime = σ4.consumedTime ∧ σ3.releaseQueue = σ4.releaseQueue := by
    rcases key with h | h <;> rw [h, ea] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ha : σ3.schedulerAction = σ4.schedulerAction ∨ σ3.schedulerAction = .chooseNewThread := by
    rcases key with h | h
    · left; rw [h, ea]
    · right; rw [h]
  have kt : σ4.curTime = σ.curTime := K.time
  have kl : σ4.machineState.lastMachineTime = σ.machineState.lastMachineTime := K.last
  have kc : σ4.curThread = σ.curThread := K.cur
  have ks : σ4.curSc = σ.curSc := K.csc
  have kn : σ4.consumedTime = σ.consumedTime := K.cons
  have kr : σ4.releaseQueue = σ.releaseQueue := K.rel
  have kA : σ4.schedulerAction = σ.schedulerAction := K.act
  refine ⟨?_, hf.2.2.1.trans kc⟩
  refine Sched.BodyOKA.ofEntry J ?_ (hf.1.trans kt) ?_ (hf.2.2.1.trans kc) (hf.2.2.2.1.trans ks)
    (hf.2.2.2.2.1.trans kn) (hf.2.2.2.2.2.trans kr) (fun y' k hy => ?_) (fun _ x' hx' => ?_)
  · rcases ha with h | h
    · exact Or.inl (h.trans kA)
    · exact Or.inr h
  · rw [hf.2.1]; exact kl
  · rw [kh, Function.update_of_ne ne] at hy
    have h1 := K.sc _ _ _ hy
    simp only [stUpdA, setObjA, Function.update_of_ne ne] at h1
    exact ⟨y', h1, rfl, rfl, rfl⟩
  · rw [kh, Function.update_self] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    exact Or.inl rfl

/-- **The body-end facts after `Restart`, a plain VCPU perform and the spec's reply** (module docstring). -/
theorem Sched.BodyOKA.ofVcpuPlain
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {inv : Fl4VcpuInvocation} (hpl : VcpuPlainA inv)
    {call : Bool}
    (h : ((.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
          (stUpdA σ σ.curThread x .restart)).1) ∨
       (∃ σ2 ws,
          (.ok ws, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
            (stUpdA σ σ.curThread x .restart)).1 ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, ws))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)) :
    Sched.BodyOKA σ3 m ∧ σ3.curThread = σ.curThread := by
  rcases h with h | ⟨σ2, ws, hp, hr⟩
  · have K := fl4ArchPerform_vcpuPlain_dlA hpl _ _ h
    exact ⟨Sched.BodyOKA.ofKeep J hk K.toKeep, K.cur⟩
  · have K := fl4ArchPerform_vcpuPlain_dlA hpl _ _ hp
    obtain ⟨y, hy, h2⟩ := mem_bindA.1 hr
    have K2 := NdDlA.when (inst := inferInstance) (Sched.replyFromKernel_dlA (σ.curThread) (0, ws)) σ2 y hy
    exact Sched.BodyOKA.ofDlRunning J hk (dlA_trans K K2) h2

/-- **The caller's TCB at the state after a plain perform with a reply is `Restart`** (what the spec's epilogue
`epiSpecA` reads). -/
theorem vcpuPlain_restartAt {σ σ2 σ3 : State Unit} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    {inv : Fl4VcpuInvocation} (hpl : VcpuPlainA inv) {call : Bool} {ws : List Fl4SpecA64.Word}
    (hp : (.ok ws, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu inv)).run
          (stUpdA σ σ.curThread x .restart)).1)
    (hr : ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, ws))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1) :
    ∃ x2, σ2.kheap σ.curThread = some (.tcb x2) ∧ x2.tcbState = .restart := by
  have K := fl4ArchPerform_vcpuPlain_dlA hpl _ _ hp
  obtain ⟨y, hy, h2⟩ := mem_bindA.1 hr
  have K2 := NdDlA.when (inst := inferInstance) (Sched.replyFromKernel_dlA (σ.curThread) (0, ws)) σ2 y hy
  unfold Fl4SpecA64.setThreadState at h2
  obtain ⟨a1, ha1, -⟩ := mem_bindA.1 h2
  obtain ⟨xy, hxy, -⟩ := threadSet_memA _ _ ha1
  obtain ⟨x2, hx2, -⟩ := K2.tcb _ _ hxy
  obtain ⟨x0, hx0, e⟩ := K.tcb _ _ hx2
  simp only [stUpdA, setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx0
  exact ⟨x2, hx2, by rw [e, ← hx0]⟩

end

end

end Fl4ProofsA64.P3
