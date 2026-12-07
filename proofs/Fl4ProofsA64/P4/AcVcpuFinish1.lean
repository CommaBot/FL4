/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`, part 1), AArch64: **the tail of `fl4CompleteRun` is one net write of the thread's TCB.**

`setRunVcpu ct none`, the register writes through `asUser` (`setRegister` / `getRegister` only touch `userRegs`),
`setMessageInfo` and `setThreadState ct .running` (its `setThreadStateAct` only moves the scheduler action) change the
state to `σ` with `ct`'s TCB replaced by `{t with tcbArch := setRegs t.tcbArch regs, tcbState := s, tcbExt := … r}` and the
scheduler action changed (`TailForm`). Closed under the six primitives; `tail_net` is the whole tail. This is what makes the
write of a thread outside the subjects one `tcbVcpuComplete` atom (S0 delta 6). No premises.
-/
import Fl4ProofsA64.P4.AcVcpuCRRun
import Fl4ProofsA64.P4.AcTcbSched
import Fl4ProofsA64.P4.AcIrqBase
import Fl4ProofsA64.P4.AcFinObj

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- A user-level computation that only changes the registers `W`. -/
def URO (W : List Register) {α : Type} (f : UserMonad α) : Prop :=
  ∀ (uc : UserContext) (y : α × UserContext), y ∈ (f uc).1 →
    ∃ regs, y.2 = ⟨uc.userFpuState, regs⟩ ∧ RegsKeep W uc.userRegs regs

theorem URO.bind {W : List Register} {α β : Type} {f : UserMonad α} {g : α → UserMonad β} (h1 : URO W f)
    (h2 : ∀ a, URO W (g a)) : URO W (f >>= g) := by
  intro uc y h
  obtain ⟨⟨a, uc1⟩, hy, hg⟩ := (h : ∃ z ∈ (f uc).1, y ∈ (g z.1 z.2).1)
  obtain ⟨r1, e1, w1⟩ := h1 uc _ hy
  obtain ⟨r2, e2, w2⟩ := h2 a uc1 y hg
  have e1' : uc1 = ⟨uc.userFpuState, r1⟩ := e1
  rw [e1'] at e2 w2
  exact ⟨r2, e2, fun r hr => (w2 r hr).trans (w1 r hr)⟩

theorem URO.setRegister {W : List Register} (r : Register) (v : Word) (hr : r ∈ W) : URO W (setRegister r v) := by
  intro uc y h
  have e : y = ((), (⟨uc.userFpuState, Function.update uc.userRegs r v⟩ : UserContext)) := h
  exact ⟨_, by rw [e], fun q hq => Function.update_of_ne (fun c : q = r => hq (c ▸ hr)) _ _⟩

theorem URO.getRegister {W : List Register} (r : Register) : URO W (getRegister r) := by
  intro uc y h
  have e : y = (uc.userRegs r, uc) := h
  exact ⟨uc.userRegs, by rw [e], fun _ _ => rfl⟩

/-- `σ` is `σ0` with `ct`'s TCB replaced by a net completion of `t` and the scheduler action moved. -/
def TailForm (σ0 : State Unit) (ct : ObjRef) (t : Tcb) (s : ThreadState) (r : Option ObjRef) (σ : State Unit) : Prop :=
  ∃ regs A, RegsKeep vcpuCompleteRegs t.tcbArch.tcbContext.userRegs regs ∧ σ = { σ0 with schedulerAction := A, kheap := Function.update σ0.kheap ct (some (.tcb
    { t with tcbArch := setRegs t.tcbArch regs, tcbState := s, tcbExt := { t.tcbExt with tcbRunVcpu := r } })) }

theorem TailForm.asUser {σ0 : State Unit} {ct : ObjRef} {t : Tcb} {s : ThreadState} {r : Option ObjRef} {σ : State Unit}
    (h : TailForm σ0 ct t s r σ) {α : Type} {f : UserMonad α} (hf : URO vcpuCompleteRegs f) {x : α × State Unit}
    (hx : x ∈ ((Fl4SpecA64.asUser ct f : SMonad Unit α) σ).1) : TailForm σ0 ct t s r x.2 := by
  obtain ⟨regs, A, hw, hσ⟩ := h
  unfold Fl4SpecA64.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = s0 := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  have e6 := pure_mem g5
  rw [e6, e5]
  rw [hσ] at hk
  simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk
  obtain ⟨r', hr0, hw'⟩ := hf _ _ h3.1
  have hr'' : uc' = ⟨(archTcbContextGet tc.tcbArch).userFpuState, r'⟩ := hr0
  have hwr : RegsKeep vcpuCompleteRegs t.tcbArch.tcbContext.userRegs r' := fun q hq => by
    rw [hw' q hq, ← hk]
    exact hw q hq
  refine ⟨r', A, hwr, ?_⟩
  rw [hσ]
  simp only [updHeap, Function.update_idem, archTcbContextSet, archTcbContextGet, setRegs] at hr'' ⊢
  rw [hr'', ← hk]
  try rfl

theorem setThreadStateAct_frame {σ : State Unit} {ct : ObjRef} {x : Unit × State Unit}
    (h : x ∈ ((setThreadStateAct ct : SMonad Unit Unit) σ).1) : ∃ A, x.2 = { σ with schedulerAction := A } := by
  unfold setThreadStateAct at h
  obtain ⟨y1, h1, g1⟩ := bind_mem h
  have e1 := pure_mem (by exact h1 : y1 ∈ ((NonDet.gets fun s : State Unit => s.curThread : SMonad Unit ObjRef) σ).1)
  subst e1
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 : y2 = (σ.schedulerAction, σ) := h2
  subst e2
  obtain ⟨y3, h3, g3⟩ := bind_mem g2
  have e3 : y3 = (schedulable ct σ, σ) := h3
  subst e3
  rcases when_mem g3 with hm | hm
  · have e : x = ((), { σ with schedulerAction := SchedulerAction.chooseNewThread }) := hm
    exact ⟨_, by rw [e]⟩
  · exact ⟨σ.schedulerAction, by rw [hm]⟩

theorem TailForm.setRunVcpuNone {σ0 : State Unit} {ct : ObjRef} {t : Tcb} {s : ThreadState} {r : Option ObjRef}
    {σ : State Unit} (h : TailForm σ0 ct t s r σ) {x : Unit × State Unit}
    (hx : x ∈ ((Fl4SpecA64.setRunVcpu ct none : SMonad Unit Unit) σ).1) : TailForm σ0 ct t s none x.2 := by
  obtain ⟨regs, A, hw, hσ⟩ := h
  unfold Fl4SpecA64.setRunVcpu at hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF hx
  rw [hσ] at hk
  simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk
  refine ⟨regs, A, hw, ?_⟩
  rw [e, hσ, ← hk]
  simp only [updHeap, Function.update_idem]

theorem TailForm.setThreadState {σ0 : State Unit} {ct : ObjRef} {t : Tcb} {s : ThreadState} {r : Option ObjRef}
    {σ : State Unit} (h : TailForm σ0 ct t s r σ) (st : ThreadState) {x : Unit × State Unit}
    (hx : x ∈ ((Fl4SpecA64.setThreadState ct st : SMonad Unit Unit) σ).1) : TailForm σ0 ct t st r x.2 := by
  obtain ⟨regs, A, hw, hσ⟩ := h
  unfold Fl4SpecA64.setThreadState at hx
  obtain ⟨⟨u, s1⟩, h1, g⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF h1
  cases e
  obtain ⟨A', hA⟩ := setThreadStateAct_frame g
  rw [hσ] at hk
  simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk
  refine ⟨regs, A', hw, ?_⟩
  rw [hA]
  simp only [updHeap, hσ, ← hk, Function.update_idem]

theorem TailForm.base {σ : State Unit} {ct : ObjRef} {t : Tcb} (hk : σ.kheap ct = some (.tcb t)) :
    TailForm σ ct t t.tcbState t.tcbExt.tcbRunVcpu σ := by
  refine ⟨t.tcbArch.tcbContext.userRegs, σ.schedulerAction, fun _ _ => rfl, ?_⟩
  have e1 : ({ t with tcbArch := setRegs t.tcbArch t.tcbArch.tcbContext.userRegs, tcbState := t.tcbState, tcbExt := { t.tcbExt with tcbRunVcpu := t.tcbExt.tcbRunVcpu } } : Tcb) = t := rfl
  rw [e1, ← hk, Function.update_eq_self]

/-- The last six steps of `fl4CompleteRun` (copied from its `do` block). -/
def completeTail (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) : SMonad Unit Unit := do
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

/-- **The tail is one net write**: `ct`'s TCB with a new register file, in `running`, run link dropped. -/
theorem completeTail_net {σ : State Unit} {ct : ObjRef} {t : Tcb} (hk : σ.kheap ct = some (.tcb t))
    (stop : RunStop) (w1 w2 w3 : Word) {x : Unit × State Unit}
    (hx : x ∈ ((completeTail ct stop w1 w2 w3 : SMonad Unit Unit) σ).1) : TailForm σ ct t .running none x.2 := by
  unfold completeTail at hx
  obtain ⟨y1, h1, g1⟩ := bind_mem hx
  have T1 := (TailForm.base hk).setRunVcpuNone h1
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have T2 := T1.asUser (URO.setRegister _ _ (by decide)) h2
  obtain ⟨y3, h3, g3⟩ := bind_mem g2
  have T3 := T2.asUser (f := do setRegister .x2 stop.word; setRegister .x3 w1; setRegister .x4 w2; setRegister .x5 w3)
    ((URO.setRegister _ _ (by decide)).bind fun _ => (URO.setRegister _ _ (by decide)).bind fun _ =>
      (URO.setRegister _ _ (by decide)).bind fun _ => URO.setRegister _ _ (by decide)) h3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have T4 := T3.asUser (URO.setRegister msg_info_register _ (by decide)) (by unfold setMessageInfo at h4; exact h4)
  obtain ⟨y5, h5, g5⟩ := bind_mem g4
  have T5 := T4.asUser (f := do let ip ← getRegister nextInstructionRegister; setRegister faultRegister ip)
    ((URO.getRegister _).bind fun _ => URO.setRegister _ _ (by decide)) h5
  exact T5.setThreadState _ g5

variable {L : Type} {aag : PASA L}

/-- **The tail is one `tcbVcpuComplete` atom** (S0 delta 6): `Integrity` (guarded by `mayActivate`) and `PasRefined` (the new TCB
confers no edge the old one did not: `ObjShrink`). -/
theorem completeTail_int {σ : State Unit} {ct : ObjRef} {t : Tcb} (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hp : PasRefined aag σ) (hk : σ.kheap ct = some (.tcb t)) (hst : t.tcbState = .ext .runningVM)
    (stop : RunStop) (w1 w2 w3 : Word) {x : Unit × State Unit}
    (hx : x ∈ ((completeTail ct stop w1 w2 w3 : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨regs, A, hw, hσ⟩ := completeTail_net hk stop w1 w2 w3 hx
  let t' : Tcb := { t with tcbArch := setRegs t.tcbArch regs, tcbState := .running, tcbExt := { t.tcbExt with tcbRunVcpu := none } }
  have e : x.2 = { updHeap σ ct (.tcb t') with schedulerAction := A } := by rw [hσ]
  have hI : Integrity aag σ (updHeap σ ct (.tcb t')) :=
    Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.tcbVcpuComplete t regs hst hact hw))
  have hP : PasRefined aag (updHeap σ ct (.tcb t')) := by
    refine hp.of_shrink hk (new := .tcb t') ?_
    refine ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, rfl, ?_, ?_⟩
    · intro y hy; simp [tcbStToAuth, t'] at hy
    · intro ep r pl h; cases h
  have hq : FrameQ (updHeap σ ct (.tcb t')) { updHeap σ ct (.tcb t') with schedulerAction := A } :=
    { kheap := rfl, cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, machine := MachineKeep.refl _, arch := rfl }
  have hq' : FrameQT (updHeap σ ct (.tcb t')) { updHeap σ ct (.tcb t') with schedulerAction := A } :=
    { kheap := rfl, cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, machine := MachineKeep.refl _, arch := rfl }
  rw [e]
  exact ⟨hI.trans (Integrity.of_frameQ hq hm), hP.of_frameQ hq'⟩

end

end Fl4ProofsA64.P4
