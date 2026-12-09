/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the fault events of `handleEvent`** (A64 `ConfTopEvent`): `unknownSyscall`,
`userLevelFault` and `vmFaultEvent`. Each updates the time, checks the budget and hands a fault of the current thread to `handleFault`.
Premises: [S] `FaultEvPreX`, on outcomes of the time and budget stages: `CbrPreX`, a readable current thread and `FaultArmPreX` (a handler
already waiting). **[P] `FaultAddrAgreeX`, on the `vmFaultEvent` arm only**: the fault address register (`getFaultAddressVal`, CR2) read in
the trap agrees in the two runs (A64 `SyndromeAgree`). No [J]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSyscallEventX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The shared prefix of the fault events. -/
def evPfxX (B : SMonad DetExt Unit) : SMonad DetExt Unit := do
  updateTimeStamp
  let restart ← checkBudgetRestart
  NonDet.when restart B

/-- [S] The pairs after the time stamp and after a successful budget check. -/
def FaultEvPreX (aag : PASX L) (l : L) (Q : State DetExt → State DetExt → Prop) (s t : State DetExt) : Prop :=
  ∀ s1 t1, ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1 → ((), t1) ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1 →
    CbrPreX aag l s1 t1 ∧ ∀ s2 t2, (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 →
      (true, t2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) t1).1 → Q s2 t2

theorem evPfx_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {B : SMonad DetExt Unit} {Q : State DetExt → State DetExt → Prop} (h : FaultEvPreX aag l Q s t)
    (hB : ∀ s2 t2, ReadsEquivX aag s2 t2 → AffectsEquivX aag l s2 t2 → Q s2 t2 → ERun aag l B s2 t2) :
    ERun aag l (evPfxX B) s t := fun x hx y hy => by
  refine ⟨rfl, ?_⟩
  unfold evPfxX at hx hy
  obtain ⟨a, ha, hx⟩ := bind_mem hx
  obtain ⟨b, hb, hy⟩ := bind_mem hy
  have I1 := updateTimeStamp_rrX aag l hI hA ha hb
  obtain ⟨p, k⟩ := h a.2 b.2 ha hb
  obtain ⟨c, hc, hx⟩ := bind_mem hx
  obtain ⟨d, hd, hy⟩ := bind_mem hy
  have I2 := checkBudgetRestart_rrX aag l I1.1 I1.2 p.sc p.cur p.hasSc p.hasT p.tsc p.sw p.swSc p.mid p.midT p.post hc hd
  obtain ⟨e, I2, A2⟩ := I2
  unfold NonDet.when at hx hy
  rw [← e] at hy
  cases hr : c.1 with
  | false =>
    rw [hr, if_neg (by simp)] at hx hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; exact ⟨I2, A2⟩
  | true =>
    rw [hr, if_pos rfl] at hx hy
    have hc' : (true, c.2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) a.2).1 := by rw [← hr]; exact hc
    have hd' : (true, d.2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) b.2).1 := by rw [← hr, e]; exact hd
    exact (hB c.2 d.2 I2 A2 (k c.2 d.2 hc' hd') x hx y hy).2

/-- [S] The current thread is readable and its fault has a waiting handler. -/
def CurFaultX (aag : PASX L) (f : Fault) (s t : State DetExt) : Prop :=
  aag.canRead s.curThread ∧ FaultArmPreX aag true s.curThread f s t

theorem curFault_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {f : Fault}
    (h : CurFaultX aag f s t) : ERun aag l (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread f : SMonad DetExt Unit) s t := fun x hx y hy => by
  have g : ∀ σ : State DetExt, (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) σ = ({(σ.curThread, σ)}, False) :=
    fun σ => rfl
  rw [nd_bind_one (g s)] at hx
  rw [nd_bind_one (g t), ← hI.curThread] at hy
  exact faultArm_rrX (blocking := true) hI hA h.1 f h.2 x hx y hy

theorem unknownSyscall_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (n : Nat)
    (h : FaultEvPreX aag l (CurFaultX aag (.unknownSyscallException (BitVec.ofNat 64 n))) s t) :
    ERun aag l (handleEvent (.unknownSyscall n) : PMonad DetExt Unit) s t := by
  have e : (handleEvent (.unknownSyscall n) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.unknownSyscallException (BitVec.ofNat 64 n)))) := rfl
  rw [e]
  exact liftE_rr (evPfx_rrX hI hA h (fun _ _ I A q => curFault_rrX I A q))

theorem userLevelFault_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (w1 w2 : Word) (h : FaultEvPreX aag l (CurFaultX aag (.userException (w1 &&& mask 32) (w2 &&& mask 28))) s t) :
    ERun aag l (handleEvent (.userLevelFault w1 w2) : PMonad DetExt Unit) s t := by
  have e : (handleEvent (.userLevelFault w1 w2) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.userException (w1 &&& mask 32) (w2 &&& mask 28)))) := rfl
  rw [e]
  exact liftE_rr (evPfx_rrX hI hA h (fun _ _ I A q => curFault_rrX I A q))

/-- **[P]** The fault address register agrees in the two runs. -/
def FaultAddrAgreeX (s t : State DetExt) : Prop := getFaultAddressVal s.machineState = getFaultAddressVal t.machineState

theorem getFault_eqX (σ : State DetExt) :
    (doMachineOp getFaultAddress : SMonad DetExt Word) σ = ({(getFaultAddressVal σ.machineState, σ)}, False) := by
  unfold doMachineOp
  rw [nd_bind_one (show (NonDet.gets fun s : State DetExt => s.machineState : SMonad DetExt MachineState) σ
    = ({(σ.machineState, σ)}, False) from rfl)]
  have sel : (NonDet.selectF (getFaultAddress σ.machineState) : SMonad DetExt (Word × MachineState)) σ
      = ({((getFaultAddressVal σ.machineState, σ.machineState), σ)}, False) := by
    unfold NonDet.selectF getFaultAddress NonDet.gets
    refine Prod.ext ?_ rfl
    ext x
    obtain ⟨a, b⟩ := x
    simp [Prod.ext_iff]
  rw [nd_bind_one sel]
  dsimp only
  rw [nd_bind_one (show (NonDet.modify fun state : State DetExt => { state with machineState := σ.machineState } : SMonad DetExt Unit) σ
    = ({((), σ)}, False) from rfl)]
  rfl

/-- The fault `handleVmFault` raises. -/
def vmFaultX (ft : VMFaultType) (addr err : Word) : Fault :=
  match ft with
  | .x64DataFault => .archFault (.vmFault addr [0, err &&& mask 5])
  | .x64InstructionFault => .archFault (.vmFault addr [1, err &&& mask 5])

/-- [S]/[P] The premises of the `vmFaultEvent` arm on the pair after the budget check. -/
def VmPreX (aag : PASX L) (ft : VMFaultType) (s t : State DetExt) : Prop :=
  FaultAddrAgreeX s t ∧ ∃ x, s.kheap s.curThread = some (.tcb x) ∧
    CurFaultX aag (vmFaultX ft (getFaultAddressVal s.machineState) (x.tcbArch.tcbContext.userRegs .errorRegister)) s t

theorem handleVmFault_eqX (ft : VMFaultType) {σ : State DetExt} {thread : ObjRef} {x : Tcb} (hk : σ.kheap thread = some (.tcb x)) :
    (handleVmFault thread ft : FMonad DetExt Unit) σ
      = ({(Except.error (vmFaultX ft (getFaultAddressVal σ.machineState) (x.tcbArch.tcbContext.userRegs .errorRegister)), σ)}, False) := by
  unfold handleVmFault
  rw [hiOkEX (hiLiftX (getFault_eqX σ)), hiOkEX (hiLiftX (asUser_getRegister_eq hk .errorRegister))]
  cases ft <;> rfl

theorem vmFault_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (ft : VMFaultType)
    (h : FaultEvPreX aag l (VmPreX aag ft) s t) : ERun aag l (handleEvent (.vmFaultEvent ft) : PMonad DetExt Unit) s t := by
  have e : (handleEvent (.vmFaultEvent ft) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      NonDetE.catch (handleVmFault thread ft) (handleFault thread))) := rfl
  rw [e]
  refine liftE_rr (evPfx_rrX hI hA h (fun u v I A q => ?_))
  obtain ⟨ag, x, hk, hc, arm⟩ := q
  have hk' : v.kheap u.curThread = some (.tcb x) := by rw [← kheap_obsX I A (Or.inl hc)]; exact hk
  have run : ∀ σ : State DetExt, σ.curThread = u.curThread → σ.kheap u.curThread = some (.tcb x) →
      ((do
        let thread ← NonDet.gets fun s : State DetExt => s.curThread
        NonDetE.catch (handleVmFault thread ft) (handleFault thread) : SMonad DetExt Unit)) σ
        = (handleFault u.curThread (vmFaultX ft (getFaultAddressVal σ.machineState) (x.tcbArch.tcbContext.userRegs .errorRegister))
            : SMonad DetExt Unit) σ := fun σ hs hσ => by
    have g : (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) σ = ({(u.curThread, σ)}, False) := by rw [← hs]; rfl
    rw [nd_bind_one g]
    show (NonDet.bind (ExceptT.run (handleVmFault u.curThread ft : FMonad DetExt Unit)) _) σ = _
    exact (nd_bind_one' (m := ExceptT.run (handleVmFault u.curThread ft : FMonad DetExt Unit)) (handleVmFault_eqX ft hσ) _).trans rfl
  intro a ha b hb
  rw [run u rfl hk] at ha
  rw [run v I.curThread.symm hk', ← ag] at hb
  exact faultArm_rrX (blocking := true) I A hc _ arm a ha b hb

end

end Fl4Proofs.P4
