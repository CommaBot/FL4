/-
P4 (DESIGN.md §9), S4f (`hCR`), AArch64: **the write set of `fl4CompleteRun`** (module `AcVcpuCR`'s `EK`).

`EKm ct m`: every outcome of `m` is an `EK ct` step. The primitives of the end of a run write only the VCPU objects (type
preserving `setVcpu`), `ct`'s own TCB (`setRunVcpu`, `asUser`, `setThreadState`: the timeout handler is kept) and machine /
scheduler state. So `fl4CompleteRun ct …` and the guest-exit prefix (`updateTimeStamp`, the vTimer mask) are `EK ct` steps,
unconditionally. No premises.
-/
import Fl4ProofsA64.P4.AcVcpuCR

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

def EKm (ct : ObjRef) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ : State Unit, ∀ x ∈ (m σ).1, EK ct σ x.2

variable {ct : ObjRef}

theorem EKm.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : EKm ct m) (h2 : ∀ a, EKm ct (f a)) :
    EKm ct (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem EKm.same {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : EKm ct m :=
  fun σ x hx => by rw [h σ x hx]; exact EK.refl _ _

theorem EKm.ck {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2.curThread = σ.curThread ∧ x.2.kheap = σ.kheap) :
    EKm ct m := fun σ x hx => EK.of_ck (h σ x hx).1 (h σ x hx).2

theorem EKm.pure {α : Type} (a : α) : EKm ct (Pure.pure a : SMonad Unit α) := EKm.same fun σ x hx => by rw [pure_mem hx]
theorem EKm.gets {α : Type} (f : State Unit → α) : EKm ct (NonDet.gets f : SMonad Unit α) :=
  EKm.same fun σ x hx => by
    have : x = (f σ, σ) := hx
    rw [this]
theorem EKm.assert (c : Prop) : EKm ct (NonDet.assert c : SMonad Unit Unit) := EKm.same fun σ x hx => by
  obtain ⟨-, e⟩ := hx
  rw [e]
theorem EKm.fail {α : Type} : EKm ct (NonDet.fail : SMonad Unit α) := fun _ x hx => absurd hx (by simp [NonDet.fail])

theorem EKm.modify (f : State Unit → State Unit) (h : ∀ s, (f s).curThread = s.curThread ∧ (f s).kheap = s.kheap) :
    EKm ct (NonDet.modify f : SMonad Unit Unit) := EKm.ck fun σ x hx => by
  have e : x = ((), f σ) := hx
  rw [e]; exact h σ

theorem EKm.doMachineOp {α : Type} (m : NonDet MachineState α) : EKm ct (doMachineOp m : SMonad Unit α) :=
  EKm.ck fun σ x hx => by
    obtain ⟨ms', e, -⟩ := doMachineOp_mem hx
    rw [e]; exact ⟨rfl, rfl⟩

theorem EKm.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : EKm ct m) : EKm ct (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact EKm.pure _

theorem EKm.ite {α : Type} {c : Prop} [Decidable c] {a b : SMonad Unit α} (h1 : EKm ct a) (h2 : EKm ct b) :
    EKm ct (if c then a else b) := by split <;> assumption

theorem EKm.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, EKm ct (f a)) : ∀ l, EKm ct (NonDet.mapMx f l)
  | [] => EKm.pure ()
  | a :: l => show EKm ct (f a >>= fun _ => NonDet.mapMx f l) from EKm.bind (h a) fun _ => EKm.mapMx h l

theorem EKm.mapM {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, EKm ct (f a)) : ∀ l, EKm ct (NonDet.mapM f l)
  | [] => EKm.pure _
  | a :: l => show EKm ct (f a >>= fun b => NonDet.mapM f l >>= fun bs => Pure.pure (b :: bs)) from
      EKm.bind (h a) fun _ => EKm.bind (EKm.mapM h l) fun _ => EKm.pure _

theorem EKm.getVcpu (p : ObjRef) : EKm ct (Fl4SpecA64.getVcpu p : SMonad Unit Vcpu) :=
  EKm.same fun _ _ hx => getVcpu_same hx

theorem EKm.getsTheTcb (p : ObjRef) : EKm ct (NonDet.getsThe (getTcb p) : SMonad Unit Tcb) :=
  EKm.same fun σ x hx => (getsTheTcb_mem hx).2

theorem EKm.getCap (p : CslotPtr) : EKm ct (getCap p : SMonad Unit Cap) := EKm.same fun σ x hx => (getCap_memC hx).2

/-- A type-preserving write of a VCPU object. -/
theorem EKm.setVcpu (p : ObjRef) (v : Vcpu) : EKm ct (Fl4SpecA64.setVcpu p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setVcpu at hx
  obtain ⟨old, hk, ht, hx2⟩ := setObject_type hx
  have hold : ∃ a, old = .archObj a := by
    cases old <;> simp [aType] at ht ⊢
    all_goals (split at ht <;> simp at ht)
  obtain ⟨a, rfl⟩ := hold
  rw [hx2]
  have hne : ∀ q, q ≠ p → (updHeap σ p (.archObj (.vcpu v))).kheap q = σ.kheap q := fun q hq => by
    simp [updHeap, Function.update_of_ne hq]
  refine { cur := rfl, ep := fun q y => ?_, tcb := fun q _ t h => ?_, self := fun t h => ?_ }
  · by_cases hq : q = p
    · subst hq; simp [updHeap, hk]
    · rw [hne q hq]
  · by_cases hq : q = p
    · subst hq; rw [hk] at h; cases h
    · rw [hne q hq]; exact h
  · by_cases hq : ct = p
    · subst hq; rw [hk] at h; cases h
    · exact ⟨t, by rw [hne ct hq]; exact h, rfl⟩

theorem EKm.asUser {α : Type} (f : UserMonad α) : EKm ct (Fl4SpecA64.asUser ct f : SMonad Unit α) := by
  intro σ x hx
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
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  exact EK.of_ctSet rfl hk rfl rfl

/-- A read of another thread's register through `asUser` rewrites its TCB with itself. -/
theorem EKm.asUserGet (t : ObjRef) (r : Register) : EKm ct (Fl4SpecA64.asUser t (getRegister r) : SMonad Unit Word) := by
  intro σ x hx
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
  have hu : (a, uc') = ((archTcbContextGet tc.tcbArch).userRegs r, archTcbContextGet tc.tcbArch) := h3.1
  obtain ⟨-, hu'⟩ := Prod.mk.inj hu
  subst hu'
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  refine EK.of_ck rfl ?_
  funext q
  by_cases hq : q = t
  · subst hq
    have et : ({ tc with tcbArch := archTcbContextSet (archTcbContextGet tc.tcbArch) tc.tcbArch } : Tcb) = tc := by
      cases tc; rfl
    simp [updHeap, hk, et]
  · simp [updHeap, Function.update_of_ne hq]

theorem EKm.setRunVcpu (v : Option ObjRef) : EKm ct (Fl4SpecA64.setRunVcpu ct v : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setRunVcpu at hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF hx
  rw [e]
  exact EK.of_ctSet rfl hk rfl rfl

theorem EKm.setThreadState (st : ThreadState) : EKm ct (Fl4SpecA64.setThreadState ct st : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setThreadState at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF h1
  cases e
  have hs : EKm ct (setThreadStateAct ct : SMonad Unit Unit) := by
    unfold setThreadStateAct
    refine EKm.bind (EKm.gets _) fun _ => EKm.bind (EKm.gets _) fun _ => EKm.bind (EKm.gets _) fun _ => ?_
    unfold setSchedulerAction
    exact EKm.when (EKm.modify _ fun _ => ⟨rfl, rfl⟩)
  have g' : x ∈ ((setThreadStateAct ct : SMonad Unit Unit) (updHeap σ ct (.tcb { tc with tcbState := st }))).1 := g
  have E1 : EK ct σ (updHeap σ ct (.tcb { tc with tcbState := st })) := EK.of_ctSet rfl hk rfl rfl
  exact E1.trans (hs _ x g')

/-- Closes `EKm` goals made of binds, guards, loops, VCPU writes, `ct`'s register / run-link writes, machine operations. -/
macro "ekv" : tactic => `(tactic| repeat' first
  | exact EKm.pure _
  | exact EKm.gets _
  | exact EKm.fail
  | exact EKm.assert _
  | exact EKm.doMachineOp _
  | exact EKm.getVcpu _
  | exact EKm.getsTheTcb _
  | exact EKm.setVcpu _ _
  | exact EKm.asUser _
  | exact EKm.asUserGet _ _
  | exact EKm.setRunVcpu _
  | exact EKm.modify _ (fun _ => ⟨rfl, rfl⟩)
  | refine EKm.when ?_
  | refine EKm.mapMx (fun _ => ?_) _
  | refine EKm.mapM (fun _ => ?_) _
  | refine EKm.bind ?_ (fun _ => ?_)
  | refine EKm.ite ?_ ?_
  | split)

theorem EKm.vcpuDisable (o : Option ObjRef) : EKm ct (Fl4SpecA64.vcpuDisable o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuDisable vgicUpdate Fl4SpecA64.vcpuUpdate Fl4SpecA64.vcpuSaveReg
  ekv

theorem EKm.vcpuInvalidateActive : EKm ct (Fl4SpecA64.vcpuInvalidateActive : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuInvalidateActive
  refine EKm.bind (EKm.gets _) fun c => ?_
  rcases c with _ | ⟨p, b⟩
  swap
  cases b
  all_goals
    dsimp only
    repeat' first
      | exact EKm.vcpuDisable _
      | exact EKm.pure _
      | exact EKm.modify _ (fun _ => ⟨rfl, rfl⟩)
      | refine EKm.bind ?_ (fun _ => ?_)

theorem EKm.vcpuSave (o : Option (ObjRef × Bool)) : EKm ct (Fl4SpecA64.vcpuSave o : SMonad Unit Unit) := by
  unfold Fl4SpecA64.vcpuSave disableVirtTimer vcpuSaveRegRange vgicUpdateLr vgicUpdate Fl4SpecA64.vcpuUpdate
    Fl4SpecA64.vcpuSaveReg
  ekv

theorem EKm.fl4VcpuFlush (vc : ObjRef) : EKm ct (Fl4SpecA64.fl4VcpuFlush vc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4VcpuFlush
  refine EKm.bind (EKm.gets _) fun _ => EKm.when ?_
  unfold vcpuFlush
  exact EKm.bind (EKm.gets _) fun c => EKm.when (EKm.bind (EKm.vcpuSave c) fun _ => EKm.vcpuInvalidateActive)

theorem EKm.fl4ReadStateToFrame (vc frame : ObjRef) (m : Word) :
    EKm ct (Fl4SpecA64.fl4ReadStateToFrame vc frame m : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4ReadStateToFrame copyRegsToFrame fl4VcpuGet storeWordOffs
  ekv

/-- **`fl4CompleteRun ct`** writes only the VCPU objects and `ct`'s own TCB (the timeout handler is kept). -/
theorem EKm.fl4CompleteRun (stop : RunStop) (w1 w2 w3 : Word) :
    EKm ct (Fl4SpecA64.fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fl4CompleteRun getRunVcpu threadGet
  refine EKm.bind (EKm.bind (EKm.getsTheTcb _) fun _ => EKm.pure _) fun vo => ?_
  rcases vo with _ | vc
  · exact EKm.pure _
  refine EKm.bind (EKm.fl4VcpuFlush _) fun _ => EKm.bind (EKm.getVcpu _) fun v => ?_
  refine EKm.bind (EKm.when ?_) fun _ => ?_
  · refine EKm.bind (EKm.getCap _) fun buf => ?_
    split
    · exact EKm.when (EKm.fl4ReadStateToFrame _ _ _)
    · exact EKm.pure _
  refine EKm.bind (by unfold fl4VcpuExtUpdate; exact EKm.bind (EKm.getVcpu _) fun _ => EKm.setVcpu _ _) fun _ => ?_
  refine EKm.bind (EKm.setRunVcpu _) fun _ => EKm.bind (EKm.asUser _) fun _ => EKm.bind (EKm.asUser _) fun _ => ?_
  refine EKm.bind (by unfold setMessageInfo; exact EKm.asUser _) fun _ => EKm.bind (EKm.asUser _) fun _ => ?_
  exact EKm.setThreadState _

end

end Fl4ProofsA64.P4
