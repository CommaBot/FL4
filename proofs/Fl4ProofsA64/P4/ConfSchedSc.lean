/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, `scAndTimer`** (l4v `sc_and_timer`: `switchSchedContext`, `commitTime`, `setNextInterrupt`).

* `setNextInterrupt` reads the current thread's context, the domain time and the release queue's head (possibly a silent thread) but writes only
  `machineStateRest` (`setDeadline` = `machineOpLift`): not compared by `ReadsEquiv` (`MR`, `setNextInterrupt_mr`): **no premise**.
* **A real MCS accounting channel** (Architect ruling 2026-12-08): `switchSchedContext` runs `commitTime` only `when reprogramTimer`, and `reprogramTimer` is set by popping a release-queue
  head (a silent head in one run only). `commitTime` zeroes `consumedTime` and charges the current context: so the two runs must agree on whether it runs unless `consumedTime = 0`.
  **[S] `ScFlag`**: `s.consumedTime = 0`, or the flag `reprogramTimer ∨ (the thread's context ≠ curSc)` is the same in both runs.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedAwaken
import Fl4ProofsA64.P4.ConfSchedCtx

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The monad leaves the state alone. -/
def Pres {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ

/-- The monad changes only `machineStateRest`. -/
def MR {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ∃ r, x.2 = { σ with machineState := { σ.machineState with machineStateRest := r } }

theorem Pres.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, Pres (f a)) : Pres (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    exact (hf _ _ x h).trans (hm σ y hy)

theorem MR.bindP {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, MR (f a)) : MR (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    obtain ⟨r, hr⟩ := hf _ _ x h
    rw [hm σ y hy] at hr
    exact ⟨r, hr⟩

theorem Pres.pure {α : Type} (a : α) : Pres (NonDet.pure a : SMonad DetExt α) := fun σ x hx => by
  have e : x = (a, σ) := hx
  rw [e]

theorem Pres.gets {α : Type} (f : State DetExt → α) : Pres (NonDet.gets f : SMonad DetExt α) := fun σ x hx => by
  have e : x = (f σ, σ) := hx
  rw [e]

theorem Pres.threadGet {α : Type} (f : Tcb → α) (t : ObjRef) : Pres (threadGet f t : SMonad DetExt α) := fun σ x hx => by
  obtain ⟨y, -, e⟩ := threadGet_memZ hx
  rw [e]

theorem Pres.assertOpt {α : Type} (o : Option α) : Pres (NonDet.assertOpt o : SMonad DetExt α) := fun σ x hx => (assertOpt_memZ hx).2

theorem Pres.getsThe {α : Type} (f : State DetExt → Option α) : Pres (NonDet.getsThe f : SMonad DetExt α) := fun σ x hx => (getsThe_mem' hx).2

theorem Pres.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : Pres m) (h' : Pres m') : Pres (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

theorem MR.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : MR m) (h' : MR m') : MR (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

theorem bindN_mem {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ} (h : x ∈ ((m >>= f) s).1) :
    ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1 := h

/-- `machineRestLift` changes only `machineStateRest`. -/
theorem mrl_out {f : MachineRestMonad Unit} {ms : MachineState} {x : Unit × MachineState} (h : x ∈ ((machineRestLift f : MachineMonad Unit) ms).1) :
    ∃ mr', x.2 = { ms with machineStateRest := mr' } := by
  unfold machineRestLift at h
  obtain ⟨a1, ha1, h1⟩ := bindN_mem h
  have e1 : a1 = (ms.machineStateRest, ms) := ha1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨a2, ha2, h2⟩ := bindN_mem h1
  obtain ⟨ha2a, ha2b⟩ := ha2
  obtain ⟨a3, ha3, h3⟩ := bindN_mem h2
  have e3 : a3 = ((), { a2.2 with machineStateRest := a2.1.2 }) := ha3
  have e4 : x = (a3.1, a3.2) := h3
  rw [e4, e3, ha2b]
  exact ⟨_, rfl⟩

/-- `doMachineOp (setDeadline d)` changes only `machineStateRest`. -/
theorem mr_setDeadline (d : Word64) : MR (doMachineOp (setDeadline d) : SMonad DetExt Unit) := fun σ x hx => by
  unfold doMachineOp at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.machineState, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨hy2a, hy2b⟩ := hy2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), { y2.2 with machineState := y2.1.2 }) := hy3
  have e4 : x = (y3.1, y3.2) := h3
  obtain ⟨mr', hm⟩ := mrl_out (f := _) (ms := σ.machineState) (x := y2.1) hy2a
  refine ⟨mr', ?_⟩
  rw [e4, e3, hy2b]
  show { σ with machineState := y2.1.2 } = _
  rw [hm]

theorem setNextInterrupt_mr : MR (setNextInterrupt : SMonad DetExt Unit) := by
  unfold setNextInterrupt
  dsimp only
  repeat' (first | apply mr_setDeadline | (refine MR.bindP ?_ fun _ => ?_) | apply MR.ite | exact Pres.gets _ | exact Pres.pure _ |
    exact Pres.threadGet _ _ | exact Pres.assertOpt _ | exact Pres.getsThe _)

/-! ### The unobserved fields: `reprogramTimer`, `machineStateRest`, and the equal-by-hypothesis `consumedTime`, `curSc` -/

/-- A state with these four fields replaced. -/
abbrev updF (s : State DetExt) (b : Bool) (c : Time) (cs : ObjRef) (r : MachineStateRest) : State DetExt :=
  { s with reprogramTimer := b, consumedTime := c, curSc := cs, machineState := { s.machineState with machineStateRest := r } }

theorem StatesEquivFor.updF {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (b b' : Bool) (c c' : Time) (cs cs' : ObjRef) (r r' : MachineStateRest) :
    StatesEquivFor P Q R S (updF s b c cs r) (updF t b' c' cs' r') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

/-- Replace the four fields in both runs: `consumedTime` must agree, `curSc` agree when readable. -/
theorem SchedEq.updF {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (b b' : Bool) {c c' : Time} (hc : c = c') {cs cs' : ObjRef}
    (hcs : (SubjectReads aag.policy aag.subject (aag.objAbs cs) ∨ SubjectReads aag.policy aag.subject (aag.objAbs cs')) → cs = cs')
    (r r' : MachineStateRest) : SchedEq aag (updF s b c cs r) (updF t b' c' cs' r') := fun c0 a0 =>
  { h c0 a0 with
    states := fun d hd => StatesEquivFor.updF ((h c0 a0).states d hd) b b' c c' cs cs' r r'
    consumedTime := hc
    curSc := hcs }

theorem AffectsEquiv.updF {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (b b' : Bool) (c c' : Time) (cs cs' : ObjRef)
    (r r' : MachineStateRest) : AffectsEquiv aag l (updF s b c cs r) (updF t b' c' cs' r') :=
  fun hc => StatesEquivFor.updF (h hc) b b' c c' cs cs' r r'

/-- A run that changes only `machineStateRest` and `reprogramTimer` is `SchedEq` and `AffectsEquiv` to its own start. -/
theorem self_updF (aag : PASA L) (l : L) (σ : State DetExt) (b : Bool) (r : MachineStateRest) :
    SchedEq aag σ (updF σ b σ.consumedTime σ.curSc r) ∧ AffectsEquiv aag l σ (updF σ b σ.consumedTime σ.curSc r) :=
  ⟨(SchedEq.refl aag σ).updF σ.reprogramTimer b rfl (fun _ => rfl) σ.machineState.machineStateRest r,
    (AffectsEquiv.refl aag l σ).updF σ.reprogramTimer b _ _ σ.curSc σ.curSc σ.machineState.machineStateRest r⟩

end

end Fl4ProofsA64.P4
