/-
P4 x86_64 confidentiality **X-C1, `setNextInterrupt` and the unobserved scheduler fields** (A64 `ConfSchedSc` port, `MR`/`updF`).
* `setNextInterrupt` reads the current thread's context, the domain time and the release queue's head (possibly a silent thread) but writes only the
  machine state through `setDeadline` (`machineOpLift`, which keeps the FPU image: `xcb_lift`, `X86HwP.laws.deadline`). `McK` says "changes only
  machine fields the equivalences do not compare"; `McK.rr` turns it into `SchedEqX` and `AffectsEquivX` for any two runs: **no premise**.
* `updFX` replaces `reprogramTimer`, `consumedTime` and `curSc` (equal, or equal when readable) in both runs.
-/
import Fl4Proofs.P4.ConfSchedCommitX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The monad changes only machine fields the equivalences do not compare (the FPU image and enable bit are kept). -/
def McK {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, x.2 = { σ with machineState := x.2.machineState } ∧ XcbMKeep σ.machineState x.2.machineState ∧
    readFpuStateVal x.2.machineState.machineStateRest = readFpuStateVal σ.machineState.machineStateRest ∧
    x.2.machineState.fpuEnabled = σ.machineState.fpuEnabled

theorem McK.ofPres {α : Type} {m : SMonad DetExt α} (h : Pres m) : McK m := fun σ x hx => by
  have e := h σ x hx
  rw [e]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem McK.bindP {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, McK (f a)) : McK (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    have h2 := hf y.1 y.2 x h
    rw [hm σ y hy] at h2
    exact h2

theorem McK.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : McK m) (h' : McK m') : McK (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

theorem Pres.gets {α : Type} (f : State DetExt → α) : Pres (NonDet.gets f : SMonad DetExt α) := fun σ x hx => by
  have e : x = (f σ, σ) := hx
  rw [e]

theorem Pres.threadGet {α : Type} (f : Tcb → α) (t : ObjRef) : Pres (threadGet f t : SMonad DetExt α) := fun σ x hx => by
  obtain ⟨y, -, e⟩ := threadGet_memZ hx
  rw [e]

theorem Pres.assertOpt {α : Type} (o : Option α) : Pres (NonDet.assertOpt o : SMonad DetExt α) := fun σ x hx => (assertOpt_memZ hx).2

theorem Pres.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : Pres m) (h' : Pres m') : Pres (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

/-- `doMachineOp (setDeadline d)` keeps everything the equivalences compare. -/
theorem mk_setDeadline [X86HwP] (d : Word64) : McK (doMachineOp (setDeadline d) : SMonad DetExt Unit) := fun σ x hx => by
  obtain ⟨m, hm, ex⟩ := xcb_mop_mem hx
  obtain ⟨k, r, e⟩ := xcb_lift (X86HwP.laws.deadline d) hm
  rw [ex]
  exact ⟨rfl, k, r, e⟩

theorem setNextInterrupt_mk [X86HwP] : McK (setNextInterrupt : SMonad DetExt Unit) := by
  unfold setNextInterrupt
  dsimp only
  repeat' (first
    | apply mk_setDeadline
    | (refine McK.bindP ?_ fun _ => ?_)
    | apply McK.ite
    | exact McK.ofPres (Pres.pure _)
    | (refine Pres.bind ?_ fun _ => ?_)
    | apply Pres.ite
    | exact Pres.gets _
    | exact Pres.pure _
    | exact Pres.threadGet _ _
    | exact Pres.assertOpt _
    | exact Pres.getsThe _)

/-- Two runs of a monad that changes only unobserved machine fields stay `SchedEqX` and `AffectsEquivX`. -/
theorem McK.rr {α : Type} {m : SMonad DetExt α} (hm : McK m) (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t)
    (hA : AffectsEquivX aag l s t) {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨ex, k, f1, f2⟩ := hm s x hx
  obtain ⟨ey, k', f1', f2'⟩ := hm t y hy
  have hF : XcbFpuStep s.machineState t.machineState x.2.machineState y.2.machineState := fun h1 h2 =>
    ⟨by rw [f1, f1', h1], by rw [f2, f2', h2]⟩
  rw [ex, ey]
  exact ⟨fun c a => xcb_reads_machine (hS c a) k k' hF, fun hc => xcb_states_machine (hA hc) k k' hF⟩

theorem setNextInterrupt_rrX [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((setNextInterrupt : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setNextInterrupt : SMonad DetExt Unit) t).1) : SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  setNextInterrupt_mk.rr aag l hS hA hx hy

/-! ### The unobserved fields `reprogramTimer`, `curSc`, and the equal-by-hypothesis `consumedTime` -/

/-- A state with these three fields replaced. -/
abbrev updFX (s : State DetExt) (b : Bool) (c : Time) (cs : ObjRef) : State DetExt :=
  { s with reprogramTimer := b, consumedTime := c, curSc := cs }

omit [HasIoAbs L] in
theorem StatesEquivForX.updF {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (b b' : Bool) (c c' : Time) (cs cs' : ObjRef) :
    StatesEquivForX P Q R S T (updFX s b c cs) (updFX t b' c' cs') :=
  { h with }

/-- Replace the three fields in both runs: `consumedTime` must agree, `curSc` agree when readable. -/
theorem SchedEqX.updF {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (b b' : Bool) {c c' : Time} (hc : c = c') {cs cs' : ObjRef}
    (hcs : (SubjectReads aag.policy aag.subject (aag.objAbs cs) ∨ SubjectReads aag.policy aag.subject (aag.objAbs cs')) → cs = cs') :
    SchedEqX aag (updFX s b c cs) (updFX t b' c' cs') := fun c0 a0 =>
  { h c0 a0 with
    states := fun d hd => StatesEquivForX.updF ((h c0 a0).states d hd) b b' c c' cs cs'
    consumedTime := hc
    curSc := hcs }

theorem AffectsEquivX.updF {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (b b' : Bool) (c c' : Time)
    (cs cs' : ObjRef) : AffectsEquivX aag l (updFX s b c cs) (updFX t b' c' cs') :=
  fun hc => StatesEquivForX.updF (h hc) b b' c c' cs cs'

end
end Fl4Proofs.P4
