/-
P4 (DESIGN.md §9), X2 W4, x86: **the user-level-fault and VM-fault entry tops** (`kernelEntryUser_integrity`, `kernelEntryVmFault_integrity`):
`EntryIntegrityX aag (.user n c) s σ` and `EntryIntegrityX aag (.vmf ad c ft) s σ` (`P4/AcBridge`).
`S3Ev.Out` of these entries is `fl4CallKernelVF … (.userLevelFault _ _)` / `(.vmFaultEvent ft)`; on `NR σ` under `virtKind = .none`
`fl4CallKernelVF_eqNR8` (`P3/VirtF13`) turns it into the plain `fl4CallKernel true ev`, whose event body is the gated fault delivery
(`gatedEvent_integrity`, `curFault_body`, `curVmFault_body`: `P4/AcEntryFaults`) and whose tail is `callKernel_integrity_of_event`.
Premises (`FaultPre`): [S] `BudgetSuff` and "current thread is the subject's" after the timestamp step; [J-bridge, W8] `IpcInvA`, `VfhSpecA`
there; [J-bridge] `SigInv` at the exit state of the gated body (`hSig`); plus `virtKind = .none`, `NR σ`, `[X86HwP]`.
-/
import Fl4Proofs.P4.AcEntryFaults
import Fl4Proofs.P4.AcBridge
import Fl4Proofs.P3.VirtF13

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3 Fl4AcBase

noncomputable section

section Gen

variable {Lb : Type} [HasIoAbs Lb] {aag : PASX Lb} {Sg : Set Fl4Spec.ObjRef}

/-- What the fault entries ask of the state after the timestamp step ([S] budget/own; [J-bridge] IPC facts). -/
def FaultPre (aag : PASX Lb) (σ : Fl4Spec.State Unit) : Prop :=
  ∀ x ∈ ((Fl4Spec.updateTimeStamp : Fl4Spec.SMonad Unit Unit) σ).1,
    BudgetSuff x.2 ∧ aag.objAbs x.2.curThread = aag.subject ∧ IpcInvA x.2 ∧ VfhSpecA x.2

/-- The gated shape of a fault event's body (`handleEvent`, `Fl4Spec/Syscall.lean`). -/
def gatedBody (body : Fl4Spec.SMonad Unit Unit) : Fl4Spec.SMonad Unit Unit := do
  Fl4Spec.updateTimeStamp
  let r ← Fl4Spec.checkBudgetRestart
  Fl4Spec.NonDet.when r body

/-- A gated fault event keeps `Integrity` and `PasRefined` through `callKernel`. -/
theorem callKernel_gated_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (rep : Bool) (ev : Fl4Spec.Event) (body : Fl4Spec.SMonad Unit Unit)
    (hev : Fl4Spec.fl4HandleEvent (Z := Unit) rep ev = Fl4Spec.withoutPreemption (gatedBody body))
    (P : Fl4Spec.State Unit → Prop) (hP : ∀ σ, P σ → PasRefined aag σ) (hF : ∀ σ, P σ → FaultPre aag σ)
    (hbody : ∀ τ, PasRefined aag τ → IpcInvA τ → VfhSpecA τ → aag.objAbs τ.curThread = aag.subject →
      ∀ y ∈ (body τ).1, Integrity aag τ y.2 ∧ PasRefined aag y.2)
    (hSig : ∀ σ, P σ → ∀ x ∈ (gatedBody body σ).1, SigInv aag Sg x.2) :
    IV aag P (Fl4Spec.fl4CallKernel rep ev : Fl4Spec.SMonad Unit Unit) (fun _ s => PasRefined aag s) := by
  refine callKernel_integrity_of_event (S := Sg) hm hact hfire rep ev P ?_
  intro σ hσ y hy
  rw [hev] at hy
  obtain ⟨a, s', hb, e⟩ := handleE_liftE_mem hy
  have G := gatedEvent_integrity hm body (hP σ hσ)
    (fun x hx => ⟨(hF σ hσ x hx).1, (hF σ hσ x hx).2.1⟩)
    (fun τ hτ hpτ => hbody τ hpτ (hF σ hσ _ hτ).2.2.1 (hF σ hσ _ hτ).2.2.2 (hF σ hσ _ hτ).2.1) (a, s') hb
  rw [e]
  exact ⟨G.1, hSig σ hσ (a, s') hb⟩

end Gen

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {Lb : Type} [HasIoAbs Lb] {aag : PASX Lb}
  {Sg : Set Fl4Spec.ObjRef}

/-- **The user-level-fault entry's integrity** (module docstring). -/
theorem kernelEntryUser_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hvk : Fl4Spec.virtKind = .none) (n c : U64) (s : S)
    (σ : Fl4Spec.State Unit) (hnr : Fl4Proofs.P3.VirtR7e.NR σ) (hp : PasRefined aag σ) (hF : FaultPre aag σ)
    (hSig : ∀ x ∈ (gatedBody (do
          let thread ← Fl4Spec.NonDet.gets fun s : Fl4Spec.State Unit => s.curThread
          Fl4Spec.handleFault thread (.userException (n.bv &&& Fl4Spec.mask 32) (c.bv &&& Fl4Spec.mask 28))) σ).1,
        SigInv aag Sg x.2) :
    EntryIntegrityX (st := st) (A := A) aag (S3Ev.user n c) s σ := by
  intro σ' hout
  have hout' : ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true
      (.userLevelFault n.bv c.bv) σ).1 := hout
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk (v3OnCore st s) (v3RemCur st s) true (.userLevelFault n.bv c.bv) hnr (fun c h => nomatch h)] at hout'
  refine (callKernel_gated_integrity (Sg := Sg) hm hact hfire true (.userLevelFault n.bv c.bv) _ rfl (fun τ => τ = σ)
    (fun _ h => h ▸ hp) (fun _ h => h ▸ hF) ?_ (fun _ h => h ▸ hSig) σ rfl ((), σ') hout').1
  intro τ hpτ hI hv hown y hy
  exact curFault_body hm hpτ hI hv hown _ y hy

/-- **The VM-fault entry's integrity** (module docstring). -/
theorem kernelEntryVmFault_integrity [X86HwP] (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate)
    (hfire : aag.mayFireTimers) (hvk : Fl4Spec.virtKind = .none) (ad c : U64) (ft : Fl4Spec.VMFaultType) (s : S)
    (σ : Fl4Spec.State Unit) (hnr : Fl4Proofs.P3.VirtR7e.NR σ) (hp : PasRefined aag σ) (hF : FaultPre aag σ)
    (hSig : ∀ x ∈ (gatedBody (do
          let thread ← Fl4Spec.NonDet.gets fun s : Fl4Spec.State Unit => s.curThread
          Fl4Spec.NonDetE.catch (Fl4Spec.handleVmFault thread ft) (Fl4Spec.handleFault thread)) σ).1,
        SigInv aag Sg x.2) :
    EntryIntegrityX (st := st) (A := A) aag (S3Ev.vmf ad c ft) s σ := by
  intro σ' hout
  have hout' : ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true
      (.vmFaultEvent ft) σ).1 := hout
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk (v3OnCore st s) (v3RemCur st s) true (.vmFaultEvent ft) hnr (fun c h => nomatch h)] at hout'
  refine (callKernel_gated_integrity (Sg := Sg) hm hact hfire true (.vmFaultEvent ft) _ rfl (fun τ => τ = σ)
    (fun _ h => h ▸ hp) (fun _ h => h ▸ hF) ?_ (fun _ h => h ▸ hSig) σ rfl ((), σ') hout').1
  intro τ hpτ hI hv hown y hy
  exact curVmFault_body hm hpτ hI hv hown ft y hy

end

end Fl4Proofs.P4
