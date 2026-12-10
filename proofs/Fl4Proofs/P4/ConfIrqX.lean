/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, `invokeIrqControl`** (l4v `invoke_irq_control_reads_respects`, `set_irq_state_reads_respects`,
`arch_invoke_irq_handler` ack).

The IRQ writes are `interruptStates`, `archState.x64IrqState` (both `EquivForX Q`) and `irqMasks` (unconditionally equal). Both runs write the
same IRQ with the same value (a constant or a masked invocation argument), so `Function.update` keeps every equivalence. `ioapicMapPinToVector`
is `machineOpLift` of an operation that keeps the FPU image (`xcb_rr_machineOpLift`, the existing `X86HwP`). The cap insertion is `capInsert_rr`
(the CDT is not touched by the IRQ writes). Not covered: `setIRQHandler` / `clearIRQHandler` (they depend on `capDeleteOne`). No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P4.ConfHoareX
import Fl4Proofs.P4.AcX86Hw

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The write of `interruptStates`, of `x64IrqState` and of `irqMasks`. -/
def irqU (s : State DetExt) (irq : Irq) (v : IrqState) : State DetExt :=
  { s with interruptStates := Function.update s.interruptStates irq v }

def xirqU (s : State DetExt) (irq : Irq) (v : X64IRQState) : State DetExt :=
  { s with archState := { s.archState with x64IrqState := Function.update s.archState.x64IrqState irq v } }

def maskU (s : State DetExt) (irq : Irq) (b : Bool) : State DetExt :=
  { s with machineState := { s.machineState with irqMasks := Function.update s.machineState.irqMasks irq b } }

theorem upd_equiv {β : Type} {Q : Irq → Prop} {f g : Irq → β} (h : ∀ x, Q x → f x = g x) (irq : Irq) (v : β) :
    ∀ x, Q x → Function.update f irq v x = Function.update g irq v x := fun x hx => by
  by_cases e : x = irq
  · subst e; simp
  · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h x hx

omit [HasIoAbs L] in
theorem sef_irqU {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (irq : Irq) (v : IrqState) :
    StatesEquivForX P Q R S T (irqU s irq v) (irqU t irq v) :=
  { h with irqStates := fun x hx => upd_equiv (fun y hy => h.irqStates y hy) irq v x hx }

omit [HasIoAbs L] in
theorem sef_xirqU {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (irq : Irq) (v : X64IRQState) :
    StatesEquivForX P Q R S T (xirqU s irq v) (xirqU t irq v) :=
  { h with x64Irq := fun x hx => upd_equiv (fun y hy => h.x64Irq y hy) irq v x hx }

omit [HasIoAbs L] in
theorem sef_maskU {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (irq : Irq) (b : Bool) :
    StatesEquivForX P Q R S T (maskU s irq b) (maskU t irq b) :=
  { h with irqMasks := (by
      show Function.update s.machineState.irqMasks irq b = Function.update t.machineState.irqMasks irq b
      rw [h.irqMasks]) }

theorem irqU_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (irq : Irq)
    (v : IrqState) : ReadsEquivX aag (irqU s irq v) (irqU t irq v) ∧ AffectsEquivX aag l (irqU s irq v) (irqU t irq v) :=
  ⟨{ hI with states := fun d hd => sef_irqU (hI.states d hd) irq v }, fun hc => sef_irqU (hA hc) irq v⟩

theorem xirqU_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (irq : Irq)
    (v : X64IRQState) : ReadsEquivX aag (xirqU s irq v) (xirqU t irq v) ∧ AffectsEquivX aag l (xirqU s irq v) (xirqU t irq v) :=
  ⟨{ hI with states := fun d hd => sef_xirqU (hI.states d hd) irq v }, fun hc => sef_xirqU (hA hc) irq v⟩

theorem maskU_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (irq : Irq)
    (b : Bool) : ReadsEquivX aag (maskU s irq b) (maskU t irq b) ∧ AffectsEquivX aag l (maskU s irq b) (maskU t irq b) :=
  ⟨{ hI with states := fun d hd => sef_maskU (hI.states d hd) irq b }, fun hc => sef_maskU (hA hc) irq b⟩

/-! ### The runs -/

theorem mask_mem {b : Bool} {irq : Irq} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) s).1) : x.2 = maskU s irq b := by
  obtain ⟨m, hm, ex⟩ := xcb_mop_mem hx
  have e : m = { s.machineState with irqMasks := Function.update s.machineState.irqMasks irq b } := (Prod.mk.inj hm).2
  rw [ex, e]; rfl

theorem setIrqState_mem {st : IrqState} {irq : Irq} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((setIrqState st irq : SMonad DetExt Unit) s).1) : x.2 = maskU (irqU s irq st) irq (decide (st = .irqInactive)) := by
  unfold setIrqState at hx
  obtain ⟨⟨u, a⟩, h1, hx1⟩ := bind_mem hx
  have ea : a = irqU s irq st := (Prod.mk.inj h1).2
  subst ea
  exact mask_mem hx1

theorem updateIrqState_mem {v : X64IRQState} {irq : Irq} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((updateIrqState irq v : SMonad DetExt Unit) s).1) : x.2 = xirqU s irq v := by
  unfold updateIrqState at hx
  obtain ⟨y, hy, hx1⟩ := bind_mem hx
  have e : y = (s.archState.x64IrqState, s) := hy
  subst e
  exact (Prod.mk.inj hx1).2

theorem setIrqState_cdt {st : IrqState} {irq : Irq} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((setIrqState st irq : SMonad DetExt Unit) s).1) : x.2.cdt = s.cdt := by
  rw [setIrqState_mem hx]; rfl

theorem updateIrqState_cdt {v : X64IRQState} {irq : Irq} {s : State DetExt} {x : Unit × State DetExt}
    (hx : x ∈ ((updateIrqState irq v : SMonad DetExt Unit) s).1) : x.2.cdt = s.cdt := by
  rw [updateIrqState_mem hx]; rfl

theorem rr_bind {α β : Type} {aag : PASX L} {l : L} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {s t : State DetExt}
    (hm : ERun aag l m s t) (hf : ∀ a s1 t1, (a, s1) ∈ (m s).1 → (a, t1) ∈ (m t).1 → ReadsEquivX aag s1 t1 →
      AffectsEquivX aag l s1 t1 → ERun aag l (f a) s1 t1) : ERun aag l (m >>= f : SMonad DetExt β) s t := by
  intro x hx y hy
  obtain ⟨⟨a, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨b, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hab, hI1, hA1⟩ := hm _ h1 _ g1
  have hab' : a = b := hab
  subst hab'
  exact hf a s1 t1 h1 g1 hI1 hA1 x hx1 y hy1

theorem pureBind_rr {α β : Type} {aag : PASX L} {l : L} {a : α} {f : α → SMonad DetExt β} {s t : State DetExt}
    (hf : ERun aag l (f a) s t) : ERun aag l ((pure a : SMonad DetExt α) >>= f : SMonad DetExt β) s t := by
  intro x hx y hy
  obtain ⟨z, hz, hx'⟩ := bind_mem hx
  obtain ⟨w, hw, hy'⟩ := bind_mem hy
  have ez : z = (a, s) := pure_mem hz
  have ew : w = (a, t) := pure_mem hw
  subst ez ew
  exact hf x hx' y hy'

theorem setIrqState_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (st : IrqState) (irq : Irq) : ERun aag l (setIrqState st irq : SMonad DetExt Unit) s t := fun x hx y hy => by
  rw [setIrqState_mem hx, setIrqState_mem hy] at *
  obtain ⟨h1, h2⟩ := irqU_rr hI hA irq st
  exact ⟨Subsingleton.elim _ _, maskU_rr h1 h2 _ _⟩

theorem updateIrqState_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (v : X64IRQState) (irq : Irq) : ERun aag l (updateIrqState irq v : SMonad DetExt Unit) s t := fun x hx y hy => by
  rw [updateIrqState_mem hx, updateIrqState_mem hy]
  exact ⟨Subsingleton.elim _ _, xirqU_rr hI hA irq v⟩

/-- `archInvokeIrqHandler (.aCKIrq irq)`, the acknowledgement. -/
theorem ackIrq_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (irq : Irq) : ERun aag l (archInvokeIrqHandler (.aCKIrq irq) : SMonad DetExt Unit) s t := fun x hx y hy => by
  have hx' : x ∈ ((doMachineOp (maskInterrupt false irq) : SMonad DetExt Unit) s).1 := hx
  have hy' : y ∈ ((doMachineOp (maskInterrupt false irq) : SMonad DetExt Unit) t).1 := hy
  rw [mask_mem hx', mask_mem hy']
  exact ⟨Subsingleton.elim _ _, maskU_rr hI hA irq false⟩

theorem cdtLab_of {aag : PASX L} {σ τ : State DetExt} (h : CdtLab aag σ) (e : τ.cdt = σ.cdt) : CdtLab aag τ :=
  fun x p hp => h x p (by rw [← e]; exact hp)

theorem capIns_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (cap : Cap)
    {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hLs : CdtLab aag s) (hLt : CdtLab aag t) : ERun aag l (capInsert cap src dest : SMonad DetExt Unit) s t :=
  fun x hx y hy => capInsert_rr hI hA cap hs hd hlab (hLs.parent _) (hLs.parent _) (hLt.parent _) (hLt.parent _) hx hy

/-- `setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) src dest`. -/
theorem setIns_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (irq : Irq)
    {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hLs : CdtLab aag s) (hLt : CdtLab aag t) :
    ERun aag l (do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) src dest : SMonad DetExt Unit) s t :=
  rr_bind (setIrqState_rr hI hA _ _) fun _ s1 t1 h1 g1 hI1 hA1 =>
    capIns_rr hI1 hA1 _ hs hd hlab (cdtLab_of hLs (setIrqState_cdt h1))
      (cdtLab_of hLt (setIrqState_cdt g1))

/-- `updateIrqState irq v; setIrqState .irqSignal irq'; capInsert (.irqHandlerCap irq') src dest`. -/
theorem updIns_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (irq : Irq)
    (v : X64IRQState) (irq' : Irq) {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1)
    (hlab : aag.objAbs src.1 = aag.objAbs dest.1) (hLs : CdtLab aag s) (hLt : CdtLab aag t) :
    ERun aag l (do updateIrqState irq v; setIrqState .irqSignal irq'; capInsert (.irqHandlerCap irq') src dest : SMonad DetExt Unit) s t :=
  rr_bind (updateIrqState_rr hI hA v irq) fun _ s1 t1 h1 g1 hI1 hA1 =>
    setIns_rr hI1 hA1 irq' hs hd hlab (cdtLab_of hLs (updateIrqState_cdt h1))
      (cdtLab_of hLt (updateIrqState_cdt g1))

theorem ioapic_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (a b c d e : Word) : ERun aag l (doMachineOp (ioapicMapPinToVector a b c d e) : SMonad DetExt Unit) s t :=
  fun x hx y hy => xcb_rr_machineOpLift (X86HwP.laws.ioapic a b c d e) s t hI hA trivial trivial x hx y hy

/-- The slots of an IRQ-control invocation: the control slot (source) and the handler slot (destination). -/
def irqCtlSrc : IrqControlInvocation → CslotPtr
  | .irqControl _ _ c => c
  | .archIRQControl (.issueIRQHandlerIOAPIC _ _ src ..) => src
  | .archIRQControl (.issueIRQHandlerMSI _ _ src ..) => src

def irqCtlDest : IrqControlInvocation → CslotPtr
  | .irqControl _ h _ => h
  | .archIRQControl (.issueIRQHandlerIOAPIC _ dest ..) => dest
  | .archIRQControl (.issueIRQHandlerMSI _ dest ..) => dest

/-- **`reads_respects` of `invokeIrqControl`**: the plain arm and the x86 IOAPIC and MSI arms (module docstring). -/
theorem invokeIrqControl_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hLs : CdtLab aag s) (hLt : CdtLab aag t) (i : IrqControlInvocation)
    (hs : aag.canRead (irqCtlSrc i).1) (hd : aag.canRead (irqCtlDest i).1)
    (hlab : aag.objAbs (irqCtlSrc i).1 = aag.objAbs (irqCtlDest i).1) :
    ERun aag l (invokeIrqControl i : PMonad DetExt Unit) s t := by
  cases i with
  | irqControl irq h c => exact liftE_rr (setIns_rr hI hA irq hs hd hlab hLs hLt)
  | archIRQControl a =>
    cases a with
    | issueIRQHandlerIOAPIC irq dest src ioapic pin level polarity vector =>
      unfold invokeIrqControl archInvokeIrqControl withoutPreemption
      refine liftE_rr (rr_bind (ioapic_rr hI hA _ _ _ _ _) fun _ s1 t1 h1 g1 hI1 hA1 => pureBind_rr ?_)
      have hc : ∀ {u : Unit} {σ τ : State DetExt}, (u, τ) ∈ ((doMachineOp (ioapicMapPinToVector ioapic pin level polarity vector) : SMonad DetExt Unit) σ).1 →
          τ.cdt = σ.cdt := fun {u σ τ} h => by
        obtain ⟨m, -, ex⟩ := xcb_mop_mem h
        rw [show τ = _ from ex]
      exact updIns_rr hI1 hA1 _ _ _ hs hd hlab (cdtLab_of hLs (hc h1)) (cdtLab_of hLt (hc g1))
    | issueIRQHandlerMSI irq dest src bus dev func handle =>
      unfold invokeIrqControl archInvokeIrqControl withoutPreemption
      exact liftE_rr (pureBind_rr (updIns_rr hI hA _ _ _ hs hd hlab hLs hLt))

end

end Fl4Proofs.P4
