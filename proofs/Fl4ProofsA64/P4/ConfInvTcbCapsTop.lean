/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`, `invokeTCB (threadControlCaps …)`** on `State DetExt` (l4v `invoke_tcb_reads_respects`, `ThreadControlCaps` case).

Five stages (`Tcb.lean`): `installTcbCap` of the TCB's slots 3 (fault handler), 4 (timeout handler), 0 (CSpace root), 1 (VSpace root), then `installTcbFrameCap` (buffer), then `returnOk []`.
`installStage_rr` / `frameStage_rr` are `installTcbCap_rr` / `installTcbFrameCap_rr` as stages (`StRR`), the absent options being `returnOk`. `CapsThen` carries the precondition across a stage: this stage's facts and,
over the runs from this state, the next stage's. `CapsPre` is that chain.

**Premises of `perf_tcb_caps`**: `ctx : RdCtx` ([W]/[P] fields, as the CNode arms); static reads and labels of the source slots (`CapsSrc`, `CapsFrameSrc`); and the unary `CapsPre`, per state: `PasRefined`, `K` for each
installed slot, [P] the CDT parents after each deletion (`hCPs`), [S] `NoSwitch` after the frame step, and [P] the later stages' facts after each earlier stage. No concrete witness yet (needs an `RdCtx` instance).
-/
import Fl4ProofsA64.P4.ConfInvTcbSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- This stage's facts `P`, and `Q` after every successful run of the stage. -/
def CapsThen (P : State DetExt → Prop) (m : PMonad DetExt Unit) (Q : State DetExt → Prop) (s : State DetExt) : Prop :=
  P s ∧ ∀ s', (Except.ok (), s') ∈ (m s).1 → Q s'

theorem StRR.thenStep {β : Type} {aag : PASA L} {l : L} {P Q : State DetExt → Prop} {m : PMonad DetExt Unit} {f : Unit → PMonad DetExt β}
    (h1 : StRR aag l P m) (h2 : ∀ a, StRR aag l Q (f a)) : StRR aag l (CapsThen P m Q) (m >>= f) :=
  StRR.bind (StRR.mono (fun _ h => h.1) h1) (fun _ hs _ s' h => hs.2 s' h) h2

/-- The static facts on an installed cap's source slot. -/
def CapsSrc (aag : PASA L) (target : ObjRef) (o : Option (Cap × CslotPtr)) : Prop :=
  ∀ c src, o = some (c, src) → aag.canRead src.1 ∧ aag.objAbs src.1 = aag.objAbs target

/-- The unary facts of one `installTcbCap`. -/
def CapsInstOk (aag : PASA L) (K : State DetExt → Prop) (target : ObjRef) (n : Nat) (o : Option (Cap × CslotPtr)) (s : State DetExt) : Prop :=
  ∀ c src, o = some (c, src) → PasRefined aag s ∧ K s ∧
    ∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex n)).run s).1 →
      CdtParentSame aag s' src ∧ CdtParentSame aag s' (target, tcbCnodeIndex n)

theorem installStage_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {target : ObjRef} {slot : CslotPtr} (n : Nat)
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (hslot : aag.canRead slot.1) {o : Option (Cap × CslotPtr)}
    (ho : CapsSrc aag target o) : StRR aag l (CapsInstOk aag K target n o) (installTcbCap target slot n o : PMonad DetExt Unit) := by
  cases o with
  | none =>
    show StRR aag l _ (NonDetE.returnOk () : PMonad DetExt Unit)
    exact StRR.returnOk ()
  | some p =>
    obtain ⟨c, src⟩ := p
    intro s t hI hA hs ht x hx y hy
    obtain ⟨ps, ks, cs⟩ := hs c src rfl
    obtain ⟨pt, kt, ct⟩ := ht c src rfl
    exact installTcbCap_rr aag l ctx hI hA ⟨hI, hA, ps, pt, ks, kt, hown⟩ (ho c src rfl).1 hslot hr (ho c src rfl).2 cs ct hx hy

/-- The static facts on the buffer frame's source slot. -/
def CapsFrameSrc (aag : PASA L) (target : ObjRef) (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) : Prop :=
  ∀ ptr frame, buffer = some (ptr, frame) → CapsSrc aag target frame

/-- The unary facts of `installTcbFrameCap`. -/
def CapsFrameOk (aag : PASA L) (K : State DetExt → Prop) (target : ObjRef) (slot : CslotPtr) (buffer : Option (VSpaceRef × Option (Cap × CslotPtr)))
    (s : State DetExt) : Prop :=
  ∀ ptr frame, buffer = some (ptr, frame) → PasRefined aag s ∧ K s ∧
    (∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex 2)).run s).1 →
      ∀ nc sr, frame = some (nc, sr) → CdtParentSame aag s' sr ∧ CdtParentSame aag s' (target, tcbCnodeIndex 2)) ∧
    ∀ s1 s2 s3, (Except.ok (), s1) ∈ ((capDelete (target, tcbCnodeIndex 2)).run s).1 →
      ((), s2) ∈ ((threadSet (fun t => { t with tcbIpcBuffer := ptr }) target : SMonad DetExt Unit) s1).1 →
      ((), s3) ∈ ((frameStep target slot frame : SMonad DetExt Unit) s2).1 → NoSwitch s3

theorem frameStage_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {target : ObjRef} {slot : CslotPtr}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (hslot : aag.canRead slot.1)
    {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))} (hb : CapsFrameSrc aag target buffer) :
    StRR aag l (CapsFrameOk aag K target slot buffer) (installTcbFrameCap target slot buffer : PMonad DetExt Unit) := by
  cases buffer with
  | none =>
    show StRR aag l _ (NonDetE.returnOk () : PMonad DetExt Unit)
    exact StRR.returnOk ()
  | some p =>
    obtain ⟨ptr, frame⟩ := p
    intro s t hI hA hs ht x hx y hy
    obtain ⟨ps, ks, cs, ns⟩ := hs ptr frame rfl
    obtain ⟨pt, kt, ct, nt⟩ := ht ptr frame rfl
    exact installTcbFrameCap_rr aag l ctx hI hA ⟨hI, hA, ps, pt, ks, kt, hown⟩ (fun nc sr e => (hb ptr frame rfl nc sr e).1) hslot hr
      (fun nc sr e => (hb ptr frame rfl nc sr e).2) cs ct ns nt hx hy

/-- The precondition of `threadControlCaps`: the five stages' facts, each after the earlier ones. -/
def CapsPre (aag : PASA L) (K : State DetExt → Prop) (target : ObjRef) (slot : CslotPtr) (fh th cr vr : Option (Cap × CslotPtr))
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) : State DetExt → Prop :=
  CapsThen (CapsInstOk aag K target 3 fh) (installTcbCap target slot 3 fh) <|
  CapsThen (CapsInstOk aag K target 4 th) (installTcbCap target slot 4 th) <|
  CapsThen (CapsInstOk aag K target 0 cr) (installTcbCap target slot 0 cr) <|
  CapsThen (CapsInstOk aag K target 1 vr) (installTcbCap target slot 1 vr) <|
  CapsFrameOk aag K target slot buffer

/-- **`invokeTcb threadControlCaps`.** -/
theorem perf_tcb_caps (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool) {target : ObjRef} {slot : CslotPtr}
    {fh th cr vr : Option (Cap × CslotPtr)} {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (hslot : aag.canRead slot.1)
    (h3 : CapsSrc aag target fh) (h4 : CapsSrc aag target th) (h0 : CapsSrc aag target cr) (h1 : CapsSrc aag target vr) (hb : CapsFrameSrc aag target buffer) :
    PerfArm aag l (CapsPre aag K target slot fh th cr vr buffer)
      (performInvocation block call canDonate (.invokeTCB (.threadControlCaps target slot fh th cr vr buffer))) := by
  have hall : StRR aag l (CapsPre aag K target slot fh th cr vr buffer) (invokeTcb (Z := DetExt) (.threadControlCaps target slot fh th cr vr buffer)) := by
    unfold invokeTcb CapsPre
    exact StRR.thenStep (installStage_rr aag l ctx 3 hown hr hslot h3) fun _ =>
      StRR.thenStep (installStage_rr aag l ctx 4 hown hr hslot h4) fun _ =>
      StRR.thenStep (installStage_rr aag l ctx 0 hown hr hslot h0) fun _ =>
      StRR.thenStep (installStage_rr aag l ctx 1 hown hr hslot h1) fun _ =>
      StRR.bind (P2 := fun _ => True) (frameStage_rr aag l ctx hown hr hslot hb) (fun _ _ _ _ _ => trivial) fun _ => StRR.returnOk _
  intro s t hI hA hs ht x hx y hy
  exact hall s t hI hA hs ht x hx y hy

end

end Fl4ProofsA64.P4
