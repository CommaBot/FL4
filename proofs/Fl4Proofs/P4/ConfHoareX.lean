/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0: the two-run combinators and the invocation-arm signatures** (port of the A64 shapes in
`ConfRRDet`/`ConfLkpBase`, `ConfInvTop`, `ConfHandleInv`, `ConfTopSys`).

* `NdDet`/`NdSim`/`NdSimE`, `ndsim_unique`: read-only deterministic lookups (the combinators belong to the lookup line);
* `ERun`, `err_bind`, `err_bind_nd`, `liftE_rr`: two runs of a computation give equal results and equivalent states;
* `PerfArm`, `perfSeq_rr`, `perfLift_rr`, `perfLiftRet_rr`: one arm of `performInvocation`;
* `handleInvocation_eq` and the signatures `DecRel`, `HiQ`, `HInv`. `handleInvocation` itself is proved later. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfEquivRelX
import Fl4Proofs.P4.AcCsLookup
import Fl4Spec.Syscall

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- `m` is deterministic at `s`: at most one result, and one when it does not fail. -/
def NdDet {S α : Type} (m : NonDet S α) (s : S) : Prop := (m s).1.Subsingleton ∧ (¬ (m s).2 → (m s).1.Nonempty)

/-- `m` behaves the same in `s` and `s'`, keeps the state, and is deterministic in both. -/
def NdSim {S α : Type} (m : NonDet S α) (s s' : S) : Prop :=
  ((m s).2 ↔ (m s').2) ∧ (∀ x ∈ (m s).1, x.2 = s ∧ (x.1, s') ∈ (m s').1) ∧ (∀ x ∈ (m s').1, x.2 = s' ∧ (x.1, s) ∈ (m s).1) ∧
    NdDet m s ∧ NdDet m s'

/-- The exception-monad version. -/
def NdSimE {S ε α : Type} (m : NonDetE S ε α) (s s' : S) : Prop := NdSim (ExceptT.run m) s s'

theorem ndsim_unique {S α : Type} {m : NonDet S α} {s t : S} (h : NdSim m s t) {x y : α × S} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨-, hM, hM', -, hD'⟩ := h
  have e := hD'.1 (hM x hx).2 hy
  exact ⟨by rw [← e], (hM x hx).1, (hM' y hy).1⟩

variable {L : Type} [HasIoAbs L]

/-- Two runs of a computation: equal results, equivalent states. -/
def ERun {α : Type} (aag : PASX L) (l : L) (m : NonDet (State DetExt) α) (s t : State DetExt) : Prop :=
  ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2

theorem err_bind {ε α β : Type} {aag : PASX L} {l : L} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β}
    {s t : State DetExt} (hm : ERun aag l m s t)
    (hf : ∀ (a : α) (s1 t1 : State DetExt), (Except.ok a, s1) ∈ (m s).1 → (Except.ok a, t1) ∈ (m t).1 → ReadsEquivX aag s1 t1 →
      AffectsEquivX aag l s1 t1 → ERun aag l (f a) s1 t1) : ERun aag l (m >>= f : NonDetE (State DetExt) ε β) s t := by
  intro x hx y hy
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩ <;> rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
  · obtain ⟨hab, hI1, hA1⟩ := hm _ h1 _ g1
    have hab' : a = b := Except.ok.inj hab
    subst hab'
    exact hf a s1 t1 h1 g1 hI1 hA1 x hx1 y hy1
  · have hab : Except.ok a = Except.error e' := (hm _ h1 _ g1).1
    cases hab
  · have hab : Except.error e = Except.ok b := (hm _ h1 _ g1).1
    cases hab
  · obtain ⟨hee, hI1, hA1⟩ := hm _ h1 _ g1
    have hee' : e = e' := Except.error.inj hee
    subst hee'
    exact ⟨rfl, hI1, hA1⟩

theorem err_bind_nd {ε α β : Type} {aag : PASX L} {l : L} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β}
    {s t : State DetExt} (hnd : NdSimE m s t) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hf : ∀ a, (Except.ok a, s) ∈ (m s).1 → (Except.ok a, t) ∈ (m t).1 → ERun aag l (f a) s t) : ERun aag l (m >>= f : NonDetE (State DetExt) ε β) s t := by
  refine err_bind (fun x hx y hy => ?_) (fun a s1 t1 h1 g1 _ _ => ?_)
  · obtain ⟨e, e1, e2⟩ := ndsim_unique hnd hx hy
    rw [e1, e2]
    exact ⟨e, hI, hA⟩
  · obtain ⟨-, e1, e2⟩ := ndsim_unique hnd h1 g1
    have e1' : s1 = s := e1
    have e2' : t1 = t := e2
    subst e1' e2'
    exact hf a h1 g1

theorem liftE_rr {ε α : Type} {aag : PASX L} {l : L} {m : NonDet (State DetExt) α} {s t : State DetExt} (h : ERun aag l m s t) :
    ERun aag l (NonDetE.liftE m : NonDetE (State DetExt) ε α) s t := fun x hx y hy => by
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
  obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
  obtain ⟨e, h2⟩ := h _ ha _ hb
  exact ⟨congrArg Except.ok e, h2⟩

/-! ### The arms of `performInvocation` -/

/-- An arm of `performInvocation` respects the equivalence under the unary precondition `Pre` (the same on both runs). -/
def PerfArm (aag : PASX L) (l : L) (Pre : State DetExt → Prop) (m : PMonad DetExt (List Data)) : Prop :=
  ∀ s t : State DetExt, ReadsEquivX aag s t → AffectsEquivX aag l s t → Pre s → Pre t → ERun aag l m s t

/-- `m` then `returnOk []` (the `invokeCNode`, `invokeIRQControl`, `invokeUntyped` arms). -/
theorem perfSeq_rr {aag : PASX L} {l : L} {m : PMonad DetExt Unit} {s t : State DetExt} (hm : ERun aag l m s t) :
    ERun aag l (m >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) s t := by
  refine err_bind hm fun _ s1 t1 _ _ hI hA x hx y hy => ?_
  have ex := returnOkE_mem hx
  have ey := returnOkE_mem hy
  subst ex ey
  exact ⟨rfl, hI, hA⟩

/-- `liftE n` then `returnOk []` (the `invokeIRQHandler`, `invokeSchedControl` arms). -/
theorem perfLift_rr {aag : PASX L} {l : L} {n : SMonad DetExt Unit} {s t : State DetExt} (hn : ERun aag l n s t) :
    ERun aag l (NonDetE.liftE n >>= fun _ => NonDetE.returnOk ([] : List Data) : PMonad DetExt (List Data)) s t :=
  perfSeq_rr (liftE_rr hn)

/-- `liftE (n; return [])` (the `invokeDomain`, `invokeReply` arms). -/
theorem perfLiftRet_rr {aag : PASX L} {l : L} {n : SMonad DetExt Unit} {s t : State DetExt} (hn : ERun aag l n s t) :
    ERun aag l (NonDetE.liftE (do n; return ([] : List Data)) : PMonad DetExt (List Data)) s t := by
  refine liftE_rr fun x hx y hy => ?_
  obtain ⟨c, hc, h2⟩ := bind_mem hx
  obtain ⟨d, hd, g2⟩ := bind_mem hy
  have e1 : x = (([] : List Data), c.2) := pure_mem h2
  have e2 : y = (([] : List Data), d.2) := pure_mem g2
  subst e1 e2
  exact ⟨rfl, (hn _ hc _ hd).2⟩

/-! ### `handleInvocation` -/

/-- The lookup phase of `handleInvocation` (the same term as in `Syscall.lean`). -/
def frontM (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef) := do
  let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot thread cptr
  let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
  let extracaps ← lookupExtraCaps thread buffer info
  NonDetE.returnOk (slot, cap, extracaps, buffer)

/-- The decode step. -/
def decStep (firstPhase : Bool) (cptr : CapRef) (thread : ObjRef) (info : MessageInfo) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad DetExt Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    decodeInvocation firstPhase info.miLabel args cptr slot cap extracaps buffer

/-- The reply phase after the performed invocation. -/
def hiTail (thread : ObjRef) (calling : Bool) (reply : List Data) : SMonad DetExt Unit := do
  let state ← getThreadState thread
  match state with
  | .restart => do
    NonDet.when calling <| replyFromKernel thread (0, reply)
    setThreadState thread .running
  | _ => return ()

/-- The finalise phase. -/
def finM (thread : ObjRef) (blocking calling canDonate : Bool) (oper : Invocation) : PMonad DetExt Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← performInvocation blocking calling canDonate oper
  withoutPreemption <| hiTail thread calling reply

theorem handleInvocation_eq (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) =
      (do
        let thread ← NonDetE.liftE <| NonDet.gets fun s : State DetExt => s.curThread
        let info ← withoutPreemption <| getMessageInfo thread
        syscall (frontM thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
          (decStep firstPhase cptr thread info) (fun err => NonDet.when calling <| replyFromKernel thread <| msgFromSyscallError err)
          (finM thread blocking calling canDonate)) := rfl

/-- [S] Whether a cap held in a readable slot is the last one naming its object (`isFinalCap'`, a scan of every slot) is the same in the two runs. -/
def FinalAgree (aag : PASX L) (s s' : State DetExt) : Prop :=
  ∀ ptr c, aag.canRead ptr.1 → capsOfState s ptr = some c → (isFinalCap' c s ↔ isFinalCap' c s')

/-- [S] The pair relation the decode phase needs of the two start states: finality for a held thread cap, and the arch decoders for the looked-up arch cap. -/
structure DecRel (aag : PASX L) (thread : ObjRef) (cptr : CapRef) (s t : State DetExt) : Prop where
  fin : ∀ (sl : CslotPtr) (th : ObjRef), capsOfState s sl = some (.threadCap th) → FinalAgree aag s t
  arch : ∀ (slot : CslotPtr) (cap : Cap),
    (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot thread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
    ∀ (label : Data) (args : List Data) (ci : CapRef) (a : ArchCap) (ex : List (Cap × CslotPtr)), cap = .archObjectCap a →
      (∀ ec ∈ ex, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1) →
      NdSimE (archDecodeInvocation label args ci slot a ex : SEMonad DetExt ArchInvocation) s t

/-- A single-state precondition of `handleInvocation`, by its flags (`calling blocking canDonate firstPhase`) and cap pointer. -/
abbrev HiQ := Bool → Bool → Bool → Bool → CapRef → State DetExt → Prop

/-- What the system calls need of `handleInvocation`: it respects the equivalence under `Q` on both states and `DecRel`. -/
def HInv (aag : PASX L) (l : L) (Q : HiQ) : Prop :=
  ∀ (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) (s t : State DetExt), ReadsEquivX aag s t → AffectsEquivX aag l s t →
    DecRel aag s.curThread cptr s t → Q calling blocking canDonate firstPhase cptr s → Q calling blocking canDonate firstPhase cptr t →
    ERun aag l (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t

end

end Fl4Proofs.P4
