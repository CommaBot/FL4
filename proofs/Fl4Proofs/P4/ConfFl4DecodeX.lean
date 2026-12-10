/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's decoder on the caps it shares with l4v**. For a cap that is not a Thread,
Untyped, IRQControl or arch cap (`XflevShared`), `fl4DecodeInvocation` has the outcomes of `decodeInvocation` through
`xflevUp` (`xflev_decode`). Also the outcome-set lemmas for the two monads' binds. No [J]/[P]/[W].
-/
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.ConfHandleInvX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The caps on which FL4's dispatcher is l4v's. -/
def XflevShared : Cap → Prop
  | .irqControlCap => False
  | .threadCap _ => False
  | .untypedCap _ _ _ _ => False
  | .archObjectCap _ => False
  | _ => True

/-- The invocations those caps decode to. -/
def XflevInv : Invocation → Prop
  | .invokeUntyped _ => False
  | .invokeTCB _ => False
  | .invokeIRQControl _ => False
  | .invokeArchObject _ => False
  | _ => True

/-- An l4v invocation as FL4's; the value outside `XflevInv` is never used. -/
def xflevUp : Invocation → Fl4Invocation
  | .invokeEndpoint a b c d => .invokeEndpoint a b c d
  | .invokeNotification a b => .invokeNotification a b
  | .invokeDomain a => .invokeDomain a
  | .invokeReply a b => .invokeReply a b
  | .invokeCNode a => .invokeCNode a
  | .invokeIRQHandler a => .invokeIRQHandler a
  | .invokeSchedContext a => .invokeSchedContext a
  | .invokeSchedControl a => .invokeSchedControl a
  | _ => .invokeNotification 0 0

theorem xflev_memE {ε α β : Type} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β} {σ : State DetExt}
    {x : Except ε β × State DetExt} : x ∈ ((m >>= f) σ).1 ↔ ∃ z ∈ (m σ).1,
      match z.1 with
      | .ok a => x ∈ (f a z.2).1
      | .error e => x = (.error e, z.2) := by
  show x ∈ (NonDet.bind m (ExceptT.bindCont f) σ).1 ↔ _
  simp only [NonDet.bind, Set.mem_setOf_eq]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  obtain ⟨r, s⟩ := z
  cases r <;> exact Iff.rfl

/-- Same outcomes of the head and of every continuation: same outcomes. -/
theorem xflev_bind {α β : Type} {m m' : NonDet (State DetExt) α} {f g : α → NonDet (State DetExt) β} {σ : State DetExt}
    (h1 : (m σ).1 = (m' σ).1) (h2 : ∀ y ∈ (m σ).1, (f y.1 y.2).1 = (g y.1 y.2).1) :
    (NonDet.bind m f σ).1 = (NonDet.bind m' g σ).1 := by
  ext r
  simp only [NonDet.bind, Set.mem_setOf_eq, ← h1]
  exact exists_congr fun y => and_congr_right fun hy => by rw [h2 y hy]

theorem xflev_bindE {ε α β : Type} {m m' : NonDetE (State DetExt) ε α} {f g : α → NonDetE (State DetExt) ε β}
    {σ : State DetExt} (h1 : (m σ).1 = (m' σ).1) (h2 : ∀ a s, (Except.ok a, s) ∈ (m σ).1 → (f a s).1 = (g a s).1) :
    ((m >>= f) σ).1 = ((m' >>= g) σ).1 := by
  refine xflev_bind (f := ExceptT.bindCont f) (g := ExceptT.bindCont g) h1 (fun y hy => ?_)
  obtain ⟨r, s⟩ := y
  cases r with
  | ok a => exact h2 a s hy
  | error e => rfl

/-! ### Decoding -/

/-- `m'` has the outcomes of `m` through `xflevUp`, and `m` only decodes shared invocations. -/
def XflevD (m' : SEMonad DetExt Fl4Invocation) (m : SEMonad DetExt Invocation) (σ : State DetExt) : Prop :=
  (∀ x, x ∈ (m' σ).1 ↔ ∃ y ∈ (m σ).1, x = (y.1.map xflevUp, y.2)) ∧ ∀ i s, (Except.ok i, s) ∈ (m σ).1 → XflevInv i

theorem xflevD_ret {i : Invocation} {j : Fl4Invocation} {σ : State DetExt} (h : xflevUp i = j) (hi : XflevInv i) :
    XflevD (NonDetE.returnOk j) (NonDetE.returnOk i) σ := by
  refine ⟨fun x => ⟨fun hx => ⟨(.ok i, σ), rfl, ?_⟩, ?_⟩, fun i' s hx => ?_⟩
  · rw [show x = (Except.ok j, σ) from hx, ← h]
    rfl
  · rintro ⟨y, hy, rfl⟩
    rw [show y = (Except.ok i, σ) from hy]
    show _ = (Except.ok j, σ)
    rw [← h]
    rfl
  · have e : (Except.ok i', s) = (Except.ok i, σ) := hx
    rw [Except.ok.inj (Prod.mk.inj e).1]
    exact hi

theorem xflevD_err {e : SyscallError} {σ : State DetExt} :
    XflevD (NonDetE.throwError e) (NonDetE.throwError e) σ := by
  refine ⟨fun x => ⟨fun hx => ⟨(.error e, σ), rfl, ?_⟩, ?_⟩, fun i s hx => ?_⟩
  · rw [show x = (Except.error e, σ) from hx]
    rfl
  · rintro ⟨y, hy, rfl⟩
    rw [show y = (Except.error e, σ) from hy]
    rfl
  · have k : (Except.ok i, s) = (Except.error e, σ) := hx
    cases (Prod.mk.inj k).1

theorem xflevD_lift {γ : Type} {f : γ → Invocation} {g : γ → Fl4Invocation} (h : ∀ c, xflevUp (f c) = g c)
    (hi : ∀ c, XflevInv (f c)) (d : SEMonad DetExt γ) (σ : State DetExt) :
    XflevD (NonDetE.liftME g d) (NonDetE.liftME f d) σ := by
  have mem : ∀ {β : Type} (k : γ → β) (x : Except SyscallError β × State DetExt),
      x ∈ ((NonDetE.liftME k d : SEMonad DetExt β) σ).1 ↔ ∃ z ∈ (d σ).1, x = (z.1.map k, z.2) := fun k x => by
    unfold NonDetE.liftME
    rw [xflev_memE]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    obtain ⟨r, s⟩ := z
    cases r <;> exact Iff.rfl
  refine ⟨fun x => ?_, fun i s hx => ?_⟩
  · rw [mem]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.1.map f, z.2), (mem f _).mpr ⟨z, hz, rfl⟩, ?_⟩
      obtain ⟨r, s⟩ := z
      cases r with
      | ok c => exact congrArg (fun v => (Except.ok v, s)) (h c).symm
      | error e => rfl
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (mem f y).mp hy
      refine ⟨z, hz, ?_⟩
      obtain ⟨r, s⟩ := z
      cases r with
      | ok c => exact congrArg (fun v => (Except.ok v, s)) (h c)
      | error e => rfl
  · obtain ⟨z, -, e⟩ := (mem f _).mp hx
    obtain ⟨r, s'⟩ := z
    cases r with
    | ok c =>
      rw [Except.ok.inj (Prod.mk.inj e).1]
      exact hi c
    | error er => cases (Prod.mk.inj e).1

theorem xflev_decode {fp : Bool} {lab : Data} {args : List Data} {ci : CapRef} {slot : CslotPtr} {cap : Cap}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef} (h : XflevShared cap) (σ : State DetExt) :
    XflevD (fl4DecodeInvocation fp lab args ci slot cap ex buf) (decodeInvocation fp lab args ci slot cap ex buf) σ := by
  unfold fl4DecodeInvocation decodeInvocation
  cases cap <;> dsimp only <;> first
    | exact h.elim
    | exact xflevD_err
    | exact xflevD_ret rfl trivial
    | (refine xflevD_lift ?_ ?_ _ _ <;> intro _ <;> first | rfl | trivial)
    | (split_ifs <;> first
        | exact xflevD_err
        | exact xflevD_ret rfl trivial
        | (refine xflevD_lift ?_ ?_ _ _ <;> intro _ <;> first | rfl | trivial))

end

end Fl4Proofs.P4
