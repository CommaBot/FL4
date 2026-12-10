/-
P4 (DESIGN.md §9), confidentiality **C4, the arch finaliser under `trunc`**: `HFnArch` as a theorem.

Every `archFinaliseCap` arm (`deleteAsidPool`, `deleteAsid`, `unmapPageTable`, `unmapPage`, `vcpuFinalise`) is a `tsim` closure; the lookups that throw `LookupFailure` need `TSX` (the exception simulation at any error type) and `TS.catch`. No named premises.
-/
import Fl4ProofsA64.P4.ConfTruncFin

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-! ### The exception monad at an arbitrary error type -/

/-- `TSE` at an arbitrary error type (the arch finaliser's lookups throw `LookupFailure`). -/
def TSX {ε α : Type} (m : NonDetE (State DetExt) ε α) (m' : NonDetE (State Unit) ε α) : Prop :=
  TS (m.run : NonDet (State DetExt) (Except ε α)) m'.run

theorem TSX.pure {ε α : Type} (a : α) : TSX (NonDetE.returnOk a : NonDetE (State DetExt) ε α) (NonDetE.returnOk a) := by
  intro s r t h
  rw [run_returnOkD] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  exact ⟨_, rfl, by rw [run_returnOkD]; exact Set.mem_singleton _⟩

theorem TSX.throw {ε α : Type} (e : ε) : TSX (NonDetE.throwError e : NonDetE (State DetExt) ε α) (NonDetE.throwError e) := by
  intro s r t h
  rw [run_throwErrorD] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  exact ⟨_, rfl, by rw [run_throwErrorD]; exact Set.mem_singleton _⟩

theorem TSX.bind {ε α β : Type} {m : NonDetE (State DetExt) ε α} {m' : NonDetE (State Unit) ε α}
    {f : α → NonDetE (State DetExt) ε β} {f' : α → NonDetE (State Unit) ε β}
    (hm : TSX m m') (hf : ∀ a, TSX (f a) (f' a)) : TSX (m >>= f) (m' >>= f') := by
  unfold TSX
  rw [ExceptT.run_bind, ExceptT.run_bind]
  refine TSR.bind hm fun a b h => ?_
  subst h
  cases a with
  | ok x => exact hf x
  | error e => exact TS.pure _

theorem TSX.liftE {ε α : Type} {m : NonDet (State DetExt) α} {m' : NonDet (State Unit) α} (h : TS m m') :
    TSX (NonDetE.liftE m : NonDetE (State DetExt) ε α) (NonDetE.liftE m') := by
  unfold TSX
  rw [liftE_runD, liftE_runD]
  exact TS.bind h fun a => TS.pure _

theorem TSX.whenE {ε : Type} (P : Prop) [Decidable P] {m : NonDetE (State DetExt) ε Unit} {m' : NonDetE (State Unit) ε Unit}
    (h : TSX m m') : TSX (NonDetE.whenE P m) (NonDetE.whenE P m') := by
  unfold NonDetE.whenE
  split
  · exact h
  · exact TSX.pure ()

theorem TSX.unlessE {ε : Type} (P : Prop) [Decidable P] {m : NonDetE (State DetExt) ε Unit} {m' : NonDetE (State Unit) ε Unit}
    (h : TSX m m') : TSX (NonDetE.unlessE P m) (NonDetE.unlessE P m') := by
  unfold NonDetE.unlessE
  split
  · exact TSX.pure ()
  · exact h

theorem TSX.throwOpt {ε α : Type} (e : ε) (o : Option α) :
    TSX (NonDetE.throwOpt e o : NonDetE (State DetExt) ε α) (NonDetE.throwOpt e o) := by
  cases o with
  | none => exact TSX.throw e
  | some a => exact TSX.pure a

theorem TS.catch {ε α : Type} {m : NonDetE (State DetExt) ε α} {m' : NonDetE (State Unit) ε α}
    {h : ε → NonDet (State DetExt) α} {h' : ε → NonDet (State Unit) α}
    (hm : TSX m m') (hh : ∀ e, TS (h e) (h' e)) : TS (NonDetE.catch m h) (NonDetE.catch m' h') := by
  unfold NonDetE.catch
  refine TSR.bind hm fun a b hab => ?_
  subst hab
  cases a with
  | ok x => exact TS.pure _
  | error e => exact hh e

macro_rules
  | `(tactic| tsim1) => `(tactic| exact TSX.pure _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TSX.throw _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TSX.throwOpt _ _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TSX.liftE ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TSX.whenE _ ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TSX.unlessE _ ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TSX.bind ?_ fun _ => ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.catch ?_ fun _ => ?_)

theorem vspaceForAsid_trunc (a : Asid) (s : State DetExt) :
    vspaceForAsid (Z := Unit) a (trunc s) = vspaceForAsid (Z := DetExt) a s := by
  have hk : (trunc s).kheap = s.kheap := rfl
  have ha : (trunc s).archState = s.archState := rfl
  unfold vspaceForAsid entryForAsid poolForAsid
  simp only [Bind.bind, ReaderT.bind, Option.bind, asidPoolsOf, aobjsOf, asidTable, hk, ha, Lookup.oassert, Lookup.oreturn]
  by_cases h : (0#asidRepLen) < a <;> simp [h, Lookup.oreturn, Lookup.ofail]

theorem tsx_findVspaceForAsid (a : Asid) :
    TSX (findVspaceForAsid a : NonDetE (State DetExt) LookupFailure ObjRef) (findVspaceForAsid a) := by
  unfold findVspaceForAsid
  refine TSX.bind (TSX.liftE (TS.gets (fun s => vspaceForAsid_trunc a s))) fun _ => ?_
  tsim

theorem tsx_ptLookupFromLevelN (n : Nat) : ∀ (level : VmLevel) (ptr : ObjRef) (vptr : VSpaceRef) (target : ObjRef),
    TSX (ptLookupFromLevelN n level ptr vptr target : NonDetE (State DetExt) LookupFailure (Word × VmLevel))
      (ptLookupFromLevelN n level ptr vptr target) := by
  induction n with
  | zero => intro level ptr vptr target; simp only [ptLookupFromLevelN]; tsim
  | succ n ih =>
    intro level ptr vptr target
    simp only [ptLookupFromLevelN]
    tsim
    exact ih _ _ _ _

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsx_findVspaceForAsid _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsx_ptLookupFromLevelN _ _ _ _ _)

set_option maxHeartbeats 4000000 in
theorem tsl_deleteAsidPool (b : Asid) (p : ObjRef) : TS (deleteAsidPool b p : SMonad DetExt Unit) (deleteAsidPool b p) := by
  simp only [deleteAsidPool]; tsim

set_option maxHeartbeats 4000000 in
theorem tsl_deleteAsid (a : Asid) (p : ObjRef) : TS (deleteAsid a p : SMonad DetExt Unit) (deleteAsid a p) := by
  simp only [deleteAsid]; tsim

set_option maxHeartbeats 4000000 in
theorem tsl_unmapPageTable (a : Asid) (v : VSpaceRef) (p : ObjRef) : TS (unmapPageTable a v p : SMonad DetExt Unit) (unmapPageTable a v p) := by
  simp only [unmapPageTable]; tsim

set_option maxHeartbeats 4000000 in
theorem tsl_unmapPage (sz : VMPageSize) (a : Asid) (v : VSpaceRef) (p : ObjRef) : TS (unmapPage sz a v p : SMonad DetExt Unit) (unmapPage sz a v p) := by
  simp only [unmapPage]; tsim

set_option maxHeartbeats 4000000 in
theorem tsl_vcpuFinalise (r : ObjRef) : TS (vcpuFinalise r : SMonad DetExt Unit) (vcpuFinalise r) := by
  simp only [vcpuFinalise]; tsim

theorem hFnArch : HFnArch := by
  intro a f
  simp only [archFinaliseCap]
  split <;>
    first
    | exact TS.bind (tsl_deleteAsidPool _ _) fun _ => TS.pure _
    | exact TS.bind (tsl_deleteAsid _ _) fun _ => TS.pure _
    | exact TS.bind (tsl_unmapPageTable _ _ _) fun _ => TS.pure _
    | exact TS.bind (tsl_unmapPage _ _ _ _) fun _ => TS.pure _
    | exact TS.bind (tsl_vcpuFinalise _) fun _ => TS.pure _
    | exact TS.pure _

end

end Fl4ProofsA64.P4
