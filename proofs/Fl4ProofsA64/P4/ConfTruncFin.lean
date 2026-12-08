/-
P4 (DESIGN.md §9), confidentiality **C4, the finaliser under `trunc`** (`hFn` of `ConfTruncRd`, all arms but the arch one).

`finaliseCap` at `DetExt` truncates to `finaliseCap` at `Unit`: every arm is a `tsim` closure over the leaves of `ConfTruncSim` and those added here
(`maybeM`, `mapMx`, the scheduling-context refill readers, the queue and scheduler primitives of `cancelAllIpc` / `cancelAllSignals` / `suspend`).
**`[S-arch] hFnArch`**: the `archObjectCap` arm (`archFinaliseCap`: VSpace / ASID pool / VCPU) is a named premise, under the same declared limit as the arch part of `FcArms` (C6).
-/
import Fl4ProofsA64.P4.ConfTruncSim

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem TS.maybeM {α : Type} {f f' : α → NonDet (State DetExt) Unit} {g : α → NonDet (State Unit) Unit} (h : ∀ a, TS (f a) (g a)) (o : Option α) :
    TS (NonDet.maybeM f o) (NonDet.maybeM g o) := by
  cases o with
  | none => exact TS.pure ()
  | some a => exact h a

theorem TS.mapMx {α β : Type} {f : α → NonDet (State DetExt) β} {g : α → NonDet (State Unit) β} (h : ∀ a, TS (f a) (g a)) (l : List α) :
    TS (NonDet.mapMx f l) (NonDet.mapMx g l) := by
  induction l with
  | nil => exact TS.pure ()
  | cons a as ih => exact TS.bind (h a) fun _ => ih

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.maybeM (fun _ => ?_) _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.mapMx (fun _ => ?_) _)

theorem readScRefillReady_trunc (p : ObjRef) (s : State DetExt) :
    readScRefillReady (Z := Unit) p (trunc s) = readScRefillReady (Z := DetExt) p s := by
  unfold readScRefillReady readRefillHead
  simp only [Bind.bind, ReaderT.bind, Option.bind, readSchedContext_trunc]
  cases hh : readSchedContext (Z := DetExt) p s with
  | none => simp
  | some sc =>
    by_cases hr : sc.scRefills = [] <;>
      simp [hr, Lookup.oreturn, Lookup.oassert, Lookup.ofail, Lookup.asks, trunc]

theorem tsl_getScRefillReady (p : ObjRef) : TS (getScRefillReady p : SMonad DetExt Bool) (getScRefillReady p) := by
  unfold getScRefillReady
  exact TS.getsThe (fun s => readScRefillReady_trunc p s)

theorem tsl_getScRefillSufficient (p : ObjRef) (u : Ticks) : TS (getScRefillSufficient p u : SMonad DetExt Bool) (getScRefillSufficient p u) := by
  unfold getScRefillSufficient
  exact TS.getsThe (fun s => readScRefillSufficient_trunc p u s)

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_getScRefillReady _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_getScRefillSufficient _ _)

set_option maxHeartbeats 1000000 in
theorem tsl_fin_endpoint (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.endpointCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.endpointCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_notification (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.notificationCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.notificationCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_reply (r : ObjRef) (a : CapRights) (fin : Bool) : TS (finaliseCap (.replyCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.replyCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_thread (r : ObjRef) (fin : Bool) : TS (finaliseCap (.threadCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.threadCap r) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_sc (r : ObjRef) (a : Nat) (fin : Bool) : TS (finaliseCap (.schedContextCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.schedContextCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_irq (r : Irq) (fin : Bool) : TS (finaliseCap (.irqHandlerCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.irqHandlerCap r) fin) := by
  simp only [finaliseCap]
  tsim

end

end Fl4ProofsA64.P4
