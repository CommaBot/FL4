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

theorem TS.maybeM {α : Type} {f : α → NonDet (State DetExt) Unit} {g : α → NonDet (State Unit) Unit} (h : ∀ a, TS (f a) (g a)) (o : Option α) :
    TS (NonDet.maybeM f o) (NonDet.maybeM g o) := by
  cases o with
  | none => exact TS.pure ()
  | some a => exact h a

theorem TS.mapMx {α β : Type} {f : α → NonDet (State DetExt) β} {g : α → NonDet (State Unit) β} (h : ∀ a, TS (f a) (g a)) (l : List α) :
    TS (NonDet.mapMx f l) (NonDet.mapMx g l) := by
  induction l with
  | nil => exact TS.pure ()
  | cons a tl ih => exact TS.bind (h a) fun _ => ih

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.maybeM (fun _ => ?_) _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.mapMx (fun _ => ?_) _)

theorem TS.get_bind {α : Type} {f : State DetExt → NonDet (State DetExt) α} {f' : State Unit → NonDet (State Unit) α}
    (h : ∀ s, TS (f s) (f' (trunc s))) : TS (NonDet.get >>= f) (NonDet.get >>= f') := by
  intro s a t hx
  obtain ⟨⟨s0, s1⟩, h1, h2⟩ := hx
  obtain ⟨hs0, hs1⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h1)
  subst hs0
  subst hs1
  obtain ⟨b, hab, hb⟩ := h s0 s0 a t h2
  exact ⟨b, hab, ⟨(trunc s0, trunc s0), Set.mem_singleton _, hb⟩⟩

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.get_bind (fun _ => TS.bind (TS.assert _) fun _ => ?_))
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.gets (fun s => by simp only [isFinalCap'_trunc]))

theorem TS.unless (P : Prop) [Decidable P] {m : NonDet (State DetExt) Unit} {m' : NonDet (State Unit) Unit} (h : TS m m') :
    TS (NonDet.unless P m) (NonDet.unless P m') := by
  unfold NonDet.unless
  split
  · exact TS.pure ()
  · exact h

theorem TS.zipWithMx {α β γ : Type} {f : α → β → NonDet (State DetExt) γ} {g : α → β → NonDet (State Unit) γ}
    (h : ∀ a b, TS (f a b) (g a b)) (l1 : List α) (l2 : List β) : TS (NonDet.zipWithMx f l1 l2) (NonDet.zipWithMx g l1 l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> exact TS.pure ()
  | cons a tl ih => cases l2 with
    | nil => exact TS.pure ()
    | cons b tl2 => exact TS.bind (h a b) fun _ => ih tl2

theorem TS.mapM {α β : Type} {f : α → NonDet (State DetExt) β} {g : α → NonDet (State Unit) β} (h : ∀ a, TS (f a) (g a)) (l : List α) :
    TS (NonDet.mapM f l) (NonDet.mapM g l) := by
  induction l with
  | nil => exact TS.pure _
  | cons a tl ih => exact TS.bind (h a) fun b => TS.bind ih fun bs => TS.pure _

theorem TS.zipWithM {α β γ : Type} {f : α → β → NonDet (State DetExt) γ} {g : α → β → NonDet (State Unit) γ}
    (h : ∀ a b, TS (f a b) (g a b)) (l1 : List α) (l2 : List β) : TS (NonDet.zipWithM f l1 l2) (NonDet.zipWithM g l1 l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> exact TS.pure _
  | cons a tl ih => cases l2 with
    | nil => exact TS.pure _
    | cons b tl2 => exact TS.bind (h a b) fun c => TS.bind (ih tl2) fun cs => TS.pure _

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.unless _ ?_)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.zipWithMx (fun _ _ => ?_) _ _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.mapM (fun _ => ?_) _)
macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.zipWithM (fun _ _ => ?_) _ _)

theorem TS.whileLoop {α : Type} {C : α → State DetExt → Prop} {C' : α → State Unit → Prop} {B : α → NonDet (State DetExt) α}
    {B' : α → NonDet (State Unit) α} (hC : ∀ x s, C' x (trunc s) ↔ C x s) (hB : ∀ x, TS (B x) (B' x)) (r : α) :
    TS (NonDet.whileLoop C B r) (NonDet.whileLoop C' B' r) := by
  intro s a t h
  have key : ∀ r0 s0 x, NonDet.WhileResults C B r0 s0 x → NonDet.WhileResults C' B' r0 (trunc s0) (x.1, trunc x.2) := by
    intro r0 s0 x hw
    induction hw with
    | done hn => exact .done (fun hc => hn ((hC _ _).1 hc))
    | @step r1 s1 r2 s2 x2 hc hb _ ih =>
      obtain ⟨b, hbr, hb'⟩ := hB r1 s1 r2 s2 hb
      subst hbr
      exact .step ((hC r1 s1).2 hc) hb' ih
  exact ⟨a, rfl, key r s (a, t) h⟩

theorem refillHeadOverlapping_trunc (p : ObjRef) (s : State DetExt) :
    refillHeadOverlapping (Z := Unit) p (trunc s) = refillHeadOverlapping (Z := DetExt) p s := by
  unfold refillHeadOverlapping
  simp only [Bind.bind, ReaderT.bind, Option.bind, readSchedContext_trunc]
  cases hh : readSchedContext (Z := DetExt) p s with
  | none => simp
  | some sc => simp [Lookup.oreturn]

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.whileLoop (fun _ _ => by simp only [refillHeadOverlapping_trunc]) (fun _ => ?_) _)

theorem readRefillHead_trunc (p : ObjRef) (s : State DetExt) :
    readRefillHead (Z := Unit) p (trunc s) = readRefillHead (Z := DetExt) p s := by
  unfold readRefillHead
  simp only [Bind.bind, ReaderT.bind, Option.bind, readSchedContext_trunc]
  cases hh : readSchedContext (Z := DetExt) p s with
  | none => simp
  | some sc =>
    by_cases hr : sc.scRefills = [] <;>
      simp [hr, Lookup.oreturn, Lookup.oassert, Lookup.ofail, trunc]

macro_rules
  | `(tactic| tsim1) => `(tactic| (apply TS.getsThe; intro s; exact readRefillHead_trunc _ s))
macro_rules
  | `(tactic| tsim1) => `(tactic| (exfalso; contradiction))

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

set_option maxHeartbeats 8000000 in
theorem tsl_fastFinalise (cap : Cap) (f : Bool) : TS (fastFinalise cap f : SMonad DetExt Unit) (fastFinalise cap f) := by
  cases cap <;> simp only [fastFinalise] <;> tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_endpoint (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.endpointCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.endpointCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_notification (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.notificationCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.notificationCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_reply (r : ObjRef) (a : CapRights) (fin : Bool) : TS (finaliseCap (.replyCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.replyCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_thread (r : ObjRef) (fin : Bool) : TS (finaliseCap (.threadCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.threadCap r) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_sc (r : ObjRef) (a : Nat) (fin : Bool) : TS (finaliseCap (.schedContextCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.schedContextCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 8000000 in
theorem tsl_fin_irq (r : Irq) (fin : Bool) : TS (finaliseCap (.irqHandlerCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.irqHandlerCap r) fin) := by
  simp only [finaliseCap]
  tsim

end

end Fl4ProofsA64.P4
