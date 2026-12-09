/-
P4 (DESIGN.md §9), confidentiality **C4, the finaliser under `trunc`** (`hFn` of `ConfTruncRd`, all arms but the arch one).

`finaliseCap` at `DetExt` truncates to `finaliseCap` at `Unit`: every arm is a `tsim` closure over the leaves of `ConfTruncSim` and those added here
(`maybeM`, `mapMx`, the scheduling-context refill readers, the queue and scheduler primitives of `cancelAllIpc` / `cancelAllSignals` / `suspend`).
**`[S-arch] hFnArch`**: the `archObjectCap` arm (`archFinaliseCap`: VSpace / ASID pool / VCPU) is a named premise, under the same declared limit as the arch part of `FcArms` (C6).
-/
import Fl4ProofsA64.P4.ConfTruncSim
import Fl4ProofsA64.P4.ConfTruncRd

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
  rw [hs0, hs1] at h2
  obtain ⟨b, hab, hb⟩ := h s s a t h2
  exact ⟨b, hab, ⟨(trunc s, trunc s), Set.mem_singleton _, hb⟩⟩

macro_rules
  | `(tactic| tsim1) => `(tactic| refine TS.get_bind (fun _ => TS.bind (TS.assert _) fun _ => ?_))
macro_rules
  | `(tactic| tsim1) => `(tactic| (apply TS.gets; intro s; simp only [isFinalCap'_trunc]))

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

/-- **`[S-arch] hFnArch`**: the `archObjectCap` arm of the finaliser truncates (`archFinaliseCap`: VSpace / ASID pool / VCPU), under the same declared limit as the arch part of `FcArms` (C6). -/
def HFnArch : Prop := ∀ (a : ArchCap) (f : Bool),
  TS (archFinaliseCap a f : SMonad DetExt (Cap × Cap)) (archFinaliseCap a f : SMonad Unit (Cap × Cap))

set_option maxHeartbeats 8000000 in
theorem tsl_fin_simple (cap : Cap) (fin : Bool)
    (h : cap = .nullCap ∨ (∃ a b c d, cap = .untypedCap a b c d) ∨ (∃ r b g, cap = .cnodeCap r b g) ∨ cap = .domainCap ∨
      cap = .schedControlCap ∨ (∃ r b n, cap = .zombie r b n) ∨ cap = .irqControlCap) :
    TS (finaliseCap cap fin : SMonad DetExt (Cap × Cap)) (finaliseCap cap fin) := by
  rcases h with rfl | ⟨a, b, c, d, rfl⟩ | ⟨r, b, g, rfl⟩ | rfl | rfl | ⟨r, b, n, rfl⟩ | rfl <;> simp only [finaliseCap] <;> tsim

/-- **`hFn` of `ConfTruncRd`**: the finaliser at `DetExt` truncates to the finaliser at `Unit`, for every cap but the arch ones (`hFnArch`). -/
theorem tsl_finaliseCap (hA : HFnArch) (cap : Cap) (fin : Bool) :
    TS (finaliseCap cap fin : SMonad DetExt (Cap × Cap)) (finaliseCap cap fin : SMonad Unit (Cap × Cap)) := by
  cases cap with
  | endpointCap r a b => exact tsl_fin_endpoint r a b fin
  | notificationCap r a b => exact tsl_fin_notification r a b fin
  | replyCap r a => exact tsl_fin_reply r a fin
  | threadCap r => exact tsl_fin_thread r fin
  | schedContextCap r a => exact tsl_fin_sc r a fin
  | irqHandlerCap r => exact tsl_fin_irq r fin
  | archObjectCap a => exact hA a fin
  | nullCap => exact tsl_fin_simple _ fin (Or.inl rfl)
  | untypedCap a b c d => exact tsl_fin_simple _ fin (Or.inr (Or.inl ⟨a, b, c, d, rfl⟩))
  | cnodeCap r b g => exact tsl_fin_simple _ fin (Or.inr (Or.inr (Or.inl ⟨r, b, g, rfl⟩)))
  | domainCap => exact tsl_fin_simple _ fin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | schedControlCap => exact tsl_fin_simple _ fin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | zombie r b n => exact tsl_fin_simple _ fin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, b, n, rfl⟩))))))
  | irqControlCap => exact tsl_fin_simple _ fin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- `RdCtx.good` with the finaliser premise discharged up to `hFnArch`. -/
theorem rdCtx_good_of_hFnArch {L : Type} {aag : PASA L} {K : State Unit → Prop} (hF : FinOk aag K finaliseCap) (hS : FinStable aag K) (hA : HFnArch)
    (c : RecDelCall) (σ : State DetExt) (y : Except Unit (Bool × Cap) × State DetExt) (hy : y ∈ ((recDel c : PMonad DetExt (Bool × Cap)).run σ).1)
    (hp : PasRefined aag σ) (hk : K (trunc σ)) (hpre : RdPre aag c) : (PasRefined aag y.2 ∧ K (trunc y.2)) ∧ RdRes aag c y.1 :=
  rdCtx_good_of_trunc hF hS (tsl_finaliseCap hA) c σ y hy hp hk hpre

/-- `RdCtx.fin` with the finaliser premise discharged up to `hFnArch`. -/
theorem rdCtx_fin_of_hFnArch {L : Type} {aag : PASA L} {K : State Unit → Prop} (hF : FinOk aag K finaliseCap) (hA : HFnArch)
    (cap : Cap) (σ : State DetExt) (slot : CslotPtr) (hp : PasRefined aag σ) (hk : K (trunc σ)) (hh : HolderOkA σ slot.1)
    (hc : capsOfState σ slot = some cap) (hown : aag.objAbs slot.1 = aag.subject)
    (x : (Cap × Cap) × State DetExt) (hx : x ∈ ((finaliseCap cap (decide (isFinalCap' cap σ)) : SMonad DetExt (Cap × Cap)) σ).1) :
    PasRefined aag x.2 ∧ K (trunc x.2) ∧ ZombieOrNull x.1.1 ∧ CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2 :=
  rdCtx_fin_of_trunc hF (tsl_finaliseCap hA) cap σ slot hp hk hh hc hown x hx

end

end Fl4ProofsA64.P4
