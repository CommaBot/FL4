/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: read-only prefixes in two runs** (A64 `ConfTime`, `Agree`): two runs of a reader return the
same value and leave their states unchanged; the readers `endTimeslice` uses, and the premise `NoTimeoutPre`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRelQueueX2
import Fl4Proofs.P4.ConfCsLabX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Read-only prefixes: `Agree` -/

/-- Two runs of `m` return the same value and leave their states unchanged. -/
def Agree {α : Type} (s t : State DetExt) (m : SMonad DetExt α) : Prop :=
  ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ x.2 = s ∧ y.2 = t

theorem Agree.pure {α : Type} (s t : State DetExt) (a : α) : Agree s t (NonDet.pure a : SMonad DetExt α) := fun x hx y hy => by
  have e1 : x = (a, s) := hx
  have e2 : y = (a, t) := hy
  rw [e1, e2]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.gets {α : Type} {s t : State DetExt} {f : State DetExt → α} (h : f s = f t) : Agree s t (NonDet.gets f : SMonad DetExt α) :=
  fun x hx y hy => by
    have e1 : x = (f s, s) := hx
    have e2 : y = (f t, t) := hy
    rw [e1, e2, h]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.getsThe {α : Type} {s t : State DetExt} {f : State DetExt → Option α} (h : f s = f t) :
    Agree s t (NonDet.getsThe f : SMonad DetExt α) := fun x hx y hy => by
  obtain ⟨h1, h2⟩ := getsThe_mem' hx
  obtain ⟨h3, h4⟩ := getsThe_mem' hy
  rw [h] at h1
  exact ⟨Option.some.inj (h1.symm.trans h3), h2, h4⟩

theorem Agree.bind {α β : Type} {s t : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Agree s t m)
    (hf : ∀ a, Agree s t (f a)) : Agree s t (m >>= f) := fun x hx y hy => by
  obtain ⟨z, hz, hx2⟩ := bind_mem hx
  obtain ⟨z', hz', hy2⟩ := bind_mem hy
  obtain ⟨e1, e2, e3⟩ := hm z hz z' hz'
  rw [e2] at hx2
  rw [e3, ← e1] at hy2
  exact hf z.1 x hx2 y hy2

/-- Peel a read-only prefix: the rest only has to be shown for the (common) value. -/
theorem Agree.rrb {α β : Type} {s t : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β}
    {P : β × State DetExt → β × State DetExt → Prop} (hm : Agree s t m)
    (hf : ∀ a, (a, s) ∈ (m s).1 → (a, t) ∈ (m t).1 → ∀ x ∈ (f a s).1, ∀ y ∈ (f a t).1, P x y) :
    ∀ x ∈ ((m >>= f) s).1, ∀ y ∈ ((m >>= f) t).1, P x y := fun x hx y hy => by
  obtain ⟨⟨a, zs⟩, hz, hx2⟩ := bind_mem hx
  obtain ⟨⟨a', zt⟩, hz', hy2⟩ := bind_mem hy
  obtain ⟨e1, e2, e3⟩ := hm _ hz _ hz'
  dsimp only at e1 e2 e3 hx2 hy2
  rw [e2] at hx2 hz
  rw [e3] at hy2 hz'
  rw [← e1] at hy2 hz'
  exact hf a hz hz' x hx2 y hy2

theorem Agree.getSchedContext {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (getSchedContext p : SMonad DetExt SchedContext) := fun x hx y hy => by
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hx
  obtain ⟨m, hk', ht⟩ := getSchedContext_mem hy
  rw [h, hk'] at hk
  have := KernelObject.schedContext.inj (Option.some.inj hk)
  exact ⟨this.1.symm, hs, ht⟩

theorem Agree.threadGet {α : Type} {s t : State DetExt} {f : Tcb → α} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (threadGet f p : SMonad DetExt α) := fun x hx y hy => by
  obtain ⟨a, hk, e1⟩ := threadGet_memZ hx
  obtain ⟨b, hk', e2⟩ := threadGet_memZ hy
  rw [h, hk'] at hk
  have := KernelObject.tcb.inj (Option.some.inj hk)
  rw [e1, e2, ← this]; exact ⟨rfl, rfl, rfl⟩

theorem Agree.isRoundRobin {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (isRoundRobin p : SMonad DetExt Bool) :=
  (Agree.getSchedContext h).bind fun _ => Agree.pure s t _

theorem isRoundRobin_mem {σ : State DetExt} {p : ObjRef} {a : Bool} (h : (a, σ) ∈ ((isRoundRobin p : SMonad DetExt Bool) σ).1) :
    ∃ sc n, σ.kheap p = some (.schedContext sc n) ∧ a = decide (sc.scPeriod = 0) := by
  unfold isRoundRobin at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hy
  have e : (a, σ) = (decide (y.1.scPeriod = 0), y.2) := pure_mem h2
  exact ⟨y.1, n, hk, (Prod.mk.inj e).1⟩

theorem Agree.pureBind {α β : Type} {s t : State DetExt} {a : α} {f : α → SMonad DetExt β} (h : Agree s t (f a)) :
    Agree s t ((Pure.pure a : SMonad DetExt α) >>= f) := fun x hx y hy => by
  obtain ⟨z, hz, hx2⟩ := bind_mem hx
  obtain ⟨z', hz', hy2⟩ := bind_mem hy
  have e : z = (a, s) := pure_mem hz
  have e' : z' = (a, t) := pure_mem hz'
  rw [e] at hx2
  rw [e'] at hy2
  exact h x hx2 y hy2

theorem Agree.getCap {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) : Agree s t (getCap slot : SMonad DetExt Cap) := fun _ hx _ hy => getCap_pair hI hA hsl hx hy

theorem agree_isValidTimeoutHandler {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {ct : ObjRef} (hc : aag.canRead ct) : Agree s t (isValidTimeoutHandler ct : SMonad DetExt Bool) := by
  unfold isValidTimeoutHandler
  exact Agree.pureBind ((Agree.getCap hI hA (slot := getTcbTimeoutHandlerPtr ct) hc).bind fun _ => Agree.pure s t _)

/-- The validity test of `endTimeslice`: a thread in `runningVM` has none. -/
def etValid (ts : ThreadState) (ct : ObjRef) : SMonad DetExt Bool :=
  if ts = .runningVM then pure false else isValidTimeoutHandler ct

theorem etValid_mem {ts : ThreadState} {ct : ObjRef} {σ : State DetExt} {a : Bool} (h : (a, σ) ∈ ((etValid ts ct) σ).1) :
    (ts = .runningVM ∧ a = false) ∨ (ts ≠ .runningVM ∧ ∃ c, capsOfState σ (getTcbTimeoutHandlerPtr ct) = some c ∧ a = isEpCap c) := by
  unfold etValid at h
  by_cases hts : ts = .runningVM
  · rw [if_pos hts] at h
    have e : (a, σ) = (false, σ) := h
    exact Or.inl ⟨hts, (Prod.mk.inj e).1⟩
  · rw [if_neg hts] at h
    right
    refine ⟨hts, ?_⟩
    have h' : (a, σ) ∈ ((isValidTimeoutHandler ct : SMonad DetExt Bool) σ).1 := h
    unfold isValidTimeoutHandler at h'
    obtain ⟨y1, hy1, h1⟩ := bind_mem h'
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e1 : y1 = (getTcbTimeoutHandlerPtr ct, σ) := hy1
    subst e1
    obtain ⟨hc, hs2⟩ := getCap_memC hy2
    have e : (a, σ) = (isEpCap y2.1, y2.2) := pure_mem h2
    exact ⟨y2.1, hc, (Prod.mk.inj e).1⟩

/-- **`endTimeslice` without a timeout fault**: the line `NoTimeoutPre` is single-state (a round-robin context, a `runningVM` thread or a
non-endpoint timeout handler); the postponed (not ready or insufficient) branch is `postpone_rrX` under `PostponePre`. -/
def NoTimeoutPre (canTimeout : Bool) (σ : State DetExt) : Prop :=
  canTimeout = true → ∀ sc n, σ.kheap σ.curSc = some (.schedContext sc n) → sc.scPeriod ≠ 0 →
    ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState ≠ .runningVM →
      ∀ c, capsOfState σ (getTcbTimeoutHandlerPtr σ.curThread) = some c → isEpCap c = false

theorem readRefillHead_congr {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    readRefillHead (Z := DetExt) p s = readRefillHead (Z := DetExt) p t := by
  unfold readRefillHead readSchedContext readObject
  cases hk : t.kheap p with
  | none => simp [Bind.bind, ReaderT.bind, Option.bind, h, hk]
  | some ko =>
    cases ko with
    | schedContext sc n =>
      by_cases hr : sc.scRefills = [] <;>
        simp [Bind.bind, ReaderT.bind, Option.bind, h, hk, hr, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
    | _ => simp [Bind.bind, ReaderT.bind, Option.bind, h, hk, Lookup.oreturn, Lookup.ofail]

theorem Agree.getScRefillReady {s t : State DetExt} {p : ObjRef} (h : s.kheap p = t.kheap p) (hc : s.curTime = t.curTime) :
    Agree s t (getScRefillReady p : SMonad DetExt Bool) :=
  Agree.getsThe (by
    unfold readScRefillReady
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_congr h, Lookup.asks, hc, Lookup.oreturn])

theorem Agree.getScRefillSufficient {s t : State DetExt} {p : ObjRef} (u : Ticks) (h : s.kheap p = t.kheap p) :
    Agree s t (getScRefillSufficient p u : SMonad DetExt Bool) :=
  Agree.getsThe (by
    unfold readScRefillSufficient
    simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_congr h, Lookup.oreturn])

/-- The conclusion of every `*_rr` theorem. -/
def RRP (aag : PASX L) (l : L) (x y : Unit × State DetExt) : Prop :=
  ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2

/-- `RRP` with the frame of the two runs (kheap and scheduler action unchanged). -/
def RRF (aag : PASX L) (l : L) (s t : State DetExt) (x y : Unit × State DetExt) : Prop :=
  ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ x.2.schedulerAction = s.schedulerAction ∧
    y.2.kheap = t.kheap ∧ y.2.schedulerAction = t.schedulerAction

theorem agree_etValid {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {ct : ObjRef}
    (hc : aag.canRead ct) (ts : ThreadState) : Agree s t (etValid ts ct) := by
  unfold etValid
  split_ifs
  · exact Agree.pure s t false
  · exact agree_isValidTimeoutHandler hI hA hc

theorem agree_getScObjRef {s t : State DetExt} {f : SchedContext → Option ObjRef} {p : ObjRef} (h : s.kheap p = t.kheap p) :
    Agree s t (getScObjRef f p : SMonad DetExt (Option ObjRef)) := by
  unfold getScObjRef
  exact (Agree.getSchedContext h).bind fun _ => Agree.pure s t _

theorem agree_assertOpt {α : Type} {s t : State DetExt} (o : Option α) : Agree s t (NonDet.assertOpt o : SMonad DetExt α) := by
  cases o with
  | none => exact fun x hx => absurd (show x ∈ (∅ : Set (α × State DetExt)) from hx) (Set.notMem_empty _)
  | some a => exact Agree.pure s t a

end

end Fl4Proofs.P4
