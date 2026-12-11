/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `invokeSchedContext`, the `consumed` arm and the notification bind / unbind arms**
(A64 `ConfInvSc`; l4v `invoke_sched_context_reads_respects`). Premises, single-state: [S] the context and the notification are readable and of
their kind. The thread arms are not covered here. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSchedScX
import Fl4Proofs.P4.ConfRelQueueX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Notification bind / unbind -/

/-- The notification is the same in two related runs (it is readable). -/
theorem ntfn_sameX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    (hsub : aag.canRead p) {x y : Notification} (hx : s.kheap p = some (.notification x)) (hy : t.kheap p = some (.notification y)) : x = y := by
  have e0 := kheap_obsX hI hA (Or.inl hsub : aag.canRead p ∨ aag.canAffect l p)
  rw [hx, hy] at e0
  exact KernelObject.notification.inj (Option.some.inj e0)

theorem setNtfnSc_eqX {σ : State DetExt} {n : ObjRef} {y : Notification} (hk : σ.kheap n = some (.notification y)) (v : Option ObjRef) :
    setNtfnObjRef (Z := DetExt) ntfnScUpdate n v σ = ({((), updK σ n (.notification (ntfnScUpdate (fun _ => v) y)))}, False) := by
  unfold setNtfnObjRef updateSkObjRef
  exact (nd_bind_one (getNotification_eq hk) _).trans (setNotification_eq _ hk)

/-- Two writes: the notification's `ntfnSc` and the context's `scNtfn`. -/
def nbStepX (σ : State DetExt) (sc n : ObjRef) (c : SchedContext) (m : Nat) (y : Notification) (v : Option ObjRef) (w : Option ObjRef) : State DetExt :=
  updK (updK σ n (.notification (ntfnScUpdate (fun _ => v) y))) sc (.schedContext (scNtfnUpdate (fun _ => w) c) m)

theorem nbWrites_eqX {σ : State DetExt} {sc n : ObjRef} {c : SchedContext} {m : Nat} {y : Notification}
    (hk : σ.kheap n = some (.notification y)) (hs : σ.kheap sc = some (.schedContext c m)) (v w : Option ObjRef) :
    (do setNtfnObjRef (Z := DetExt) ntfnScUpdate n v
        setScObjRef scNtfnUpdate sc w : SMonad DetExt Unit) σ = ({((), nbStepX σ sc n c m y v w)}, False) := by
  have hne : sc ≠ n := fun e => by rw [e, hk] at hs; cases hs
  rw [nd_bind_one (setNtfnSc_eqX hk v)]
  have ks : (updK σ n (.notification (ntfnScUpdate (fun _ => v) y))).kheap sc = some (.schedContext c m) := by
    rw [updK_kheap, Function.update_of_ne hne]; exact hs
  exact xsc_updSc _ ks

theorem nbWrites_equivX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (sc n : ObjRef) (c : SchedContext) (m : Nat) (y : Notification) (v w : Option ObjRef) :
    ReadsEquivX aag (nbStepX s sc n c m y v w) (nbStepX t sc n c m y v w) ∧ AffectsEquivX aag l (nbStepX s sc n c m y v w) (nbStepX t sc n c m y v w) := by
  have w1 := xcb_reads_write hI (p := n) (ko := .notification (ntfnScUpdate (fun _ => v) y))
    (ko' := .notification (ntfnScUpdate (fun _ => v) y)) trivial trivial (fun _ => rfl)
  have v1 := xcb_affects_write hA (p := n) (ko := .notification (ntfnScUpdate (fun _ => v) y))
    (ko' := .notification (ntfnScUpdate (fun _ => v) y)) trivial trivial (fun _ => rfl)
  exact ⟨xcb_reads_write w1 (p := sc) (ko := .schedContext (scNtfnUpdate (fun _ => w) c) m)
      (ko' := .schedContext (scNtfnUpdate (fun _ => w) c) m) trivial trivial (fun _ => rfl),
    xcb_affects_write v1 (p := sc) (ko := .schedContext (scNtfnUpdate (fun _ => w) c) m)
      (ko' := .schedContext (scNtfnUpdate (fun _ => w) c) m) trivial trivial (fun _ => rfl)⟩

theorem getScNtfn_eqX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    getScObjRef (Z := DetExt) SchedContext.scNtfn sc σ = ({(c.scNtfn, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_one (xsc_getSc hs)]
  rfl

/-- The unbind of the context's notification, `c.scNtfn = some n`. -/
theorem unbindNtfn_someX {σ : State DetExt} {sc n : ObjRef} {c : SchedContext} {m : Nat} {y : Notification}
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap n = some (.notification y)) (hc : c.scNtfn = some n) :
    schedContextUnbindNtfn (Z := DetExt) sc σ = ({((), nbStepX σ sc n c m y none none)}, False) := by
  unfold schedContextUnbindNtfn
  rw [nd_bind_one (getScNtfn_eqX hs), hc]
  exact nbWrites_eqX hk hs none none

theorem unbindNtfn_noneX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat}
    (hs : σ.kheap sc = some (.schedContext c m)) (hc : c.scNtfn = none) :
    schedContextUnbindNtfn (Z := DetExt) sc σ = ({((), σ)}, False) := by
  unfold schedContextUnbindNtfn
  rw [nd_bind_one (getScNtfn_eqX hs), hc]
  rfl

/-- The precondition of the notification unbind: the context, and its notification when it has one. -/
def UnbNtfnPreX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ ∀ n, c.scNtfn = some n → aag.canRead n ∧ ∃ y, σ.kheap n = some (.notification y)

theorem schedContextUnbindNtfn_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : UnbNtfnPreX aag sc s) (hpt : UnbNtfnPreX aag sc t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, hs, hn⟩ := hps
  obtain ⟨c', m', ht, hn'⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases hc : c.scNtfn with _ | n
  · rw [unbindNtfn_noneX hs hc] at hx
    rw [unbindNtfn_noneX ht hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hI, hA⟩
  · obtain ⟨hr, ys, hk⟩ := hn n hc
    obtain ⟨-, yt, hk'⟩ := hn' n hc
    obtain rfl := ntfn_sameX hI hA hr hk hk'
    rw [unbindNtfn_someX hs hk hc] at hx
    rw [unbindNtfn_someX ht hk' hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact nbWrites_equivX hI hA sc n c m ys none none

/-- The precondition of the notification bind. -/
def NbPreX (sc n : ObjRef) (σ : State DetExt) : Prop :=
  (∃ c m, σ.kheap sc = some (.schedContext c m)) ∧ ∃ y, σ.kheap n = some (.notification y)

theorem schedContextBindNtfn_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc n : ObjRef} (hsr : aag.canRead sc) (hr : aag.canRead n) (hps : NbPreX sc n s) (hpt : NbPreX sc n t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextBindNtfn sc n : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextBindNtfn sc n : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨⟨c, m, hs⟩, ys, hk⟩ := hps
  obtain ⟨⟨c', m', ht⟩, yt, hk'⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl := ntfn_sameX hI hA hr hk hk'
  unfold schedContextBindNtfn at hx hy
  rw [nbWrites_eqX hk hs] at hx
  rw [nbWrites_eqX hk' ht] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact nbWrites_equivX hI hA sc n c m ys (some sc) (some n)

/-! ### Consumed -/

/-- The new `scConsumed` and the consumed time returned. -/
def consVX (c : SchedContext) := if maxTicksToUs ≤ c.scConsumed then (ticksToUs maxTicksToUs, c.scConsumed - maxTicksToUs) else (ticksToUs c.scConsumed, 0)

theorem updateConsumed_eqX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    schedContextUpdateConsumed (Z := DetExt) sc σ = ({((consVX c).1, updK σ sc (.schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m))}, False) := by
  unfold schedContextUpdateConsumed
  rw [nd_bind_one (xsc_getSc hs)]
  simp only [nd_pure_bind']
  unfold consVX
  by_cases h : maxTicksToUs ≤ c.scConsumed
  · simp only [if_pos h]
    rw [nd_bind_one (xsc_updSc _ hs)]
    rfl
  · simp only [if_neg h]
    rw [nd_bind_one (xsc_updSc _ hs)]
    rfl

theorem returnConsumed_eqX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    returnConsumed (Z := DetExt) sc σ = ({(wordsFromTime (consVX c).1, updK σ sc (.schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m))}, False) := by
  unfold returnConsumed
  rw [nd_bind_one (updateConsumed_eqX hs)]
  rfl

theorem returnConsumed_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : ∃ c m, s.kheap sc = some (.schedContext c m)) (hpt : ∃ c m, t.kheap sc = some (.schedContext c m))
    {x y : List Data × State DetExt}
    (hx : x ∈ ((returnConsumed sc : SMonad DetExt (List Data)) s).1) (hy : y ∈ ((returnConsumed sc : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, hs⟩ := hps
  obtain ⟨c', m', ht⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [returnConsumed_eqX hs] at hx
  rw [returnConsumed_eqX ht] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨rfl, xcb_reads_write hI (p := sc) (ko := .schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m)
      (ko' := .schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m) trivial trivial (fun _ => rfl),
    xcb_affects_write hA (p := sc) (ko := .schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m)
      (ko' := .schedContext (scConsumedUpdate (fun _ => (consVX c).2) c) m) trivial trivial (fun _ => rfl)⟩

/-! ### The arms of `invokeSchedContext` covered here -/

/-- [S] The precondition of the `consumed` and notification arms; the thread arms are not covered here, and the arms whose cap is neither a
thread nor a notification fail. -/
def ScNtfnPreX (aag : PASX L) : SchedContextInvocation → State DetExt → Prop
  | .invokeSchedContextConsumed sc, σ => aag.canRead sc ∧ ∃ c m, σ.kheap sc = some (.schedContext c m)
  | .invokeSchedContextBind sc (.notificationCap n _ _), σ => aag.canRead n ∧ aag.canRead sc ∧ NbPreX sc n σ
  | .invokeSchedContextUnbindObject sc (.notificationCap _ _ _), σ => aag.canRead sc ∧ UnbNtfnPreX aag sc σ
  | _, _ => False

theorem invokeSchedContext_ntfn_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (iv : SchedContextInvocation) (hps : ScNtfnPreX aag iv s) (hpt : ScNtfnPreX aag iv t)
    {x y : List Data × State DetExt} (hx : x ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases iv with
  | invokeSchedContextConsumed sc => exact returnConsumed_rrX aag l hI hA hps.1 hps.2 hpt.2 hx hy
  | invokeSchedContextBind sc cap =>
    cases cap with
    | notificationCap n b r =>
      have hx : x ∈ ((do schedContextBindNtfn sc n; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextBindNtfn sc n; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem hy
      have r := schedContextBindNtfn_rrX aag l hI hA hps.2.1 hps.1 hps.2.2 hpt.2.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | _ => exact hps.elim
  | invokeSchedContextUnbindObject sc cap =>
    cases cap with
    | notificationCap n b r =>
      have hx : x ∈ ((do schedContextUnbindNtfn sc; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextUnbindNtfn sc; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem hy
      have r := schedContextUnbindNtfn_rrX aag l hI hA hps.1 hps.2 hpt.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | _ => exact hps.elim
  | _ => exact hps.elim

end

end Fl4Proofs.P4
