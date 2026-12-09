/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S2: `invokeSchedContext`, the `consumed` / `bind` / `unbindObject` arms** (l4v `invoke_sched_context_reads_respects`).

* **consumed** (`returnConsumed`): reads the (observed) context and rewrites its `scConsumed`; the branch and the returned words depend on the context only, so both runs return the same words and write the same value.
* **bind / unbindObject, thread**: `schedContextBindTcb_rr` / `schedContextUnbindTcb_rr` (`ConfInvTcbBind`).
* **bind / unbindObject, notification**: two reference writes (`ntfnSc`, `scNtfn`) on an observed notification and an observed context; the unbind first reads the context's `scNtfn`, equal in both runs.

`ScInvPre aag iv` is the precondition (observed context, observed thread/notification, the objects' kinds, and the thread arms' `ScbPre`/`ScuPre`); the arms whose cap is neither a thread nor a notification fail (no outcome).
`unbind`/`yieldTo` are not covered (S3). No [J]/[W]; the scope premises are those of `ConfInvTcbBind`.
-/
import Fl4ProofsA64.P4.ConfInvTcbBind

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### Notification bind / unbind -/

/-- The notification is the same in two related runs (it is readable). -/
theorem ntfn_same {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hsub : aag.canRead p) {x y : Notification} (hx : s.kheap p = some (.notification x)) (hy : t.kheap p = some (.notification y)) : x = y := by
  have e0 := kheap_eq_of_obs hI hA (Or.inl hsub : aag.canRead p ∨ aag.canAffect l p)
  rw [hx, hy] at e0
  exact KernelObject.notification.inj (Option.some.inj e0)

theorem setNtfnSc_eq {σ : State DetExt} {n : ObjRef} {y : Notification} (hk : σ.kheap n = some (.notification y)) (v : Option ObjRef) :
    setNtfnObjRef (Z := DetExt) ntfnScUpdate n v σ = ({((), updK σ n (.notification (ntfnScUpdate (fun _ => v) y)))}, False) := by
  unfold setNtfnObjRef updateSkObjRef
  exact (nd_bind_one (getNotification_eq hk) _).trans (setNotification_eq _ hk)

/-- Two writes: the notification's `ntfnSc` and the context's `scNtfn`. -/
def nbStep (σ : State DetExt) (sc n : ObjRef) (c : SchedContext) (m : Nat) (y : Notification) (v : Option ObjRef) (w : Option ObjRef) : State DetExt :=
  updK (updK σ n (.notification (ntfnScUpdate (fun _ => v) y))) sc (.schedContext (scNtfnUpdate (fun _ => w) c) m)

theorem nbWrites_eq {σ : State DetExt} {sc n : ObjRef} {c : SchedContext} {m : Nat} {y : Notification}
    (hk : σ.kheap n = some (.notification y)) (hs : σ.kheap sc = some (.schedContext c m)) (v w : Option ObjRef) :
    (do setNtfnObjRef (Z := DetExt) ntfnScUpdate n v
        setScObjRef scNtfnUpdate sc w : SMonad DetExt Unit) σ = ({((), nbStep σ sc n c m y v w)}, False) := by
  have hne : sc ≠ n := fun e => by rw [e, hk] at hs; cases hs
  rw [nd_bind_one (setNtfnSc_eq hk v)]
  have ks : (updK σ n (.notification (ntfnScUpdate (fun _ => v) y))).kheap sc = some (.schedContext c m) := by
    rw [updK_kheap, Function.update_of_ne hne]; exact hs
  exact updateSchedContext_eq _ ks

theorem nbWrites_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (sc n : ObjRef) (c : SchedContext) (m : Nat) (y : Notification) (v w : Option ObjRef) :
    ReadsEquiv aag (nbStep s sc n c m y v w) (nbStep t sc n c m y v w) ∧ AffectsEquiv aag l (nbStep s sc n c m y v w) (nbStep t sc n c m y v w) := by
  have w1 := write2_equiv hI hA n (NonArch.notification (ntfnScUpdate (fun _ => v) y)) (NonArch.notification (ntfnScUpdate (fun _ => v) y)) fun _ => rfl
  exact write2_equiv w1.1 w1.2 sc (NonArch.schedContext (scNtfnUpdate (fun _ => w) c) m) (NonArch.schedContext (scNtfnUpdate (fun _ => w) c) m) fun _ => rfl

theorem getScNtfn_eq {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    getScObjRef (Z := DetExt) SchedContext.scNtfn sc σ = ({(c.scNtfn, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_one (getSchedContext_eq' hs)]
  rfl

/-- The unbind of the context's notification, `c.scNtfn = some n`. -/
theorem unbindNtfn_some {σ : State DetExt} {sc n : ObjRef} {c : SchedContext} {m : Nat} {y : Notification}
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap n = some (.notification y)) (hc : c.scNtfn = some n) :
    schedContextUnbindNtfn (Z := DetExt) sc σ = ({((), nbStep σ sc n c m y none none)}, False) := by
  unfold schedContextUnbindNtfn
  rw [nd_bind_one (getScNtfn_eq hs), hc]
  exact nbWrites_eq hk hs none none

theorem unbindNtfn_none {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat}
    (hs : σ.kheap sc = some (.schedContext c m)) (hc : c.scNtfn = none) :
    schedContextUnbindNtfn (Z := DetExt) sc σ = ({((), σ)}, False) := by
  unfold schedContextUnbindNtfn
  rw [nd_bind_one (getScNtfn_eq hs), hc]
  rfl

/-- The precondition of the notification unbind: the context, and its notification when it has one. -/
def UnbNtfnPre (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ ∀ n, c.scNtfn = some n → aag.canRead n ∧ ∃ y, σ.kheap n = some (.notification y)

theorem schedContextUnbindNtfn_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : UnbNtfnPre aag sc s) (hpt : UnbNtfnPre aag sc t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, m, hs, hn⟩ := hps
  obtain ⟨c', m', ht, hn'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases hc : c.scNtfn with _ | n
  · rw [unbindNtfn_none hs hc] at hx
    rw [unbindNtfn_none ht hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hI, hA⟩
  · obtain ⟨hr, ys, hk⟩ := hn n hc
    obtain ⟨-, yt, hk'⟩ := hn' n hc
    obtain rfl := ntfn_same hI hA hr hk hk'
    rw [unbindNtfn_some hs hk hc] at hx
    rw [unbindNtfn_some ht hk' hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact nbWrites_equiv hI hA sc n c m ys none none

/-- The precondition of the notification bind. -/
def NbPre (sc n : ObjRef) (σ : State DetExt) : Prop :=
  (∃ c m, σ.kheap sc = some (.schedContext c m)) ∧ ∃ y, σ.kheap n = some (.notification y)

theorem schedContextBindNtfn_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc n : ObjRef} (hsr : aag.canRead sc) (hr : aag.canRead n) (hps : NbPre sc n s) (hpt : NbPre sc n t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextBindNtfn sc n : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextBindNtfn sc n : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨⟨c, m, hs⟩, ys, hk⟩ := hps
  obtain ⟨⟨c', m', ht⟩, yt, hk'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl := ntfn_same hI hA hr hk hk'
  unfold schedContextBindNtfn at hx hy
  rw [nbWrites_eq hk hs] at hx
  rw [nbWrites_eq hk' ht] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact nbWrites_equiv hI hA sc n c m ys (some sc) (some n)

/-! ### Consumed -/

/-- The new `scConsumed` and the consumed time returned. -/
def consV (c : SchedContext) := if maxTicksToUs ≤ c.scConsumed then (ticksToUs maxTicksToUs, c.scConsumed - maxTicksToUs) else (ticksToUs c.scConsumed, 0)

theorem updateConsumed_eq {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    schedContextUpdateConsumed (Z := DetExt) sc σ = ({((consV c).1, updK σ sc (.schedContext (scConsumedUpdate (fun _ => (consV c).2) c) m))}, False) := by
  unfold schedContextUpdateConsumed
  rw [nd_bind_one (getSchedContext_eq' hs)]
  simp only [nd_pure_bind']
  unfold consV
  by_cases h : maxTicksToUs ≤ c.scConsumed
  · simp only [if_pos h]
    rw [nd_bind_one (updateSchedContext_eq _ hs)]
    rfl
  · simp only [if_neg h]
    rw [nd_bind_one (updateSchedContext_eq _ hs)]
    rfl

theorem returnConsumed_eq {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) :
    returnConsumed (Z := DetExt) sc σ = ({(wordsFromTime (consV c).1, updK σ sc (.schedContext (scConsumedUpdate (fun _ => (consV c).2) c) m))}, False) := by
  unfold returnConsumed
  rw [nd_bind_one (updateConsumed_eq hs)]
  rfl

theorem returnConsumed_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : ∃ c m, s.kheap sc = some (.schedContext c m)) (hpt : ∃ c m, t.kheap sc = some (.schedContext c m))
    {x y : List Data × State DetExt}
    (hx : x ∈ ((returnConsumed sc : SMonad DetExt (List Data)) s).1) (hy : y ∈ ((returnConsumed sc : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, m, hs⟩ := hps
  obtain ⟨c', m', ht⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [returnConsumed_eq hs] at hx
  rw [returnConsumed_eq ht] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨rfl, write2_equiv hI hA sc (NonArch.schedContext _ m) (NonArch.schedContext _ m) fun _ => rfl⟩

/-! ### `invokeSchedContext` -/

theorem bind_mem_inv {α β : Type} {σ : State DetExt} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {x : β × State DetExt}
    (h : x ∈ ((m >>= f) σ).1) : ∃ y ∈ (m σ).1, x ∈ (f y.1 y.2).1 := h

/-- The precondition of the covered arms (`consumed`, `bind`, `unbindObject`); the arms whose cap is neither a thread nor a notification fail. -/
def ScInvPre (aag : PASA L) : SchedContextInvocation → State DetExt → Prop
  | .invokeSchedContextConsumed sc, σ => aag.canRead sc ∧ ∃ c m, σ.kheap sc = some (.schedContext c m)
  | .invokeSchedContextBind sc (.threadCap tt), σ => aag.canRead tt ∧ aag.canRead sc ∧ ScbPre sc tt σ
  | .invokeSchedContextBind sc (.notificationCap n _ _), σ => aag.canRead n ∧ aag.canRead sc ∧ NbPre sc n σ
  | .invokeSchedContextBind _ _, _ => True
  | .invokeSchedContextUnbindObject sc (.threadCap _), σ => aag.canRead sc ∧ ScuPre aag sc σ
  | .invokeSchedContextUnbindObject sc (.notificationCap _ _ _), σ => aag.canRead sc ∧ UnbNtfnPre aag sc σ
  | .invokeSchedContextUnbindObject _ _, _ => True
  | _, _ => False

/-- **`invokeSchedContext` respects the equivalence, `consumed` / `bind` / `unbindObject` arms.** -/
theorem invokeSchedContext_rr3 (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (iv : SchedContextInvocation) (hps : ScInvPre aag iv s) (hpt : ScInvPre aag iv t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) s).1) (hy : y ∈ ((invokeSchedContext iv : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  cases iv with
  | invokeSchedContextConsumed sc => exact returnConsumed_rr aag l hI hA hps.1 hps.2 hpt.2 hx hy
  | invokeSchedContextBind sc cap =>
    cases cap with
    | threadCap tt =>
      have hx : x ∈ ((do schedContextBindTcb sc tt; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextBindTcb sc tt; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem_inv hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem_inv hy
      have r := schedContextBindTcb_rr aag l hI hA hps.1 hps.2.1 hps.2.2 hpt.2.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | notificationCap n b r =>
      have hx : x ∈ ((do schedContextBindNtfn sc n; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextBindNtfn sc n; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem_inv hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem_inv hy
      have r := schedContextBindNtfn_rr aag l hI hA hps.2.1 hps.1 hps.2.2 hpt.2.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | _ => exact absurd hx (by simp [invokeSchedContext, NonDet.fail])
  | invokeSchedContextUnbindObject sc cap =>
    cases cap with
    | threadCap tt =>
      have hx : x ∈ ((do schedContextUnbindTcb sc; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextUnbindTcb sc; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem_inv hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem_inv hy
      have r := schedContextUnbindTcb_rr aag l hI hA hps.1 hps.2 hpt.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | notificationCap n b r =>
      have hx : x ∈ ((do schedContextUnbindNtfn sc; return [] : SMonad DetExt (List Data)) s).1 := hx
      have hy : y ∈ ((do schedContextUnbindNtfn sc; return [] : SMonad DetExt (List Data)) t).1 := hy
      obtain ⟨y1, h1, hx'⟩ := bind_mem_inv hx
      obtain ⟨y2, h2, hy'⟩ := bind_mem_inv hy
      have r := schedContextUnbindNtfn_rr aag l hI hA hps.1 hps.2 hpt.2 h1 h2
      obtain rfl := Set.mem_singleton_iff.mp hx'
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact ⟨rfl, r⟩
    | _ => exact absurd hx (by simp [invokeSchedContext, NonDet.fail])
  | _ => exact hps.elim


end

end Fl4ProofsA64.P4
