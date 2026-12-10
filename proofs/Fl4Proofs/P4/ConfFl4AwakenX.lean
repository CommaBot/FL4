/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's TCB timer step in two runs** (`fl4Awaken`, `Fl4Spec/Ext/Timer`).

`fl4Awaken` is any finite sequence of timer firings, so two arbitrary runs of it are not related. The statement here is
relative to a **common firing sequence** (`XflFires tr`): each element is a firing, with the signal `(n, b)` it sends or none.
`xfl_awaken_iff` ties the sequences to `fl4Awaken`. **Not covered: runs that fire differently, and in particular firings on a
notification hidden from the subject.**

[S] `XflOk`: at each signal both runs are in the same Signal arm of a readable notification (wake, bound receiver, or the
badge is only stored), with that arm's premises. No [J]/[P]/[W].
-/
import Fl4Spec.Ext.Timer
import Fl4Proofs.P4.ConfNtfnScBoundX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

abbrev xflFlag (σ : State DetExt) : State DetExt := { σ with reprogramTimer := true }

/-- A sequence of timer firings: `none` fires a timer without a bound notification. -/
inductive XflFires : List (Option (ObjRef × Badge)) → State DetExt → State DetExt → Prop
  | nil (σ : State DetExt) : XflFires [] σ σ
  | skip {tr σ τ} : XflFires tr (xflFlag σ) τ → XflFires (none :: tr) σ τ
  | sig {tr σ σ1 τ n b} : (∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n) →
      sendSignal (Z := DetExt) n b σ = ({((), σ1)}, False) → XflFires tr (xflFlag σ1) τ → XflFires (some (n, b) :: tr) σ τ

/-- **The sequences are exactly `fl4Awaken`'s outcomes.** -/
theorem xfl_awaken_iff (σ τ : State DetExt) :
    ((), τ) ∈ ((fl4Awaken : SMonad DetExt Unit) σ).1 ↔ ∃ tr, XflFires tr σ τ := by
  rw [mem_fl4Awaken]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil _⟩
    | head h1 _ ih =>
      obtain ⟨tr, ht⟩ := ih
      obtain ⟨σ1, hs, rfl⟩ := h1
      rcases hs with rfl | ⟨t, tc, n, b, k, bn, run⟩
      · exact ⟨none :: tr, .skip ht⟩
      · exact ⟨some (n, b) :: tr, .sig ⟨t, tc, k, bn⟩ run ht⟩
  · rintro ⟨tr, h⟩
    induction h with
    | nil => exact Relation.ReflTransGen.refl
    | skip _ ih => exact Relation.ReflTransGen.head ⟨_, Or.inl rfl, rfl⟩ ih
    | sig hb run _ ih =>
      obtain ⟨t, tc, k, bn⟩ := hb
      exact Relation.ReflTransGen.head ⟨_, Or.inr ⟨t, tc, _, _, k, bn, run⟩, rfl⟩ ih

/-! ### The arm that only stores the badge -/

/-- The notification keeps the signal: it is active, or idle with no bound thread waiting to receive. -/
def XflStore (n : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap n = some (.notification x) ∧ ((∃ b', x.ntfnObj = .activeNtfn b') ∨
    (x.ntfnObj = .idleNtfn ∧ ∀ d, x.ntfnBoundTcb = some d → ∃ y, σ.kheap d = some (.tcb y) ∧ receiveBlocked y.tcbState = false))

def xflNt (x : Notification) (b : Badge) : Notification :=
  ntfnObjUpdate (fun _ => match x.ntfnObj with
    | .activeNtfn b' => .activeNtfn (combineNtfnBadges b b')
    | _ => .activeNtfn b) x

theorem xfl_store_out {n : ObjRef} {σ : State DetExt} (b : Badge) {x : Notification} (k : σ.kheap n = some (.notification x))
    (h : XflStore n σ) : sendSignal (Z := DetExt) n b σ = ({((), updK σ n (.notification (xflNt x b)))}, False) := by
  obtain ⟨x', k', hc⟩ := h
  obtain rfl : x = x' := KernelObject.notification.inj (Option.some.inj (k.symm.trans k'))
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq k)]
  unfold xflNt
  rcases hc with ⟨b', ha⟩ | ⟨hi, hbt⟩
  · rw [ha]
    exact setNotification_eq _ k
  · cases hb : x.ntfnBoundTcb with
    | none =>
      rw [hi]
      exact setNotification_eq _ k
    | some d =>
      obtain ⟨y, ky, hr⟩ := hbt d hb
      rw [hi]
      show (getThreadState d >>= _) σ = _
      rw [nd_bind_one (getThreadState_eq ky), if_neg (by rw [hr]; exact Bool.false_ne_true)]
      exact setNotification_eq _ k

/-! ### One signal, then the sequence -/

/-- [S] Both runs take the same arm of the Signal on the readable notification `n`. -/
def XflPair (aag : PASX L) (l : L) (n : ObjRef) (b : Badge) (s t : State DetExt) : Prop :=
  aag.canRead n ∧
    ((∃ d rest, aag.canRead d ∧ XnscWake aag l n d rest b s ∧ XnscWake aag l n d rest b t) ∨
     (∃ d, aag.canRead d ∧ XnscBound aag l n d b s ∧ XnscBound aag l n d b t) ∨
     (XflStore n s ∧ XflStore n t))

theorem xfl_signal_rr (aag : PASX L) (l : L) {n : ObjRef} {b : Badge} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (h : XflPair aag l n b s t) {x y : Unit × State DetExt}
    (hx : x ∈ ((sendSignal n b : SMonad DetExt Unit) s).1) (hy : y ∈ ((sendSignal n b : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨hn, h⟩ := h
  rcases h with ⟨d, rest, hd, hs, ht⟩ | ⟨d, hd, hs, ht⟩ | ⟨hs, ht⟩
  · exact (xnsc_sendSignal_wake_rr aag l n d rest b hn hd s t hI hA hs ht x hx y hy).2
  · exact (xnsc_sendSignal_bound_rr aag l n d b hn hd s t hI hA hs ht x hx y hy).2
  · obtain ⟨xs, ks, -⟩ := id hs
    have kt : t.kheap n = some (.notification xs) := by
      rw [← kheap_obsX hI hA (Or.inl hn)]
      exact ks
    rw [xfl_store_out b ks hs] at hx
    rw [xfl_store_out b kt ht] at hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact xbl_write2 hI hA n (a := .notification (xflNt xs b)) (b := .notification (xflNt xs b)) trivial trivial (fun _ => rfl)

/-- [S] The premises along a common firing sequence. -/
def XflOk (aag : PASX L) (l : L) : List (Option (ObjRef × Badge)) → State DetExt → State DetExt → Prop
  | [], _, _ => True
  | none :: tr, s, t => XflOk aag l tr (xflFlag s) (xflFlag t)
  | some (n, b) :: tr, s, t => XflPair aag l n b s t ∧
      ∀ x ∈ ((sendSignal n b : SMonad DetExt Unit) s).1, ∀ y ∈ ((sendSignal n b : SMonad DetExt Unit) t).1,
        XflOk aag l tr (xflFlag x.2) (xflFlag y.2)

/-- **The timer step respects reads along a common firing sequence.** -/
theorem xfl_fires_rr (aag : PASX L) (l : L) (tr : List (Option (ObjRef × Badge))) {s t u v : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hOk : XflOk aag l tr s t) (hu : XflFires tr s u)
    (hv : XflFires tr t v) : ReadsEquivX aag u v ∧ AffectsEquivX aag l u v := by
  induction tr generalizing s t with
  | nil =>
    cases hu
    cases hv
    exact ⟨hI, hA⟩
  | cons e tr ih =>
    cases e with
    | none =>
      cases hu with
      | skip hu' =>
        cases hv with
        | skip hv' =>
          obtain ⟨I, A⟩ := xru_reprog hI hA true true
          exact ih I A hOk hu' hv'
    | some p =>
      obtain ⟨n, b⟩ := p
      cases hu with
      | sig _ r1 hu' =>
        cases hv with
        | sig _ r2 hv' =>
          have m1 := (show ((), _) ∈ ((sendSignal n b : SMonad DetExt Unit) s).1 by rw [r1]; rfl)
          have m2 := (show ((), _) ∈ ((sendSignal n b : SMonad DetExt Unit) t).1 by rw [r2]; rfl)
          obtain ⟨I1, A1⟩ := xfl_signal_rr aag l hI hA hOk.1 m1 m2
          obtain ⟨I, A⟩ := xru_reprog I1 A1 true true
          exact ih I A (hOk.2 _ m1 _ m2) hu' hv'

end

end Fl4Proofs.P4
