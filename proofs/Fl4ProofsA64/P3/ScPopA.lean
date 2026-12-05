/-
P3 (aarch64, A64-P3-MCS gen 13): **the SC half of `reply_pop` / `reply_remove` / `reply_remove_tcb`** on `SchedSRA`
(ruling 03:02Z gen-13 item 1; x86 `P3/ScCallPopRef`'s `reply_pop_refines` (its `replyUnlinkSc` computation `hfree`
and the SC `REPLY` write), `P3/ScCallRemove`'s `reply_remove_refinesU` (the cut case) and `P3/ScRemoveTcb`'s
`reply_remove_tcb_sc_refines` (`replyRemoveTcbSc`, its SC part), ported without x86's `CallRel`: on AArch64 the reply
words and the reply relation are IPC's).

FL4 (`crates/fl4-core/src/ipc.rs:185–239`) writes the SC's `REPLY` word only when the reply is the head of the SC's
stack: `Sc(next).set_reply(s, prev)` in `reply_pop`, `Sc(next).set_reply(s, 0)` in `reply_remove_tcb`; a reply further
down leaves the SC untouched. l4v changes `sc_replies` in all three cases and the replies' `reply_sc`.

* The spec: `fixHdA` / **`popStA`** / **`replyUnlinkSc_popA`** (l4v `reply_unlink_sc` of the stack's head:
  `sc_replies := tl`, the new head's `reply_sc := Some N`, the popped reply's `reply_sc := None`);
  **`replyUnlinkSc_cutA`** (`reply_unlink_sc` of a reply below the head: `sc_replies := takeWhile (≠ R)`, `repStA`);
  **`cutRsc_eqA`** (`reply_remove_tcb`'s SC update and `reply_sc := None`), `takeWhile_headRA` / `takeWhile_headA`.
* **`reply_pop_scA`** (x86 `reply_pop_refines`, its SC-word part): FL4 `obj.Sc.set_reply sc v` (`v` the popped
  reply's `PREV`, the stack's second element) against `reply_unlink_sc N R`: single outcome `popStA`, `SchedSRA` after,
  FL4 writing in `MWrA`, `SSzA`.
* **`reply_remove_tcb_scA`** (x86 `reply_remove_tcb_sc_refines`, `cut0`): FL4 `obj.Sc.set_reply sc 0` of the head
  against `reply_remove_tcb`'s `sc_replies := takeWhile (≠ R)` (= `[]`) and `reply_sc := None`.
* **`ScRelWA.same_reply`**, **`SchedSRA.cutA`** (x86 `CallRel.cut`'s SC side): a spec reply list with the same head
  keeps `SchedSRA` with FL4 unchanged, frame `MFrA`; **`reply_remove_cutA`** / **`reply_remove_tcb_cutA`**: the
  non-head cases of `reply_remove` (`reply_unlink_sc`) and `reply_remove_tcb`.

No named premise. Hypotheses (existing style, IPC's reply relation supplies them): `hc` (`sc ∈ Z.C`), `hkr` / `hrs`
(the reply `R` is a spec reply with its `reply_sc`), `hhd` (the stack's head), `hl` (the new head is the word written),
`htl` (the new head is a reply).
-/
import Fl4ProofsA64.P3.ScReplyBA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## The spec -/

section Spec
open Fl4SpecA64

/-- The new head's `reply_sc := Some N` of `reply_unlink_sc` (if the popped stack has one). -/
def fixHdA (σ : State Unit) (N : ObjRef) : List ObjRef → State Unit
  | [] => σ
  | h :: _ => rscA σ h (some N)

theorem fixHdA_nil (σ : State Unit) (N : ObjRef) : fixHdA σ N [] = σ := rfl

theorem fixHdA_cons (σ : State Unit) (N h : ObjRef) (t : List ObjRef) : fixHdA σ N (h :: t) = rscA σ h (some N) := rfl

theorem fixHdA_sc {σ : State Unit} {N : ObjRef} {l : List ObjRef} {q : ObjRef} {y : SchedContext} {n : Nat} :
    (fixHdA σ N l).kheap q = some (.schedContext y n) ↔ σ.kheap q = some (.schedContext y n) := by
  cases l with
  | nil => exact Iff.rfl
  | cons h t => exact rscA_sc

/-- **The spec state after `reply_unlink_sc N R` of the stack's head `R`** (module docstring). -/
def popStA (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) (R : ObjRef) : State Unit :=
  rscA (fixHdA (repStA σ N xs ns xs.scReplies.tail) N xs.scReplies.tail) R none

theorem popStA_def (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) (R : ObjRef) :
    popStA σ N xs ns R = rscA (fixHdA (repStA σ N xs ns xs.scReplies.tail) N xs.scReplies.tail) R none := rfl

theorem scReplies_getA {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat}
    (hks : σ.kheap N = some (.schedContext xs ns)) :
    Fl4Spec.NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) N) σ = ({(xs.scReplies, σ)}, False) := by
  unfold Fl4Spec.NonDet.liftM
  exact nd_bind_oneSc (getSchedContext_eqA hks) _

theorem setReplySc_rscA {σ : State Unit} {R : ObjRef} {xr : Reply} (h : σ.kheap R = some (.reply xr))
    (v : Option ObjRef) : setReplyObjRef (Z := Unit) replyScUpdate R v σ = ({((), rscA σ R v)}, False) := by
  rw [rscA_of h]; exact setReplySc_eqA h v

theorem repStA_ne {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat} {l : List ObjRef} {q : ObjRef}
    (h : q ≠ N) : (repStA σ N xs ns l).kheap q = σ.kheap q := by
  unfold repStA; rw [updKSc_kheap, Function.update_of_ne h]

/-- **l4v `reply_unlink_sc N R` of the stack's head** (x86 `reply_pop_refines`' `hfree`). -/
theorem replyUnlinkSc_popA {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat} {xr : Reply}
    (hks : σ.kheap N = some (.schedContext xs ns)) (hkr : σ.kheap R = some (.reply xr))
    (hrs : xr.replySc = some N) (hhd : xs.scReplies.head? = some R)
    (htl : ∀ h, xs.scReplies.tail.head? = some h → ∃ xh, σ.kheap h = some (.reply xh)) :
    replyUnlinkSc (Z := Unit) N R σ = ({((), popStA σ N xs ns R)}, False) := by
  have hNR : R ≠ N := fun e => by rw [e, hks] at hkr; cases hkr
  have hgr : getReply (Z := Unit) R σ = ({(xr, σ)}, False) := getSimpleKo_replyA hkr
  have hass : Fl4Spec.NonDet.assert (σ := State Unit) (xr.replySc = some N) σ = ({((), σ)}, False) := by
    simp [Fl4Spec.NonDet.assert, hrs]
  have hk1 : (repStA σ N xs ns xs.scReplies.tail).kheap R = some (.reply xr) := by rw [repStA_ne hNR]; exact hkr
  unfold replyUnlinkSc popStA
  rw [nd_bind_oneSc (scReplies_getA hks)]
  try beta_reduce
  rw [nd_bind_oneSc hgr]
  try beta_reduce
  rw [hhd, show the (some R) = R from rfl, if_pos rfl, nd_bind_oneSc hass,
    nd_bind_oneSc (updateSchedContext_eqA hks _),
    show updKSc σ N (.schedContext (scRepliesUpdate List.tail xs) ns) = repStA σ N xs ns xs.scReplies.tail from rfl]
  revert hk1
  cases hT : xs.scReplies.tail with
  | nil =>
    intro hk1
    rw [fixHdA_nil]
    exact setReplySc_rscA hk1 none
  | cons h t =>
    intro hk1
    obtain ⟨xh, hkh⟩ := htl h (by rw [hT]; rfl)
    have hhN : h ≠ N := fun e => by rw [e, hks] at hkh; cases hkh
    have hkh1 : (repStA σ N xs ns (h :: t)).kheap h = some (.reply xh) := by rw [repStA_ne hhN]; exact hkh
    rw [fixHdA_cons]
    refine (nd_bind_oneSc (setReplySc_eqA hkh1 (some N)) _).trans ?_
    rw [← rscA_of hkh1 (some N)]
    by_cases e : R = h
    · subst e
      exact setReplySc_rscA (xr := { xh with replySc := some N })
        (by rw [rscA_of hkh1, updKSc_kheap, Function.update_self]) none
    · exact setReplySc_rscA (by rw [rscA_ne _ e]; exact hk1) none

theorem takeWhile_headRA {l : List ObjRef} {R : ObjRef} (hh : l.head? = some R) :
    l.takeWhile (fun r => decide (r ≠ R)) = [] := by
  cases l with
  | nil => cases hh
  | cons a t => cases hh; simp

theorem takeWhile_headA {l : List ObjRef} {R h : ObjRef} (hh : l.head? = some h) (hne : h ≠ R) :
    (l.takeWhile fun r => decide (r ≠ R)).head? = some h := by
  cases l with
  | nil => cases hh
  | cons a t => cases hh; simp [List.takeWhile_cons, hne]

/-- **l4v `reply_unlink_sc N R` of a reply below the head** (x86 `reply_remove_refinesU`, the cut case). -/
theorem replyUnlinkSc_cutA {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat} {xr : Reply}
    (hks : σ.kheap N = some (.schedContext xs ns)) (hkr : σ.kheap R = some (.reply xr))
    (hrs : xr.replySc = none) {h : ObjRef} (hhd : xs.scReplies.head? = some h) (hne : h ≠ R) :
    replyUnlinkSc (Z := Unit) N R σ =
      ({((), repStA σ N xs ns (xs.scReplies.takeWhile fun r => decide (r ≠ R)))}, False) := by
  have hgr : getReply (Z := Unit) R σ = ({(xr, σ)}, False) := getSimpleKo_replyA hkr
  have hass : Fl4Spec.NonDet.assert (σ := State Unit) (xr.replySc = none) σ = ({((), σ)}, False) := by
    simp [Fl4Spec.NonDet.assert, hrs]
  unfold replyUnlinkSc
  rw [nd_bind_oneSc (scReplies_getA hks)]
  try beta_reduce
  rw [nd_bind_oneSc hgr]
  try beta_reduce
  rw [hhd, show the (some h) = h from rfl, if_neg hne, nd_bind_oneSc hass]
  exact updateSchedContext_eqA hks _

/-- **`reply_remove_tcb`'s SC update and `reply_sc := None`** (x86 `replyRemoveTcbSc`, its last two steps). -/
theorem cutRsc_eqA {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat} {xr : Reply}
    (hks : σ.kheap N = some (.schedContext xs ns)) (hkr : σ.kheap R = some (.reply xr)) :
    (updateSchedContext (Z := Unit) N (scRepliesUpdate (List.takeWhile fun r => decide (r ≠ R))) >>= fun _ =>
      setReplyObjRef (Z := Unit) replyScUpdate R none) σ =
      ({((), rscA (repStA σ N xs ns (xs.scReplies.takeWhile fun r => decide (r ≠ R))) R none)}, False) := by
  have hNR : R ≠ N := fun e => by rw [e, hks] at hkr; cases hkr
  rw [nd_bind_oneSc (updateSchedContext_eqA hks _)]
  exact setReplySc_rscA (σ := repStA σ N xs ns (xs.scReplies.takeWhile fun r => decide (r ≠ R)))
    (by rw [repStA_ne hNR]; exact hkr) none

end Spec

/-! ## FL4 against the spec -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `fixHdA` keeps `SchedSRA` (FL4 unchanged). -/
theorem SchedSRA.fixHdA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (N : Fl4SpecA64.ObjRef) (l : List Fl4SpecA64.ObjRef) :
    SchedSRA st Z m κ s (fixHdA σ N l) := by
  cases l with
  | nil => exact H
  | cons h t => exact H.rscA h (some N)

/-- **The SC-word step of `reply_pop`** (module docstring; x86 `reply_pop_refines`). -/
theorem reply_pop_scA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc v : U64} (hc : sc ∈ Z.C)
    {R : Fl4SpecA64.ObjRef} {xr : Fl4SpecA64.Reply} (hkr : σ.kheap R = some (.reply xr))
    (hrs : xr.replySc = some (scNameA m sc))
    (hhd : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scReplies.head? = some R)
    (hl : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scReplies.tail.head? = optRefS v)
    (htl : ∀ x n h, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scReplies.tail.head? = some h →
      ∃ xh, σ.kheap h = some (.reply xh)) :
    obj.Sc.set_reply st sc s v ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.replyUnlinkSc (Z := Unit) (scNameA m sc) R σ = ({((), popStA σ (scNameA m sc) x n R)}, False) ∧
      SchedSRA st Z m κ s' (popStA σ (scNameA m sc) x n R) ∧
      WritesIn st s s' (MWrA (st := st) Z m σ s) ∧ SSzA σ (popStA σ (scNameA m sc) x n R) ⦄ := by
  obtain ⟨x, n, hk, -⟩ := H.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_reply.spec s sc v) ?_
  rintro s' rfl
  refine ⟨x, n, hk, replyUnlinkSc_popA hk hkr hrs (hhd x n hk) (fun h e => htl x n h hk e), ?_⟩
  rw [popStA_def]
  obtain ⟨H2, F2⟩ := H.setReplyA hc hk v x.scReplies.tail (hl x n hk)
  exact ⟨(H2.fixHdA _ _).rscA R none, F2.wr,
    (F2.sz.trans fun p y k h => ⟨y, fixHdA_sc.1 h⟩).trans fun p y k h => ⟨y, rscA_sc.1 h⟩⟩

/-- **The SC-word step of `reply_remove_tcb` at the head** (module docstring; x86 `reply_remove_tcb_sc_refines`,
`CallRel.cut0`). -/
theorem reply_remove_tcb_scA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {R : Fl4SpecA64.ObjRef} {xr : Fl4SpecA64.Reply} (hkr : σ.kheap R = some (.reply xr))
    (hhd : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scReplies.head? = some R) :
    obj.Sc.set_reply st sc s 0#u64 ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      (Fl4SpecA64.updateSchedContext (Z := Unit) (scNameA m sc)
          (Fl4SpecA64.scRepliesUpdate (List.takeWhile fun r => decide (r ≠ R))) >>= fun _ =>
        Fl4SpecA64.setReplyObjRef (Z := Unit) Fl4SpecA64.replyScUpdate R none) σ =
        ({((), rscA (repStA σ (scNameA m sc) x n []) R none)}, False) ∧
      SchedSRA st Z m κ s' (rscA (repStA σ (scNameA m sc) x n []) R none) ∧
      WritesIn st s s' (MWrA (st := st) Z m σ s) ∧ SSzA σ (rscA (repStA σ (scNameA m sc) x n []) R none) ⦄ := by
  obtain ⟨x, n, hk, -⟩ := H.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_reply.spec s sc 0#u64) ?_
  rintro s' rfl
  have hE := cutRsc_eqA hk hkr
  rw [takeWhile_headRA (hhd x n hk)] at hE
  obtain ⟨H2, F2⟩ := H.setReplyA hc hk 0#u64 [] (by rw [optRefS_zero]; rfl)
  exact ⟨x, n, hk, hE, H2.rscA R none, F2.wr, F2.sz.trans fun p y k h => ⟨y, rscA_sc.1 h⟩⟩

/-- A spec reply list with the same head relates to the same FL4 SC. -/
theorem ScRelWA.same_reply {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (l : List Fl4SpecA64.ObjRef) (hl : l.head? = x.scReplies.head?) :
    ScRelWA st ii s sc { x with scReplies := l } n :=
  ⟨h.pl, h.period, h.consumed, h.tcb, hl.trans h.reply, h.ntfn, h.badge, h.yieldFrom, h.sporadic, h.spor, h.idle,
    h.max, fun h0 => ⟨(h.act h0).wf, (h.act h0).period, (h.act h0).consumed, (h.act h0).tcb,
      hl.trans (h.act h0).reply, (h.act h0).ntfn, (h.act h0).badge, (h.act h0).yieldFrom, (h.act h0).sporadic,
      (h.act h0).max, (h.act h0).refills⟩⟩

/-- **A spec reply list with the same head keeps `SchedSRA`, FL4 unchanged** (x86 `CallRel.cut`, its SC side). -/
theorem SchedSRA.cutA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (l : List Fl4SpecA64.ObjRef) (hl : l.head? = x.scReplies.head?) :
    SchedSRA st Z m κ s (repStA σ (scNameA m sc) x n l) ∧
      MFrA (st := st) Z m s s σ (repStA σ (scNameA m sc) x n l) := by
  obtain ⟨x0, n0, hk0, hx⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  refine ⟨H.scObjA hc hk (WritesIn.refl s _) (hx.same_reply l hl) rfl rfl rfl rfl rfl,
    WritesIn.refl s _, SKeepA.of_obj fun q o hq ho => ?_, SSzA.of_upd hk rfl⟩
  have hne : q ≠ scNameA m sc := fun e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  simp [repStA, updKSc, hne, hq]

/-- **`reply_remove` of a reply below its SC's head** (`reply_unlink_sc`, cut case): FL4 leaves the SC. -/
theorem reply_remove_cutA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {R : Fl4SpecA64.ObjRef} {xr : Fl4SpecA64.Reply} (hkr : σ.kheap R = some (.reply xr)) (hrs : xr.replySc = none)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    {h : Fl4SpecA64.ObjRef} (hhd : x.scReplies.head? = some h) (hne : h ≠ R) :
    Fl4SpecA64.replyUnlinkSc (Z := Unit) (scNameA m sc) R σ =
      ({((), repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R)))}, False) ∧
    SchedSRA st Z m κ s (repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R))) ∧
      MFrA (st := st) Z m s s σ (repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R))) :=
  ⟨replyUnlinkSc_cutA hk hkr hrs hhd hne,
    H.cutA hc hk _ ((takeWhile_headA hhd hne).trans hhd.symm)⟩

/-- **`reply_remove_tcb` of a reply below its SC's head**: FL4 leaves the SC; the spec cuts the list and clears the
reply's `reply_sc`. -/
theorem reply_remove_tcb_cutA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {R : Fl4SpecA64.ObjRef} {xr : Fl4SpecA64.Reply} (hkr : σ.kheap R = some (.reply xr))
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    {h : Fl4SpecA64.ObjRef} (hhd : x.scReplies.head? = some h) (hne : h ≠ R) :
    (Fl4SpecA64.updateSchedContext (Z := Unit) (scNameA m sc)
        (Fl4SpecA64.scRepliesUpdate (List.takeWhile fun r => decide (r ≠ R))) >>= fun _ =>
      Fl4SpecA64.setReplyObjRef (Z := Unit) Fl4SpecA64.replyScUpdate R none) σ =
      ({((), rscA (repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R))) R none)}, False) ∧
    SchedSRA st Z m κ s (rscA (repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R))) R none) ∧
      SSzA σ (rscA (repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ R))) R none) := by
  obtain ⟨H2, F2⟩ := H.cutA hc hk _ ((takeWhile_headA hhd hne).trans hhd.symm)
  exact ⟨cutRsc_eqA hk hkr, H2.rscA R none, F2.sz.trans fun p y k h => ⟨y, rscA_sc.1 h⟩⟩

end

end

end Fl4ProofsA64.P3.Sched
