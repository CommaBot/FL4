/-
P3 (aarch64, A64-P3-MCS gen 12): **l4v `bind_sc_reply` against FL4's `sc.REPLY := r`** on `SchedSRA` (ruling 02:39Z
gen-12 item 1; x86 `P3/ScCallPushRef`'s `push_donate_refines`, its `bind_sc_reply` part, ported).

* `unlHdA` / **`bindStA`** / **`bindScReply_eqA`**: l4v `bind_sc_reply N R` of an SC whose head reply (if any) and `R`
  are reply objects has the single outcome `bindStA` (the head's `reply_sc := None`, `sc_replies := R # _`, `R`'s
  `reply_sc := Some N`).
* **`bind_sc_replyA`** (the SC half of `reply_push`'s `bind_sc_reply`): FL4 `obj.Sc.set_reply sc r` (`r ≠ 0`) against
  l4v `bind_sc_reply (scNameA m sc) (specPtr r)`: single outcome `bindStA`, `SchedSRA` after, FL4 writing in `MWrA`,
  the SC objects keeping their sizes (`SSzA`). The spec's reply objects change (`reply_sc`), so the spec frame is not
  `SKeepA` (IPC's reply relation owns them); FL4 writes the SC's `REPLY` word only.

No named premise. Hypotheses: `hc` (`sc ∈ Z.C`), `hr0` (`r ≠ 0`: the reply pushed), `hkr` / `hhd` (the spec reply
objects: `R` and the stack's head are replies; IPC's reply relation supplies them).
-/
import Fl4ProofsA64.P3.ScReplyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## `bind_sc_reply` -/

section Spec
open Fl4SpecA64

/-- The head reply's unlinking of `bind_sc_reply` (`reply_sc := none` at the stack's head, if any). -/
def unlHdA (σ : State Unit) : List ObjRef → State Unit
  | [] => σ
  | h :: _ => rscA σ h none

/-- **The spec state after `bind_sc_reply N R`** (module docstring). -/
def bindStA (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) (R : ObjRef) : State Unit :=
  rscA (repStA (unlHdA σ xs.scReplies) N xs ns (R :: xs.scReplies)) R (some N)

theorem bindStA_def (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) (R : ObjRef) :
    bindStA σ N xs ns R = rscA (repStA (unlHdA σ xs.scReplies) N xs ns (R :: xs.scReplies)) R (some N) := rfl

theorem unlHdA_cons (σ : State Unit) (h : ObjRef) (t : List ObjRef) : unlHdA σ (h :: t) = rscA σ h none := rfl

/-- **l4v `bind_sc_reply N R`** (module docstring). -/
theorem bindScReply_eqA {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat} {xr : Reply}
    (hks : σ.kheap N = some (.schedContext xs ns)) (hkr : σ.kheap R = some (.reply xr))
    (hhd : ∀ h, xs.scReplies.head? = some h → ∃ xh, σ.kheap h = some (.reply xh)) :
    bindScReply (Z := Unit) N R σ = ({((), bindStA σ N xs ns R)}, False) := by
  have hNR : N ≠ R := fun e => by rw [e, hkr] at hks; cases hks
  have hg : Fl4Spec.NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) N) σ =
      ({(xs.scReplies, σ)}, False) := by
    unfold Fl4Spec.NonDet.liftM
    exact nd_bind_oneSc (getSchedContext_eqA hks) _
  have fin : ∀ σ1 : State Unit, σ1.kheap N = some (.schedContext xs ns) →
      (∃ xr1, σ1.kheap R = some (.reply xr1)) →
      (setScObjRef (Z := Unit) scRepliesUpdate N (R :: xs.scReplies) >>= fun _ =>
        setReplyObjRef (Z := Unit) replyScUpdate R (some N)) σ1 =
      ({((), rscA (repStA σ1 N xs ns (R :: xs.scReplies)) R (some N))}, False) := by
    rintro σ1 hk1 ⟨xr1, hkr1⟩
    rw [nd_bind_oneSc (setScReplies_eqA hk1 _)]
    have hkr2 : (repStA σ1 N xs ns (R :: xs.scReplies)).kheap R = some (.reply xr1) := by
      unfold repStA; rw [updKSc_kheap, Function.update_of_ne (Ne.symm hNR)]; exact hkr1
    rw [setReplySc_eqA hkr2, rscA_of hkr2]
  unfold bindScReply bindStA
  rw [nd_bind_oneSc hg]
  try beta_reduce
  cases hL : xs.scReplies with
  | nil =>
    rw [hL] at fin
    exact fin σ hks ⟨xr, hkr⟩
  | cons h t =>
    rw [hL] at fin
    obtain ⟨xh, hkh⟩ := hhd h (by rw [hL]; rfl)
    have hhN : h ≠ N := fun e => by rw [e, hks] at hkh; cases hkh
    refine (nd_bind_oneSc (setReplySc_eqA hkh none) _).trans ?_
    rw [← rscA_of hkh none]
    refine fin _ (by rw [rscA_ne _ (Ne.symm hhN)]; exact hks) ?_
    by_cases e : R = h
    · subst e; rw [rscA_of hkh]; exact ⟨_, by rw [updKSc_kheap, Function.update_self]⟩
    · exact ⟨xr, by rw [rscA_ne _ e]; exact hkr⟩

theorem unlHdA_sc {σ : State Unit} {l : List ObjRef} {q : ObjRef} {y : SchedContext} {n : Nat} :
    (unlHdA σ l).kheap q = some (.schedContext y n) ↔ σ.kheap q = some (.schedContext y n) := by
  cases l with
  | nil => exact Iff.rfl
  | cons h t => exact rscA_sc

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The SC half of `bind_sc_reply`** (module docstring). -/
theorem bind_sc_replyA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc r : U64} (hc : sc ∈ Z.C) (hr0 : r ≠ 0#u64)
    {xr : Fl4SpecA64.Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hhd : ∀ x n h, σ.kheap (scNameA m sc) = some (.schedContext x n) → x.scReplies.head? = some h →
      ∃ xh, σ.kheap h = some (.reply xh)) :
    obj.Sc.set_reply st sc s r ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.bindScReply (Z := Unit) (scNameA m sc) (specPtr r) σ =
        ({((), bindStA σ (scNameA m sc) x n (specPtr r))}, False) ∧
      SchedSRA st Z m κ s' (bindStA σ (scNameA m sc) x n (specPtr r)) ∧
      WritesIn st s s' (MWrA (st := st) Z m σ s) ∧ SSzA σ (bindStA σ (scNameA m sc) x n (specPtr r)) ⦄ := by
  obtain ⟨x, n, hk, -⟩ := H.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_reply.spec s sc r) ?_
  rintro s' rfl
  have hB := bindScReply_eqA hk hkr (fun h e => hhd x n h hk e)
  refine ⟨x, n, hk, ?_⟩
  rw [bindStA_def] at hB ⊢
  have H1 : ∀ l, SchedSRA st Z m κ s (unlHdA σ l) := fun l => by
    cases l with
    | nil => exact H
    | cons h t => rw [unlHdA_cons]; exact H.rscA h none
  have hk1 : (unlHdA σ x.scReplies).kheap (scNameA m sc) = some (.schedContext x n) := unlHdA_sc.2 hk
  obtain ⟨H2, F2⟩ := (H1 x.scReplies).setReplyA hc hk1 r (specPtr r :: x.scReplies)
    (by rw [optRefS_ne hr0]; rfl)
  have hz1 : SSzA σ (unlHdA σ x.scReplies) := fun p y k h => ⟨y, unlHdA_sc.1 h⟩
  exact ⟨hB,
    H2.rscA (specPtr r) (some (scNameA m sc)),
    F2.wr.mono fun b hb => mwr_back rfl rfl hz1 rfl hb,
    (hz1.trans F2.sz).trans fun p y k h => ⟨y, rscA_sc.1 h⟩⟩

end

end

end Fl4ProofsA64.P3.Sched
