/-
P4 (DESIGN.md §9), confidentiality **C4, finality of a cap** (the global read of `finalise_cap`, `cap_delete_one`, `rec_del`).

`isFinalCap' cap s` asks that exactly one slot of the whole system holds a cap sharing an object with `cap` (`getCap` over every slot). Two related runs agree on it
only if every slot holding such a cap is observed: **`FinalObs aag σ cap` is the named premise `[P]` for that** (the silc-label part of l4v's `silc_inv`, which FL4
dropped; not derivable from `PasRefined`: a client's cap to the subject's endpoint gives only the edge `(client, auth, server)`). Consequence, stated as a declared
limit: in the covered fragment the last cap to an object that other, unreadable labels also hold caps to cannot be deleted by either side.

`CapAt` / `mem_getCap`: `getCap (p, c)` returns the cap the object at `p` holds at `c`, a function of that object alone (`getCap_held_congr`); so two runs whose object `p` is
the same see the same cap there. `isFinalCap_agree`: under `FinalObs` in both runs and `ReadsEquiv`, `isFinalCap' cap s ↔ isFinalCap' cap t`.
-/
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.FrontEndExtraA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-- The cap the object `ko` holds at the index `c`. -/
def CapAt (ko : Option KernelObject) (c : CnodeIndex) (a : Cap) : Prop :=
  (∃ sz cs, ko = some (.cnode sz cs) ∧ wellFormedCnodeN sz cs ∧ cs c = some a) ∨ (∃ x, ko = some (.tcb x) ∧ tcbCnodeMap x c = some a)

theorem CapAt.uniq {ko : Option KernelObject} {c : CnodeIndex} {a b : Cap} (ha : CapAt ko c a) (hb : CapAt ko c b) : a = b := by
  rcases ha with ⟨sz, cs, e, -, h⟩ | ⟨x, e, h⟩ <;> rcases hb with ⟨sz', cs', e', -, h'⟩ | ⟨x', e', h'⟩ <;> rw [e] at e' <;>
    first | (cases e'; rw [h] at h'; exact Option.some.inj h') | (cases e'; done)

theorem getCap_cnodeI {σ : State Z} {o : ObjRef} {sz : Nat} {cs : CnodeContents} {l : List Bool} {c : Cap}
    (hk : σ.kheap o = some (.cnode sz cs)) (hw : wellFormedCnodeN sz cs) (hc : cs l = some c) :
    getCap (Z := Z) (o, l) σ = ({(c, σ)}, False) := by
  have ho : getObject (Z := Z) o σ = ({(.cnode sz cs, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap o) σ = _
    rw [hk]; rfl
  unfold getCap
  dsimp only
  rw [nd_bind_one ho]
  show (Fl4Spec.NonDet.assert (wellFormedCnodeN sz cs) >>= fun _ => (pure cs : SMonad Z _) >>= fun caps => Fl4Spec.NonDet.assertOpt (caps l)) σ = _
  rw [nd_bind_singleA (assert_trueA hw σ), nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (cs l) σ = _
  rw [hc]; rfl

theorem getCap_tcbI {σ : State Z} {o : ObjRef} {x : Tcb} {c : CnodeIndex} {a : Cap} (hk : σ.kheap o = some (.tcb x)) (hc : tcbCnodeMap x c = some a) :
    getCap (Z := Z) (o, c) σ = ({(a, σ)}, False) := by
  have ho : getObject (Z := Z) o σ = ({(.tcb x, σ)}, False) := by
    show Fl4Spec.NonDet.assertOpt (σ.kheap o) σ = _
    rw [hk]; rfl
  unfold getCap
  dsimp only
  rw [nd_bind_one ho]
  show ((pure (tcbCnodeMap x) : SMonad Z _) >>= fun caps => Fl4Spec.NonDet.assertOpt (caps c)) σ = _
  rw [nd_pure_bind']
  show Fl4Spec.NonDet.assertOpt (tcbCnodeMap x c) σ = _
  rw [hc]; rfl

theorem getCap_held {σ : State Z} {p : ObjRef} {c : CnodeIndex} {a : Cap} (h : CapAt (σ.kheap p) c a) :
    ((getCap (p, c) : SMonad Z Cap) σ) = ({(a, σ)}, False) := by
  rcases h with ⟨sz, cs, hk, hw, hc⟩ | ⟨x, hk, hc⟩
  · exact getCap_cnodeI hk hw hc
  · exact getCap_tcbI hk hc

theorem CapAt.of_mem {σ : State Z} {p : ObjRef} {c : CnodeIndex} {y : Cap × State Z}
    (h : y ∈ ((getCap (p, c) : SMonad Z Cap) σ).1) : CapAt (σ.kheap p) c y.1 ∧ y.2 = σ := by
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have hw : wellFormedCnodeN sz cn := hy2.1
    have hy2' : y2 = ((), σ) := hy2.2
    subst hy2'
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have : y3 = (cn, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : cn c with
    | none => simp [hc, NonDet.fail] at h3
    | some a =>
      simp [hc, NonDet.pure] at h3
      subst h3
      exact ⟨Or.inl ⟨sz, cn, hk, hw, hc⟩, rfl⟩
  | tcb t =>
    dsimp only at h1
    obtain ⟨y3, hy3, h3⟩ := bind_mem h1
    have : y3 = (tcbCnodeMap t, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : tcbCnodeMap t c with
    | none => simp [hc, NonDet.fail] at h3
    | some a =>
      simp [hc, NonDet.pure] at h3
      subst h3
      exact ⟨Or.inr ⟨t, hk, hc⟩, rfl⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- `getCap` returns exactly the cap the object holds. -/
theorem getCap_singleton_iff {σ : State Z} {p : ObjRef} {c : CnodeIndex} {a : Cap} :
    ((getCap (p, c) : SMonad Z Cap) σ).1 = {(a, σ)} ↔ CapAt (σ.kheap p) c a := by
  constructor
  · intro h
    have hm : (a, σ) ∈ ((getCap (p, c) : SMonad Z Cap) σ).1 := by rw [h]; exact Set.mem_singleton _
    exact (CapAt.of_mem hm).1
  · intro h
    exact congrArg Prod.fst (getCap_held h)

/-- **`[P] FinalObs`**: every cap sharing an object with `cap` is held in an observed slot. -/
def FinalObs (aag : PASA L) (σ : State Z) (cap : Cap) : Prop :=
  ∀ q cap', ((getCap q : SMonad Z Cap) σ).1 = {(cap', σ)} → genObjRefs cap ∩ genObjRefs cap' ≠ ∅ → aag.canRead q.1

/-- **Finality agrees in two related runs under `FinalObs`.** -/
theorem isFinalCap_agree {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (cap : Cap)
    (hs : FinalObs aag s cap) (ht : FinalObs aag t cap) : isFinalCap' cap s ↔ isFinalCap' cap t := by
  have hset : {cref | ∃ cap', ((getCap cref : SMonad Z Cap) s).1 = {(cap', s)} ∧ genObjRefs cap ∩ genObjRefs cap' ≠ ∅} =
      {cref | ∃ cap', ((getCap cref : SMonad Z Cap) t).1 = {(cap', t)} ∧ genObjRefs cap ∩ genObjRefs cap' ≠ ∅} := by
    ext ⟨p, c⟩
    constructor
    · rintro ⟨cap', h1, h2⟩
      have e := kheap_eq_of_obs hI hA (Or.inl (hs (p, c) cap' h1 h2) : aag.canRead p ∨ aag.canAffect l p)
      refine ⟨cap', ?_, h2⟩
      rw [getCap_singleton_iff] at h1 ⊢
      rw [← e]; exact h1
    · rintro ⟨cap', h1, h2⟩
      have e := kheap_eq_of_obs hI hA (Or.inl (ht (p, c) cap' h1 h2) : aag.canRead p ∨ aag.canAffect l p)
      refine ⟨cap', ?_, h2⟩
      rw [getCap_singleton_iff] at h1 ⊢
      rw [e]; exact h1
  unfold isFinalCap'
  rw [hset]

end

end Fl4ProofsA64.P4
