/-
P4 (DESIGN.md §9), confidentiality **C4, `invoke_cnode` for Insert, Move and Rotate** (l4v `invoke_cnode_reads_respects`, the cases without a long-running operation).

`insertCall` is `capInsert` (`capInsert_rr`), `moveCall` is `capMove` (`capMove_rr`), `rotateCall` is `capSwap` (slots 1 and 3 equal) or two `capMove`s; all inside `withoutPreemption`, so the whole is a lifted computation with one
outcome shape. The slots are the subject's own CNode slots (`hown`, from the decode: `lookupSlotForCnodeOp` of an owned root), so they are observed and of one label. Delete and Revoke (`ConfInvRecDel`,
`ConfInvRevoke`) and the badged-send cancel (a scheduler loop) are not in this module. No premise beyond `hown`; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvCapInsert

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The invocations of this module and the ownership of their slots. -/
def SimpleCn (aag : PASA L) : CnodeInvocation → Prop
  | .insertCall _ src dest => aag.objAbs src.1 = aag.subject ∧ aag.objAbs dest.1 = aag.subject
  | .moveCall _ src dest => aag.objAbs src.1 = aag.subject ∧ aag.objAbs dest.1 = aag.subject
  | .rotateCall _ _ s1 s2 s3 => aag.objAbs s1.1 = aag.subject ∧ aag.objAbs s2.1 = aag.subject ∧ aag.objAbs s3.1 = aag.subject
  | _ => False

theorem liftE_pair {ε α : Type} {σ : State DetExt} {m : SMonad DetExt α} {x : Except ε α × State DetExt}
    (h : x ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) σ).1) : ∃ a s', x = (Except.ok a, s') ∧ (a, s') ∈ (m σ).1 := by
  obtain ⟨a, s', h', e⟩ := liftE_mem h
  exact ⟨a, s', e, h'⟩

/-- **Insert, Move and Rotate respect the equivalence.** -/
theorem invokeCnodeSimple_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {i : CnodeInvocation}
    (cs : CdtLab aag s) (ct : CdtLab aag t) (hi : SimpleCn aag i) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((invokeCnode i : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeCnode i : PMonad DetExt Unit) t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  cases i with
  | insertCall cap src dest =>
    obtain ⟨hs, hd⟩ := hi
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ex, h1⟩ := liftE_pair hx
    obtain ⟨b, t', ey, g1⟩ := liftE_pair hy
    subst ex ey
    exact ⟨rfl, capInsert_rrD aag l hI hA (canRead_of_owned hs) (canRead_of_owned hd) (hs.trans hd.symm)
      (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) h1 g1⟩
  | moveCall cap src dest =>
    obtain ⟨hs, hd⟩ := hi
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ex, h1⟩ := liftE_pair hx
    obtain ⟨b, t', ey, g1⟩ := liftE_pair hy
    subst ex ey
    exact ⟨rfl, capMove_rr aag l hI hA (canRead_of_owned hs) (canRead_of_owned hd) (hs.trans hd.symm)
      (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) h1 g1⟩
  | rotateCall cap1 cap2 slot1 slot2 slot3 =>
    obtain ⟨h1o, h2o, h3o⟩ := hi
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ex, h1⟩ := liftE_pair hx
    obtain ⟨b, t', ey, g1⟩ := liftE_pair hy
    subst ex ey
    refine ⟨rfl, ?_⟩
    by_cases h13 : slot1 = slot3
    · rw [if_pos h13] at h1 g1
      exact capSwap_rr aag l hI hA (canRead_of_owned h1o) (canRead_of_owned h2o) (h1o.trans h2o.symm)
        (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) h1 g1
    · rw [if_neg h13] at h1 g1
      obtain ⟨⟨u1, s1⟩, w1, v1⟩ := bind_mem h1
      obtain ⟨⟨u1', t1⟩, w1', v1'⟩ := bind_mem g1
      obtain ⟨I1, A1⟩ := capMove_rr aag l hI hA (canRead_of_owned h2o) (canRead_of_owned h3o) (h2o.trans h3o.symm)
        (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) w1 w1'
      have c1 := capMove_cdtLab cs (h2o.trans h3o.symm) w1
      have c1' := capMove_cdtLab ct (h2o.trans h3o.symm) w1'
      exact capMove_rr aag l I1 A1 (canRead_of_owned h1o) (canRead_of_owned h2o) (h1o.trans h2o.symm)
        (c1.parent _) (c1.parent _) (c1'.parent _) (c1'.parent _) v1 v1'
  | revokeCall _ => exact absurd hi (by simp [SimpleCn])
  | deleteCall _ => exact absurd hi (by simp [SimpleCn])
  | cancelBadgedSendsCall _ => exact absurd hi (by simp [SimpleCn])

end

end Fl4ProofsA64.P4
