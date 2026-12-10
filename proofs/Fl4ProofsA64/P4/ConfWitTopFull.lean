/-
P4 (DESIGN.md §9), confidentiality **C4 closed witness of `performInvocation_rr2`** (`ConfInvTopFull`): no free hook.

Policy `wAag gD ExL.lo` (`PolicyWfNI`). Context: `rdCtx_rdK` and `ffCtx_rdK` on the **same** `K = RdK ∘ trunc` (`FfCtx` holds here because `RdK` allows only null caps and Zombies: its three clauses are
vacuous). The arm: `threadControlCaps 1 slot` with every install absent, on the pair `emb (qS nIdle)` / `emb (qS nAct)` of `ConfWitTcbPerf` (differing at the hidden notification `0`), through the
**assembled** `performInvocation_rr2` (`W := False`, so no uncovered arm is used). Declared limit: `RdK` states hold no live caps, so the endpoint / notification / reply arms of `FfArm` are vacuous here; the
non-vacuous endpoint witness is `ConfWitFfArm.ffCtx_vS` (a different `K`).
-/
import Fl4ProofsA64.P4.ConfInvTopFull
import Fl4ProofsA64.P4.ConfWitTcbPerf
import Fl4ProofsA64.P4.ConfWitFfArm

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- `FfCtx` on the narrow `RdK` states: no endpoint / notification / reply cap is live, so each clause is vacuous. -/
theorem ffCtx_rdK : FfCtx (wAag gD ExL.lo) (fun σ => RdK (wAag gD ExL.lo) (trunc σ)) where
  ep σ hk q r b g h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n, e⟩, _⟩ <;> cases e
  ntfn σ hk q n b rs h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n', e⟩, _⟩ <;> cases e
  reply σ hk q r rs h _ := by rcases hk.1 q _ h with e | ⟨⟨p, b', n', e⟩, _⟩ <;> cases e

/-- **`performInvocation_rr2` on a real two-run pair**, with `rdCtx_rdK` and `ffCtx_rdK` and no uncovered arm. -/
theorem perf_full_wit (block call canDonate : Bool) (slot : CslotPtr) (hslot : (wAag gD ExL.lo).canRead slot.1) :
    ∃ s t : State DetExt, s ≠ t ∧ ReadsEquiv (wAag gD ExL.lo) s t ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s t ∧
      PasRefined (wAag gD ExL.lo) s ∧ PasRefined (wAag gD ExL.lo) t ∧ RdK (wAag gD ExL.lo) (trunc s) ∧ RdK (wAag gD ExL.lo) (trunc t) ∧
      ∃ x ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlCaps 1 slot none none none none none)) : PMonad DetExt (List Data)) s).1,
      ∃ y ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlCaps 1 slot none none none none none)) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧
        PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, hne⟩ := qS_pair
  have ps := pasRefined_emb.2 (qS_refined (Or.inl rfl) : PasRefined (wAag gD ExL.lo) (qS nIdle))
  have pt := pasRefined_emb.2 (qS_refined (Or.inr rfl) : PasRefined (wAag gD ExL.lo) (qS nAct))
  have c0 : CapsSrc (wAag gD ExL.lo) 1 none := fun _ _ h => nomatch h
  have cf : CapsFrameSrc (wAag gD ExL.lo) 1 none := fun _ _ h => nomatch h
  have hok : TcbOkF (wAag gD ExL.lo) (.threadControlCaps 1 slot none none none none none) :=
    ⟨by simp [wAag], gD_canRead (by decide), hslot, c0, c0, c0, c0, cf⟩
  have key := performInvocation_rr2 (wAag gD ExL.lo) ExL.lo (rdCtx_rdK ExL.lo) ffCtx_rdK (fun _ _ => False) block call canDonate
    (fun _ _ s t _ _ hs => hs.elim) (.invokeTCB (.threadControlCaps 1 slot none none none none none))
    (emb (qS nIdle)) (emb (qS nAct)) hR.emb hA.emb ⟨hok, capsPre_none _ _ _ _⟩ ⟨hok, capsPre_none _ _ _ _⟩
    _ (caps_none_run block call canDonate slot _) _ (caps_none_run block call canDonate slot _)
  exact ⟨emb (qS nIdle), emb (qS nAct), fun h => hne (emb_injective h), hR.emb, hA.emb, ps, pt,
    by rw [trunc_emb]; exact qS_rdK (Or.inl rfl), by rw [trunc_emb]; exact qS_rdK (Or.inr rfl),
    _, caps_none_run block call canDonate slot _, _, caps_none_run block call canDonate slot _,
    key.1, key.2.1, key.2.2, ps, pt, fun h => hne (emb_injective h)⟩

end

end Fl4ProofsA64.P4
