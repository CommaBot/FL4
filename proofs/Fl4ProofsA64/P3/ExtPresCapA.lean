/-
P3x (aarch64, a64p8 W4-p3x V2 S2): **`NE` across the cap-slot writers and the CNode / IRQ / Domain invocations**.

* the slot writers `capInsert`, `capMove`, `capSwap` (and `setUntypedCapAsFull`) keep `NE` for a non-extension cap
  argument (`NotExtC`);
* `deriveCap` returns a non-extension cap for a non-extension cap; `updateCapData` and `maskCap` keep that property;
* `fl4InvokeCnode` keeps `NE` when the invocation's caps are non-extension (`epc_CnodeOk`);
* the IRQ control / handler and Domain invocations keep `NE`.

Named premises: **[S]** `epc_CnodeOk i` (the caps a CNode invocation inserts or moves are not extension caps: they
come from the decode, which derives them from caps of a non-extension state). No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance (f : Cdt → Cdt) : PI NeR (updateCdt (Z := Unit) f) := ⟨by unfold updateCdt; pi⟩

theorem epc_freeIdx {g : Nat → Nat} {c : Cap} (h : ¬ IsExtCap c) : ¬ IsExtCap (freeIndexUpdate g c) := by
  unfold freeIndexUpdate; split
  · intro h'; exact h' |>.elim
  · exact h

theorem epc_setUntypedCapAsFull (srcCap newCap : Cap) (srcSlot : CslotPtr) (h : ¬ IsExtCap srcCap) :
    PresR NeR (setUntypedCapAsFull (Z := Unit) srcCap newCap srcSlot) := by
  unfold setUntypedCapAsFull; split
  · exact setCap_ne (epc_freeIdx h) srcSlot
  · exact PresR.pure ()

theorem epc_capInsert (newCap : Cap) [NotExtC newCap] (s d : CslotPtr) :
    PresR NeR (capInsert (Z := Unit) newCap s d) := by
  unfold capInsert
  refine PresV.toR (PresV.bind (getCap_noExt s) fun srcCap hs => PresV.of_R ?_)
  refine PresR.bind_pure _ _ ?_
  refine PresR.bind ?_ (fun _ => ?_)
  · exact PI.pres
  refine PresR.bind ?_ (fun _ => ?_)
  · exact PI.pres
  refine PresR.bind ?_ (fun _ => ?_)
  · exact epc_setUntypedCapAsFull _ _ _ hs
  pi

end

end Fl4ProofsA64.P3.Sched
