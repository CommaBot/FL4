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

theorem epc_capMove (newCap : Cap) [NotExtC newCap] (s d : CslotPtr) :
    PresR NeR (capMove (Z := Unit) newCap s d) := by
  unfold capMove; pi

theorem epc_capSwap (c1 c2 : Cap) [NotExtC c1] [NotExtC c2] (s1 s2 : CslotPtr) :
    PresR NeR (capSwap (Z := Unit) c1 s1 c2 s2) := by
  unfold capSwap; pi

instance (s : CslotPtr) : PIE NeR (ensureNoChildren (Z := Unit) s) := ⟨by unfold ensureNoChildren; pie⟩

theorem HE.toPres {ε α : Type} {Q : α → Prop} {m : NonDetE (State Unit) ε α} (h : HE Q m) : PresE NeR m :=
  fun σ x hx hN => (h σ hN x hx).1

/-! ## Cap transformers keep "no extension cap" -/

theorem epc_deriveCap (slot : CslotPtr) (cap : Cap) (h : ¬ IsExtCap cap) :
    HE (fun c => ¬ IsExtCap c) (deriveCap (Z := Unit) slot cap) := by
  cases cap with
  | archObjectCap c =>
    unfold deriveCap archDeriveCap
    cases c <;> first | refine HE.throw _ | (refine HE.pure ?_; simp [IsExtCap]; done) | (exfalso; apply h; simp [IsExtCap])
  | untypedCap a b c d =>
    unfold deriveCap
    exact HE.bind (HE.of_pres (PIE.pres : PresE NeR (ensureNoChildren (Z := Unit) slot))) fun _ _ => HE.pure h
  | _ => unfold deriveCap; exact HE.pure h

/-! ## `fl4InvokeCnode` -/

/-- **[S]** the caps a CNode invocation inserts, moves or swaps are not extension caps. -/
def epc_CnodeOk : CnodeInvocation → Prop
  | .insertCall c _ _ => ¬ IsExtCap c
  | .moveCall c _ _ => ¬ IsExtCap c
  | .rotateCall c1 c2 _ _ _ => ¬ IsExtCap c1 ∧ ¬ IsExtCap c2
  | _ => True

theorem epc_fl4InvokeCnode (i : CnodeInvocation) (h : epc_CnodeOk i) : PresE NeR (fl4InvokeCnode (Z := Unit) i) := by
  cases i with
  | revokeCall s => exact fl4CapRevoke_ne s
  | deleteCall s => exact (fl4CapDelete_he s).toPres
  | insertCall c s d =>
    haveI : NotExtC c := ⟨h⟩
    exact PresE.lift (epc_capInsert c s d)
  | moveCall c s d =>
    haveI : NotExtC c := ⟨h⟩
    exact PresE.lift (epc_capMove c s d)
  | rotateCall c1 c2 s1 s2 s3 =>
    haveI : NotExtC c1 := ⟨h.1⟩
    haveI : NotExtC c2 := ⟨h.2⟩
    show PresE NeR (invokeCnode (.rotateCall c1 c2 s1 s2 s3))
    unfold invokeCnode withoutPreemption
    refine PresE.lift ?_
    split
    · exact epc_capSwap c1 c2 s1 s2
    · refine PresR.bind (epc_capMove c2 s2 s3) (fun _ => epc_capMove c1 s1 s2)
  | cancelBadgedSendsCall c =>
    show PresE NeR (invokeCnode (.cancelBadgedSendsCall c))
    unfold invokeCnode
    cases c <;> first | exact PresE.lift (PresR.fail) | skip
    unfold withoutPreemption cancelBadgedSends
    pie

/-! ## IRQ and Domain invocations -/

instance : NotExtC (.irqHandlerCap irq) := ⟨fun h => h⟩
instance : NotExtC (.archObjectCap (.sgiSignalCap irq tg)) := ⟨fun h => h⟩
instance (d : Domain) : TcbNeFn (fun tcb : Tcb => { tcb with tcbDomain := d }) :=
  ⟨fun _ h => tcb_ok_keep h ⟨rfl, rfl, rfl⟩ rfl⟩

end

end Fl4ProofsA64.P3.Sched
