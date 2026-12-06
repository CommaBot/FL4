/-
P3 (AArch64): the concrete isolated IRQ-node deletion frame at the
related abstract slot. Both handler Set and Clear read this slot after
Restart. Full IRQHandler finalisation uses the same delete-one body.

[J] The concrete deletion inputs and Restart successor are the
existing P1 DelIn and DelR. An insertion source is off the IRQ node,
as obtained from the actual extra-cap slot's P1 SlotCov.
[J] The linked notification finaliser supplies the joint entry at its
actual cancellation successor. The Set insertion continues from the
joint and P1 facts of the actual deletion successor.
-/
import Fl4ProofsA64.P3.IrqInvokeGhostA
import Fl4ProofsA64.P3.IrqFinalCoverageA
import Fl4ProofsA64.P1.MdbIrqC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Join the concrete P1 frame with a refinement of the same delete-one
run. The empty destination and surviving source are available at the
successor that Set passes to insertion. -/
theorem irqDeleteOne_entryFrameA {H : Heap} {Cs OS Vc Ub Pt Ac : Set U64} {ia ie : Nat}
    {K : capability.Cap → Prop} {Ty : S → Prop} {s0 s : S} {a : A}
    {th : TypedHeapA} {σ : State Unit} {irq : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (irqRel : IrqRelA (L.mem s) (L.ksb s) σ) (place : PlaceA th (L.ksb s))
    (hi : irq.val < 5376) {Post : S × A → Prop}
    (refinement : let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.delete_one st ar s a (cslotAddrA sl) ⦃ Post ⦄) :
    let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
    cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
      Post r ∧ (SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1) ∧
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.1 ∧
      VcCap st Vc OS r.1 ∧ capAtA (L.mem r.1) (cslotAddrA sl) = .Null ∧
      ∀ y ∈ OS, ¬ IslN (L.ksb s) y → capA st r.1 y = capA st s y ⦄ := by
  obtain ⟨_, he, _⟩ := irqSlot_relatedA (st := st) irqRel place hi
  dsimp only at refinement ⊢
  rw [he, R.jv.ksb] at refinement ⊢
  exact WP.spec_and refinement (cdt.delete_one.irqLK I R a hi)

/-- An empty selected node keeps the incoming relation and therefore the
original derivation ghost. This also gives exact equality of the machine
state on both sides. -/
theorem irqDeleteOne_nullEntryA {s : S} {a : A} {σ : State Unit} {th : TypedHeapA}
    {sl : CslotPtr} (rel : StateRelA th (L.mem s) σ) (hsl : AbsSlotA th sl)
    (hc : capAtA (L.mem s) (cslotAddrA sl) = .Null) :
    cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
      r = (s, a) ∧ ((), σ) ∈ (capDeleteOne (Z := Unit) sl σ).1 ⦄ := by
  obtain ⟨run, post⟩ := irqDeleteNullA (ar := ar) (a := a) rel hsl hc
  rw [run, WP.spec_ok]
  exact ⟨rfl, post⟩

open Classical in
/-- A non-final notification has an identity finaliser. A final one
uses the joint entry at the successor of unbind and signal cancellation,
including its actual queue ghosts. Emptying the slot preserves the
architecture state returned by that finaliser. -/
theorem irqDeleteNotification_entryA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : McState} {sl : CslotPtr}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (cov : SlotHeapCovA Z.th σ) (deviceFrames : DevFrDisjA st H OS s σ)
    (tree : TreeA st OS Z.G.chains Z.G.par s)
    (ranges : RngOneA64 st Z.G.chains s) (kind : KindA st OS s)
    (slots : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (nullOutside : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (ht : AbsSlotA Z.th sl) {p b : U64} {send recv : Bool} (ntfn : H p = some .ntfn)
    (cap : capAtA (L.mem s) (cslotAddrA sl) = .Notification p b send recv)
    (finalize : isFinalCap' (absCapA (.Notification p b send recv)) σ →
      objects.finalise_cap_object st ar s a (.Notification p b send recv) true ⦃ r =>
        r.2.2 = a ∧ ∃ σ1 Q R Ac1,
          ((), σ1) ∈ (fastFinalise (Z := Unit) (absCapA (.Notification p b send recv)) true σ).1 ∧
          JEntA (L := L) AR {Z with Q := Q, R := R} H OS U Ac1 Pp Tb Lv ia ie r.2.1 a σ1 m ∧
          TreeA st OS Z.G.chains Z.G.par r.2.1 ∧ RngOneA64 st Z.G.chains r.2.1 ∧ KindA st OS r.2.1 ∧
          (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st r.2.1 y = .Null) ∧
          capAtA (L.mem r.2.1) (cslotAddrA sl) ≠ .Null ⦄) :
    cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
      r.2 = a ∧ ∃ σ2 Q R,
        ((), σ2) ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧
        JAtZAX (L := L) AR {Z with Q := Q, R := R, G := remGA Z.G (cslotAddrA sl)} r.1 a σ2 m ∧
        TreeA st OS (remGA Z.G (cslotAddrA sl)).chains (remGA Z.G (cslotAddrA sl)).par r.1 ∧
        RngOneA64 st (remGA Z.G (cslotAddrA sl)).chains r.1 ∧ KindA st OS r.1 ⦄ := by
  let c := capability.Cap.Notification p b send recv
  let fin := decide (isFinalCap' (absCapA c) σ)
  let Mid := fun s1 (a1 : A) σ1 => a1 = a ∧ ∃ Q R Ac1,
    JEntA (L := L) AR {Z with Q := Q, R := R} H OS U Ac1 Pp Tb Lv ia ie s1 a σ1 m ∧
    TreeA st OS Z.G.chains Z.G.par s1 ∧ RngOneA64 st Z.G.chains s1 ∧ KindA st OS s1 ∧
    (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
    capAtA (L.mem s1) (cslotAddrA sl) ≠ .Null
  have hfin := ntfnFinality_of_slotHeapA cov E.j.1.st E.j.1.place tree.lk ranges kind E.sys.ent.os.nz
    slots nullOutside E.sys.sysl.sys.fr E.sys.ent.heap ht ntfn cap deviceFrames
  have hf : objects.finalise_cap_object st ar s a c fin ⦃ r =>
      ∃ σ1, ((), σ1) ∈ (fastFinalise (Z := Unit) (absCapA c) fin σ).1 ∧ Mid r.2.1 r.2.2 σ1 ⦄ := by
    by_cases h : isFinalCap' (absCapA c) σ
    · have eq : fin = true := decide_eq_true h
      rw [eq]
      refine WP.spec_mono (finalize h) ?_
      rintro r ⟨har, σ1, Q, R, Ac1, outcome, rest⟩
      exact ⟨σ1, outcome, har, Q, R, Ac1, rest⟩
    · have eq : fin = false := decide_eq_false h
      rw [eq]
      simp only [c, objects.finalise_cap_object, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨σ, rfl, rfl, Z.Q, Z.R, Ac, E, tree, ranges, kind, nullOutside,
        by rw [cap]; simp⟩
  have main := irqDeleteNotificationA E.j.1.st ht cap hfin (M := Mid)
    (R := fun s2 (a2 : A) σ2 => a2 = a ∧ ∃ Q R,
      JAtZAX (L := L) AR {Z with Q := Q, R := R, G := remGA Z.G (cslotAddrA sl)} s2 a σ2 m ∧
      TreeA st OS (remGA Z.G (cslotAddrA sl)).chains (remGA Z.G (cslotAddrA sl)).par s2 ∧
      RngOneA64 st (remGA Z.G (cslotAddrA sl)).chains s2 ∧ KindA st OS s2) hf ?_
  · refine WP.spec_mono main ?_
    rintro r ⟨σ2, step, har, Q, R, post⟩
    exact ⟨har, σ2, Q, R, step, post⟩
  · rintro s1 _ σ1 ⟨rfl, Q, R, Ac1, E1, tree1, ranges1, kind1, outside1, live1⟩
    refine WP.spec_mono (empty_slot_jA E1 tree1 ranges1 kind1 slots outside1 ht live1) ?_
    rintro r ⟨har, σ2, outcome, post⟩
    exact ⟨σ2, outcome, har, Q, R, post⟩

set_option maxHeartbeats 800000 in
/-- Clear returns the joint delete post and the concrete entry frame
from that same successor. -/
theorem invokeIrqClear_entryFrameA {H : Heap} {Cs OS Vc Ub Pt Ac : Set U64} {ia ie : Nat}
    {K : capability.Cap → Prop} {Ty : S → Prop} {s0 s : S} {a : A}
    {th : TypedHeapA} {σ : State Unit} {irq : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (irqRel : IrqRelA (L.mem s) (L.ksb s) σ) (place : PlaceA th (L.ksb s))
    (hi : irq.val < 5376) {Post : S → A → State Unit → Prop}
    (del : let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
        ∃ σ', ((), σ') ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧ Post r.1 r.2 σ' ⦄) :
    (do let q ← interrupt.irq_slot st s irq
        cdt.delete_one st ar s a q) ⦃ r =>
      ∃ σ', ((), σ') ∈ (invokeIrqHandler (Z := Unit) (.clearIRQHandler (BitVec.ofNat 13 irq.val)) σ).1 ∧
        Post r.1 r.2 σ' ∧ SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  refine invokeIrqClear_refinesA irqRel place hi
    (R := fun s1 a1 σ1 => Post s1 a1 σ1 ∧ SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1) ?_
  refine WP.spec_mono (irqDeleteOne_entryFrameA I R irqRel place hi del) ?_
  rintro r ⟨⟨σ', step, joint⟩, concrete, _⟩
  exact ⟨σ', step, joint, concrete⟩

/-- Set inserts into the slot that the preceding delete cleared and
uses the source cap preserved off the IRQ node. The insertion
continuation receives the same concrete and abstract delete successor. -/
theorem invokeIrqSet_entryFrameA {H : Heap} {Cs OS Vc Ub Pt Ac : Set U64} {ia ie : Nat}
    {K : capability.Cap → Prop} {Ty : S → Prop} {s0 s : S} {a : A}
    {th : TypedHeapA} {σ : State Unit} {irq : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (irqRel : IrqRelA (L.mem s) (L.ksb s) σ) (place : PlaceA th (L.ksb s))
    (hi : irq.val < 5376) {p b : U64} {recv : Bool} (src : CslotPtr)
    (srcOS : cslotAddrA src ∈ OS) (srcOff : ¬ IslN (L.ksb s) (cslotAddrA src))
    (srcCap : capA st s (cslotAddrA src) = .Notification p b true recv)
    {Deleted Post : S → A → State Unit → Prop}
    (del : let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
        ∃ σ', ((), σ') ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧ Deleted r.1 r.2 σ' ⦄)
    (insert : ∀ s1 a1 σ1, Deleted s1 a1 σ1 →
      SysL st H Cs OS ia ie s1 → SymL st H Cs s1 →
      let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      capAtA (L.mem s1) (cslotAddrA sl) = .Null →
      capA st s1 (cslotAddrA src) = .Notification p b true recv →
      cdt.insert st s1 (.Notification p b true recv) (cslotAddrA src) (cslotAddrA sl) ⦃ s2 =>
        ∃ σ2, ((), σ2) ∈ (capInsert (Z := Unit) (absCapA (.Notification p b true recv)) src sl σ1).1 ∧
          Post s2 a1 σ2 ⦄) :
    (do let q ← interrupt.irq_slot st s irq
        let (s1, a1) ← cdt.delete_one st ar s a q
        let s2 ← cdt.insert st s1 (.Notification p b true recv) (cslotAddrA src) q
        ok (s2, a1)) ⦃ r =>
      ∃ σ', ((), σ') ∈ (invokeIrqHandler (Z := Unit) (.setIRQHandler
        (BitVec.ofNat 13 irq.val) (absCapA (.Notification p b true recv)) src) σ).1 ∧ Post r.1 r.2 σ' ⦄ := by
  let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
  let Mid := fun s1 a1 σ1 => Deleted s1 a1 σ1 ∧
    SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 ∧
    capAtA (L.mem s1) (cslotAddrA sl) = .Null ∧
    capA st s1 (cslotAddrA src) = .Notification p b true recv
  refine invokeIrqSet_refinesA irqRel place hi src (M := Mid) ?_ ?_
  · refine WP.spec_mono (irqDeleteOne_entryFrameA I R irqRel place hi del) ?_
    rintro r ⟨⟨σ1, step, joint⟩, ⟨sys, sym⟩, _, _, empty, preserved⟩
    exact ⟨σ1, step, joint, sys, sym, empty, (preserved _ srcOS srcOff).trans srcCap⟩
  · rintro s1 a1 σ1 ⟨joint, sys, sym, empty, source⟩
    exact insert s1 a1 σ1 joint sys sym empty source

end
end
end Fl4ProofsA64.P3
