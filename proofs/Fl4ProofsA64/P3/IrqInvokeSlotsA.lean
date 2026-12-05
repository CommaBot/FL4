/-
P3 (AArch64): the typed IRQ-node slot and IRQControl's CDT insertion.
The updated ghost is the existing insert ghost at the IRQControl parent.
-/
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P3.JBootA
import Fl4ProofsA64.P3.NtfnCancelAllA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4Spec Fl4SpecA64

noncomputable section
section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The spec IRQ slot agrees with the concrete one-slot CNode. -/
theorem irqSlot_relatedA {s : S} {σ : State Unit} {th : TypedHeapA}
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hp : PlaceA th (L.ksb s))
    {irq : U64} (hi : irq.val < 5376) :
    let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
    AbsSlotA th sl ∧ cslotAddrA sl = irqSlotA (L.ksb s) irq ∧
      interrupt.irq_slot st s irq = ok (irqSlotA (L.ksb s) irq) := by
  dsimp only
  rw [h.node irq hi]
  obtain ⟨addr, eq, rfl⟩ := spec_existsA (interrupt.irq_slot.val (st := st) s irq)
  exact ⟨⟨_, rfl, Or.inl (hp.irq irq hi)⟩, slotAddrA_nil _, eq⟩

/-- Both delete operations are identities on an empty related slot. -/
theorem irqDeleteNullA {s : S} {a : A} {σ : State Unit} {th : TypedHeapA} {sl : CslotPtr}
    (hs : StateRelA th (L.mem s) σ) (ht : AbsSlotA th sl)
    (hnull : capAtA (L.mem s) (cslotAddrA sl) = .Null) :
    cdt.delete_one st ar s a (cslotAddrA sl) = ok (s, a) ∧
      ((), σ) ∈ (capDeleteOne (Z := Unit) sl σ).1 := by
  constructor
  · unfold cdt.delete_one
    rw [capA_eq, ← capAtA_eq, hnull]
    simp only [bind_ok, is_null_t, ↓reduceIte]
  · obtain ⟨cap, hcap, hrel⟩ := hs.getAbsA ht
    rw [hnull] at hrel
    have eq : cap = .nullCap := hrel.2.symm
    subst cap
    unfold capDeleteOne
    refine mem_bind_ndD hcap ?_
    simp [Fl4Spec.NonDet.unless, Fl4Spec.NonDet.pure]

private theorem handlerFromControlA (irq : U64) :
    UA (.IrqHandler irq) .IrqControl := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · apply okinj
    exact (physA_eq (.IrqHandler irq)).symm.trans (physA_eq .IrqControl)
  · apply okinj
    exact (ptrA_eq (.IrqHandler irq)).symm.trans (ptrA_eq .IrqControl)
  · apply okinj
    exact (sizeA_eq (.IrqHandler irq)).symm.trans (sizeA_eq .IrqControl)
  · intro p b i e h
    cases h

open Classical in
/-- The IRQControl insertion preserves the typed heap and CSpace at the
updated ghost. The destination is a regular CSpace slot off the IRQ node. -/
theorem irqInsertHandler_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {src dest : CslotPtr} (hs : AbsSlotA Z.th src) (hd : AbsSlotA Z.th dest)
    (hc : capA st s (cslotAddrA src) = .IrqControl)
    (he : capAtA (L.mem s) (cslotAddrA dest) = .Null)
    (hcanon : obj.sext48 (cslotAddrA dest) = ok (cslotAddrA dest))
    (hoff : ¬ IrqNodeA (L.ksb s) (fl4Ptr dest.1)) {irq : U64} (hi : irq.val < 5376) :
    let parent := insBA σ src (.irqHandlerCap (BitVec.ofNat 13 irq.val)) .irqControlCap
    let G := insGA Z.G (cslotAddrA src) (cslotAddrA dest) parent
    cdt.insert st s (.IrqHandler irq) (cslotAddrA src) (cslotAddrA dest) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (capInsert (Z := Unit) (.irqHandlerCap (BitVec.ofNat 13 irq.val)) src dest σ).1 ∧
        JAtZAX (L := L) AR { Z with G := G } s' a σ' m ∧
        TreeA st OS G.chains G.par s' ∧
        ∀ n, SInvXA σ m n → SInvXA σ' m n ⦄ := by
  dsimp only
  have hs0 : capAtA (L.mem s) (cslotAddrA src) ≠ .Null := by
    rw [capAtA_eq, hc]
    simp
  have hpar : shouldBeParentOf .irqControlCap true (.irqHandlerCap (BitVec.ofNat 13 irq.val))
      (decide (isCapRevocable (.irqHandlerCap (BitVec.ofNat 13 irq.val)) .irqControlCap)) := by
    exact ⟨rfl, Or.inr (Or.inl ⟨_, rfl⟩), trivial⟩
  have hn : CapObjOkA Z (.IrqHandler irq) :=
    ⟨(fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ _ h => by cases h), trivial⟩
  have hcall := cap_insert_jA E hT hsub hnul hs hd hs0 he hcanon
    (show CapWfA (.IrqHandler irq) from hi)
    (anc := .irqHandlerCap (BitVec.ofNat 13 irq.val)) (CapEqA.of_abs rfl) (show CapRt.EncWf (.IrqHandler irq) from trivial)
    (show capability.Cap.IrqHandler irq ≠ .Null by simp)
    (show UA (.IrqHandler irq) (capA st s (cslotAddrA src)) by rw [hc]; exact handlerFromControlA irq)
    (by rw [hc]; trivial) (by rw [hc]; simp [isUtA]) (by rw [hc]; simp [isUtA])
    (by rw [hc]; exact hsib_ofA E.j.1.cdt hs hpar) hn
    (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (RootCopyA.of_no (fun r h => by
      rcases h with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e)
      (fun r h => by rcases h with ⟨_, _, _, e⟩; cases e))
  refine WP.spec_mono hcall ?_
  rintro s' ⟨σ', hm, HJ, HT, HI⟩
  rw [hc] at HJ HT
  refine ⟨σ', hm, HJ, HT, ?_⟩
  intro n hsInv
  exact HI (capOk_insA (nc := .IrqHandler irq) E.j.1.irq (Or.inl hoff) (by intro p r g b e; cases e)) n hsInv

/-- The actual final-notification finaliser. [J] The two unlink transitions
supply their exact successor relations. [S] Waiters are local at the point
where the finaliser cancels their waits, as in
`possible_switch_to_remote_not_specA` and `cancel_all_signals_rel`. -/
theorem irqFinaliseNotificationA {s : S} {a : A} {σ : State Unit}
    {p badge : U64} {send recv fin : Bool}
    {N T : Set U64} {SR : S → State Unit → Prop} {DL : S → U64 → Prop}
    (hH : Notif.SchedHypsA st N T SR) (hO : Notif.SchedOpsA st ar N T SR DL)
    (hP : Notif.NPlaced T N) (hn : p ∈ N)
    (hR : Notif.NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {U : S → State Unit → Prop}
    (unlinkSc : fin = true → schedcontext.maybe_unbind_ntfn st s p ⦃ s1 => ∃ σ1,
      ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1 ∧ U s1 σ1 ⦄)
    (unlinkTcb : fin = true → ∀ s1 σ1, U s1 σ1 →
      notification.unbind_maybe_notification st s1 p ⦃ s2 => ∃ σ2,
        ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1 ∧
        Notif.NtfnStateRel N T (L.mem s2) σ2 ∧ SR s2 σ2 ∧
        (∀ z, σ2.kheap (specPtr p) = some (.notification z) →
          ∀ t ∈ T, specPtr t ∈ z.ntfnObj.ntfnQueue → L.mem s2 (affA t) = L.cpu s2) ⦄) :
    objects.finalise_cap_object st ar s a (.Notification p badge send recv) fin ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ',
        ((), σ') ∈ (fastFinalise (Z := Unit) (absCapA (.Notification p badge send recv)) fin σ).1 ∧
        Notif.NtfnStateRel N T (L.mem r.2.1) σ' ∧ SR r.2.1 σ' ⦄ := by
  cases fin
  · simp only [objects.finalise_cap_object, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial, σ, by rfl, hR, hSR⟩
  · simp only [objects.finalise_cap_object, ↓reduceIte]
    refine WP.spec_bind (unlinkSc rfl) ?_
    rintro s1 ⟨σ1, h1, H1⟩
    refine WP.spec_bind (unlinkTcb rfl s1 σ1 H1) ?_
    rintro s2 ⟨σ2, h2, H2, hs2, hon⟩
    refine WP.spec_bind (Notif.cancel_all_signals_rel hH hO hP s2 σ2 H2 hs2 hn hon) ?_
    rintro s3 ⟨-, σ3, h3, H3, hs3⟩
    refine (WP.spec_ok _).2 ⟨rfl, rfl, σ3, ?_, H3, hs3⟩
    change ((), σ3) ∈ ((schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) >>= fun _ =>
      unbindMaybeNotification (specPtr p) >>= fun _ => cancelAllSignals (specPtr p)) σ).1
    exact mem_bind_ndD h1 (mem_bind_ndD h2 h3)

open Classical in
/-- Compose finalisation and emptySlot for an IRQ-node notification.
[J] The finality decision comes from the MDB adjacency and spec slot coverage.
[J] The finaliser and slot continuations must provide their actual successors,
including the notification, scheduler and CDT frames. -/
theorem irqDeleteNotificationA {s : S} {a : A} {σ : State Unit} {th : TypedHeapA} {sl : CslotPtr}
    {p badge : U64} {send recv : Bool}
    (hs : StateRelA th (L.mem s) σ) (ht : AbsSlotA th sl)
    (hc : capAtA (L.mem s) (cslotAddrA sl) = .Notification p badge send recv)
    (hfin : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.Notification p badge send recv) =
      ok (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)))
    {M : S → A → State Unit → Prop} {R : S → A → State Unit → Prop}
    (finish : objects.finalise_cap_object st ar s a (.Notification p badge send recv)
        (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)) ⦃ r =>
      ∃ σ1, ((), σ1) ∈ (fastFinalise (Z := Unit) (absCapA (.Notification p badge send recv))
        (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)) σ).1 ∧ M r.2.1 r.2.2 σ1 ⦄)
    (empty : ∀ s1 a1 σ1, M s1 a1 σ1 →
      cdt.empty_slot st ar s1 a1 (cslotAddrA sl) .Null ⦃ r =>
        ∃ σ2, ((), σ2) ∈ (emptySlot (Z := Unit) sl .nullCap σ1).1 ∧ R r.1 r.2 σ2 ⦄) :
    cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
      ∃ σ2, ((), σ2) ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧ R r.1 r.2 σ2 ⦄ := by
  obtain ⟨cap, hcap, hrel⟩ := hs.getAbsA ht
  rw [hc] at hrel
  have eq : cap = absCapA (.Notification p badge send recv) := hrel.2.symm
  subst cap
  have hn : capability.Cap.Notification p badge send recv ≠ .Null := by simp
  unfold cdt.delete_one
  rw [capA_eq, ← capAtA_eq, hc]
  simp only [bind_ok, is_null_f hn, ↓reduceIte, hfin]
  refine WP.spec_bind finish ?_
  rintro ⟨⟨rem, cleanup⟩, s1, a1⟩ ⟨σ1, hf, hM⟩
  refine WP.spec_mono (empty s1 a1 σ1 hM) ?_
  rintro r ⟨σ2, he, hR⟩
  refine ⟨σ2, ?_, hR⟩
  unfold capDeleteOne
  refine mem_bind_ndD hcap ?_
  simp only [absCapA, NonDet.unless, reduceCtorEq, ↓reduceIte]
  exact mem_bind_ndD (x := (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ), σ))
    rfl (mem_bind_ndD hf he)

/-- Clear at the related node. [J] The delete-one post uses an unchanged
ghost for Null and the actual removal ghost for a live cap. -/
theorem invokeIrqClear_refinesA {s : S} {a : A} {σ : State Unit} {th : TypedHeapA} {irq : U64}
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hp : PlaceA th (L.ksb s)) (hi : irq.val < 5376)
    {R : S → A → State Unit → Prop}
    (del : let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
        ∃ σ', ((), σ') ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧ R r.1 r.2 σ' ⦄) :
    (do
      let q ← interrupt.irq_slot st s irq
      cdt.delete_one st ar s a q) ⦃ r =>
      ∃ σ', ((), σ') ∈ (invokeIrqHandler (Z := Unit) (.clearIRQHandler (BitVec.ofNat 13 irq.val)) σ).1 ∧
        R r.1 r.2 σ' ⦄ := by
  obtain ⟨_, he, hslot⟩ := irqSlot_relatedA (st := st) h hp hi
  rw [hslot, bind_ok, ← he]
  refine WP.spec_mono del ?_
  rintro r ⟨σ', hd, hR⟩
  refine ⟨σ', ?_, hR⟩
  change ((), σ') ∈ ((getIrqSlot (Z := Unit) (BitVec.ofNat 13 irq.val) >>= capDeleteOne) σ).1
  unfold getIrqSlot
  rw [nd_gets_bindA]
  exact hd

/-- Replace the node cap by a send-capable Notification. [J] The two
CDT posts carry their own ghosts, with insertion starting at the exact
deletion successor. -/
theorem invokeIrqSet_refinesA {s : S} {a : A} {σ : State Unit} {th : TypedHeapA} {irq : U64}
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hp : PlaceA th (L.ksb s)) (hi : irq.val < 5376)
    {p badge : U64} {recv : Bool} (src : CslotPtr)
    {M : S → A → State Unit → Prop} {R : S → A → State Unit → Prop}
    (del : let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
        ∃ σ', ((), σ') ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧ M r.1 r.2 σ' ⦄)
    (ins : ∀ s1 a1 σ1, M s1 a1 σ1 →
      let sl : CslotPtr := (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), [])
      cdt.insert st s1 (.Notification p badge true recv) (cslotAddrA src) (cslotAddrA sl) ⦃ s2 =>
        ∃ σ2, ((), σ2) ∈ (capInsert (Z := Unit) (absCapA (.Notification p badge true recv)) src sl σ1).1 ∧
          R s2 a1 σ2 ⦄) :
    (do
      let q ← interrupt.irq_slot st s irq
      let (s1, a1) ← cdt.delete_one st ar s a q
      let s2 ← cdt.insert st s1 (.Notification p badge true recv) (cslotAddrA src) q
      ok (s2, a1)) ⦃ r =>
      ∃ σ', ((), σ') ∈ (invokeIrqHandler (Z := Unit) (.setIRQHandler
        (BitVec.ofNat 13 irq.val) (absCapA (.Notification p badge true recv)) src) σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  obtain ⟨_, he, hslot⟩ := irqSlot_relatedA (st := st) h hp hi
  rw [hslot, bind_ok, ← he]
  refine WP.spec_bind del ?_
  rintro ⟨s1, a1⟩ ⟨σ1, h1, hM⟩
  refine WP.spec_bind (ins s1 a1 σ1 hM) ?_
  rintro s2 ⟨σ2, h2, hR⟩
  refine (WP.spec_ok _).2 ⟨σ2, ?_, hR⟩
  change ((), σ2) ∈ ((getIrqSlot (Z := Unit) (BitVec.ofNat 13 irq.val) >>= fun sl =>
    capDeleteOne sl >>= fun _ => capInsert (absCapA (.Notification p badge true recv)) src sl) σ).1
  unfold getIrqSlot
  rw [nd_gets_bindA]
  exact mem_bind_ndD h1 h2

end
end
end Fl4ProofsA64.P3
