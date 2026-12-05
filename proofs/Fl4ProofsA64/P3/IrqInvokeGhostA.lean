/-
P3 (AArch64): linked notification objects and CDT transitions for IRQHandler.
-/
import Fl4ProofsA64.P3.IrqInvokeSlotsA
import Fl4ProofsA64.P3.SlotJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4Spec Fl4SpecA64 Sched

noncomputable section
section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

open Classical in
/-- Copy the decoded Notification from its source into the now-empty node
slot, carrying the CDT insertion ghost through the joint post. -/
theorem irqInsertNotification_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {src dest : CslotPtr} (hs : AbsSlotA Z.th src) (hd : AbsSlotA Z.th dest)
    {p badge : U64} {recv : Bool}
    (hc : capA st s (cslotAddrA src) = .Notification p badge true recv)
    (he : capAtA (L.mem s) (cslotAddrA dest) = .Null)
    (hcanon : obj.sext48 (cslotAddrA dest) = ok (cslotAddrA dest)) :
    let c := capability.Cap.Notification p badge true recv
    let ac := absCapA c
    let G := insGA Z.G (cslotAddrA src) (cslotAddrA dest) (insBA σ src ac ac)
    cdt.insert st s c (cslotAddrA src) (cslotAddrA dest) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (capInsert (Z := Unit) ac src dest σ).1 ∧
        JAtZAX (L := L) AR { Z with G := G } s' a σ' m ∧ TreeA st OS G.chains G.par s' ∧
        ∀ n, SInvXA σ m n → SInvXA σ' m n ⦄ := by
  dsimp only
  let c := capability.Cap.Notification p badge true recv
  have hs0 : capAtA (L.mem s) (cslotAddrA src) ≠ .Null := by
    rw [capAtA_eq, hc]
    simp
  have hnode : IrqCapA (absCapA c) := Or.inr ⟨_, _, _, rfl⟩
  have hbadge : ∀ r b rs, (absCapA (capA st s (cslotAddrA src)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA src)) = .notificationCap r b rs) → b ≠ 0 →
      capEpBadge (absCapA c) = b := by
    intro r b rs hb _
    rw [hc] at hb
    rcases hb with hb | hb
    · cases hb
    · exact (Cap.notificationCap.inj hb).2.1
  have hwf : CapRt.EncWf c := by
    change CapRt.EncWf (.Notification p badge true recv)
    rw [← hc]
    exact CapRt.decodeF_encWf _ _
  have hcall := cap_insert_dA E hT hsub hnul hs hd hs0 he hcanon
    (nc := c) (anc := absCapA c) trivial (CapEqA.of_abs rfl) hwf (show c ≠ .Null by simp [c])
    (by rw [hc]; exact UA.refl c) (by rw [hc]; trivial)
    (by rw [hc]; simp [isUtA]) (by rw [hc])
    (by rw [hc]; simp) hbadge (Or.inr hnode) (by rw [hc]; exact id)
    (RootDerivA.of_no (fun r h => by
      rcases h with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> simp [c] at e)
      (fun r h => by rcases h with ⟨_, _, _, e⟩; simp [c] at e))
  rw [hc] at hcall
  exact hcall

set_option maxHeartbeats 700000 in
open Classical in
/-- Removing a live node notification uses the deletion ghost. The finaliser
prepares the entry facts for the empty-slot step on its own successor. -/
theorem irqDeleteNotification_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A}
    {σ : State Unit} {m : McState} {sl : CslotPtr} {p badge : U64} {send recv : Bool}
    (hs : StateRelA Z.th (L.mem s) σ) (ht : AbsSlotA Z.th sl)
    (hc : capAtA (L.mem s) (cslotAddrA sl) = .Notification p badge send recv)
    (hfin : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.Notification p badge send recv) =
      ok (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (finish : objects.finalise_cap_object st ar s a (.Notification p badge send recv)
        (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)) ⦃ r =>
      ∃ σ1, ((), σ1) ∈ (fastFinalise (Z := Unit) (absCapA (.Notification p badge send recv))
          (decide (isFinalCap' (absCapA (.Notification p badge send recv)) σ)) σ).1 ∧
        JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie r.2.1 r.2.2 σ1 m ∧
        TreeA st OS Z.G.chains Z.G.par r.2.1 ∧ RngOneA64 st Z.G.chains r.2.1 ∧
        KindA st OS r.2.1 ∧ (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st r.2.1 y = .Null) ∧
        capAtA (L.mem r.2.1) (cslotAddrA sl) ≠ .Null ⦄) :
    let G := remGA Z.G (cslotAddrA sl)
    cdt.delete_one st ar s a (cslotAddrA sl) ⦃ r =>
      ∃ σ2, ((), σ2) ∈ (capDeleteOne (Z := Unit) sl σ).1 ∧
        JAtZAX (L := L) AR { Z with G := G } r.1 r.2 σ2 m ∧
        TreeA st OS G.chains G.par r.1 ∧ RngOneA64 st G.chains r.1 ∧ KindA st OS r.1 ⦄ := by
  let G := remGA Z.G (cslotAddrA sl)
  let M : S → A → State Unit → Prop := fun s1 a1 σ1 =>
    JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s1 a1 σ1 m ∧
      TreeA st OS Z.G.chains Z.G.par s1 ∧ RngOneA64 st Z.G.chains s1 ∧
      KindA st OS s1 ∧ (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
      capAtA (L.mem s1) (cslotAddrA sl) ≠ .Null
  let R : S → A → State Unit → Prop := fun s2 a2 σ2 =>
    JAtZAX (L := L) AR { Z with G := G } s2 a2 σ2 m ∧
      TreeA st OS G.chains G.par s2 ∧ RngOneA64 st G.chains s2 ∧ KindA st OS s2
  refine irqDeleteNotificationA hs ht hc hfin (M := M) (R := R) finish ?_
  rintro s1 a1 σ1 ⟨E, hT, hRO, hK, hnul, hcn⟩
  refine WP.spec_mono (empty_slot_jA E hT hRO hK hsub hnul ht hcn) ?_
  rintro r ⟨har, σ', he, HJ, HT, HR, HK⟩
  exact ⟨σ', he, har.symm ▸ HJ, HT, HR, HK⟩


end
end
end Fl4ProofsA64.P3
