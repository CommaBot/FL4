/-
P3 (AArch64): converse coverage for successful abstract CSpace reads.

[J] The frozen typed-heap correspondence represents every well-formed
abstract CNode and every abstract TCB. StateRelA supplies the forward
direction. CDT edges already name typed slots by CdtRelA.cdt_slot.
-/
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.ScSpecA

open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1

/-- The converse of the object coverage in StateRelA, for slot-bearing
objects. Corresponds to the x86 finality proof's KTyped. -/
structure SlotHeapCovA (th : TypedHeapA) (σ : State Unit) : Prop where
  cnode : ∀ q r cs, σ.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs →
    th (fl4Ptr q) = some (.cnode r)
  tcb : ∀ q x, σ.kheap q = some (.tcb x) → th (fl4Ptr q) = some .tcb

private theorem tcbCnodeMap_indexA {x : Tcb} {idx : CnodeIndex} {c : Cap}
    (h : tcbCnodeMap x idx = some c) : ∃ i < tcbSlotsA, idx = tcbCnodeIndex i := by
  simp only [tcbCnodeMap, Function.update_apply] at h
  split_ifs at h <;> first
    | contradiction
    | exact ⟨tcbHighVSpaceSlot, by decide, by assumption⟩
    | exact ⟨tcbStage2Slot, by decide, by assumption⟩
    | exact ⟨4, by decide, by assumption⟩
    | exact ⟨3, by decide, by assumption⟩
    | exact ⟨2, by decide, by assumption⟩
    | exact ⟨1, by decide, by assumption⟩
    | exact ⟨0, by decide, by assumption⟩

/-- A successful abstract read names a concrete slot and returns its
related capability. The conclusion includes the exact abstract slot, so
callers can use the same slot for its address and its CDT entries. -/
theorem SlotHeapCovA.getCap {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit}
    (cov : SlotHeapCovA th σ) (rel : StateRelA th mem σ) {q : CslotPtr} {c : Cap}
    (hget : (c, σ) ∈ (Fl4SpecA64.getCap (Z := Unit) q σ).1) :
    AbsSlotA th q ∧ CapRelA (capAtA mem (cslotAddrA q)) c := by
  obtain ⟨-, o, ho, hc⟩ := getCap_memA hget
  obtain ⟨p, idx⟩ := q
  cases o with
  | cnode radix cs =>
    have hwf : wellFormedCnodeN radix cs := by
      by_contra hn
      simp only [Fl4SpecA64.getCap] at hget
      rw [Sched.nd_bind_oneSc (Sched.getObject_eqSc ho)] at hget
      simp [Sched.nd_bind_applySc, NonDet.assert, hn] at hget
    have hl : idx.length = radix := by
      have hm : idx ∈ dom cs := by
        change cs idx ≠ none
        rw [show cs idx = some c from hc]
        exact Option.some_ne_none _
      rwa [hwf] at hm
    have ht := cov.cnode p radix cs ho hwf
    have hp : p = specPtr (fl4Ptr p) := (specPtr_fl4Ptr p).symm
    refine ⟨⟨fl4Ptr p, hp, Or.inl (hl.symm ▸ ht)⟩, ?_⟩
    obtain ⟨cs', hk, _, hs⟩ := rel.cnode _ _ ht
    rw [← hp, ho] at hk
    obtain rfl := (KernelObject.cnode.inj (Option.some.inj hk)).2
    obtain ⟨ac, he, hr⟩ := hs idx hl
    rw [show cs idx = some c from hc] at he
    change CapRelA (capAtA mem (slotAddrA p (ofBl idx))) c
    rw [hp, Option.some.inj he]
    exact hr
  | tcb x =>
    obtain ⟨i, hi, hij⟩ := tcbCnodeMap_indexA (show tcbCnodeMap x idx = some c from hc)
    have ht := cov.tcb p x ho
    have hp : p = specPtr (fl4Ptr p) := (specPtr_fl4Ptr p).symm
    refine ⟨⟨fl4Ptr p, hp, Or.inr ⟨ht, i, hi, hij⟩⟩, ?_⟩
    obtain ⟨y, hk, hs⟩ := rel.tcb _ ht
    rw [← hp, ho] at hk
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hk)
    obtain ⟨ac, he, hr⟩ := hs i hi
    rw [← hij, show tcbCnodeMap x idx = some c from hc] at he
    change CapRelA (capAtA mem (slotAddrA p (ofBl idx))) c
    rw [hp, hij, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega), Option.some.inj he]
    exact hr
  | _ => cases hc

section
open fl4_core_a64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- Successful abstract reads also select the concrete address, CDT
parent and original-cap bit from the same ghost state. -/
theorem SlotHeapCovA.getCap_cdt
    {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA}
    (cov : SlotHeapCovA th σ) (rel : StateRelA th (L.mem s) σ)
    (cdt : CdtRelA st th s σ G) (place : PlaceA th (L.ksb s))
    {q : CslotPtr} {c : Cap} (hget : (c, σ) ∈ (Fl4SpecA64.getCap (Z := Unit) q σ).1) :
    IsSlotA th (cslotAddrA q) ∧ CapRelA (capAtA (L.mem s) (cslotAddrA q)) c ∧
      (σ.cdt q).map cslotAddrA = G.par (cslotAddrA q) ∧
      σ.isOriginalCap q = revA (L.mem s) (cslotAddrA q) := by
  obtain ⟨hq, hc⟩ := cov.getCap rel hget
  exact ⟨hq.isSlot place, hc, cdt.cdt q hq, cdt.orig q hq⟩

end
end Fl4ProofsA64.P3
