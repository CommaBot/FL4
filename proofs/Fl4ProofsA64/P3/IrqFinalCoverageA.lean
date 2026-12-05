/-
P3 (AArch64): project the IRQ notification finality test from the
shared typed store and capability-indexed MDB invariants.

[J] SlotHeapCovA is the converse object coverage from the frozen heap
correspondence. Abstract object references and concrete same-object
tests agree here if frame cap bases are distinct from the notification.
KindA proves the corresponding exclusion for non-frame caps.
-/
import Fl4ProofsA64.P3.SlotCoverageA
import Fl4ProofsA64.P3.DevFrDisjA
import Fl4ProofsA64.P3.IrqInvokeFinalA
import Fl4ProofsA64.P3.FinDefsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64

noncomputable section

private theorem objRef_of_absCapA {c : capability.Cap} {p : U64}
    (h : GenObjRef.objRef (specPtr p) ∈ genObjRefs (absCapA c)) :
    ptrA c = p ∧ (RngKeyA c ∨ isFrA c = true) := by
  have base := ptrA_eq c
  have phys := physA_eq c
  cases c
  case Frame q size rights dev mapped ept asid va =>
    cases ept <;>
      simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap, absCapA, absFrameE,
        aobjRef, ArchCap.acapObj, ExtArchCap.objRef, specPtr_iff] at h <;>
      exact ⟨(okinj base).symm.trans (by first | exact h | exact h.symm), Or.inr rfl⟩
  all_goals
    simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap, absCapA,
      aobjRef, ArchCap.acapObj, ExtArchCap.objRef, specPtr_iff] at h
  all_goals
    exact ⟨(okinj base).symm.trans (by first | exact h | exact h.symm),
      Or.inl ⟨(okinj phys).symm, rfl, rfl⟩⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- Project the finality coverage for the selected notification. Frame
object names need the same separation from notification names in the
abstract heap that the physical capabilities have. -/
theorem SlotHeapCovA.ntfnFinalCover {th : TypedHeapA} {s : S} {σ : State Unit} {OS : Set U64}
    (cov : SlotHeapCovA th σ) (rel : StateRelA th (L.mem s) σ) (place : PlaceA th (L.ksb s))
    (kind : KindA st OS s) (slots : ∀ y, IsSlotA th y → y ∈ OS)
    {sl : CslotPtr} (hsl : AbsSlotA th sl) {p b : U64} {send recv : Bool}
    (cap : capA st s (cslotAddrA sl) = .Notification p b send recv)
    (frameAway : ∀ y ∈ OS, isFrA (capA st s y) = true → ptrA (capA st s y) ≠ p)
    {q : CslotPtr} {c : Cap} (hg : (Fl4SpecA64.getCap (Z := Unit) q σ).1 = {(c, σ)})
    (href : GenObjRef.objRef (specPtr p) ∈ genObjRefs c) :
    AbsSlotA th q ∧ ∃ b' send' recv', capA st s (cslotAddrA q) = .Notification p b' send' recv' := by
  have hg' : (c, σ) ∈ (Fl4SpecA64.getCap (Z := Unit) q σ).1 := by rw [hg]; rfl
  obtain ⟨hq, hr⟩ := cov.getCap rel hg'
  let d := capA st s (cslotAddrA q)
  have hd : CapEqA d c := by simpa only [d, capAtA_eq] using hr.2
  rw [CapEqA.genObjRefs_eq hd] at href
  obtain ⟨hp, hr | hf⟩ := objRef_of_absCapA href
  · have hn : RngKeyA (.Notification p b send recv) := ⟨(okinj (physA_eq (.Notification p b send recv))).symm, rfl, rfl⟩
    have hbase : ptrA (.Notification p b send recv) = p :=
      (okinj (ptrA_eq (.Notification p b send recv))).symm
    have he := kind.kind _ (slots _ (hsl.isSlot place)) _ (slots _ (hq.isSlot place))
      (cap ▸ hn) hr (by rw [cap, hbase]; exact hp.symm)
    rw [cap] at he
    change kindA (.Notification p b send recv) = kindA d at he
    refine ⟨hq, ?_⟩
    change ∃ b' send' recv', d = .Notification p b' send' recv'
    revert hp he
    generalize d = k
    intro hp he
    cases k <;> simp only [kindA] at he <;> try omega
    rename_i p' b' s' r'
    have ep : ptrA (.Notification p' b' s' r') = p' :=
      (okinj (ptrA_eq (.Notification p' b' s' r'))).symm
    rw [ep] at hp
    exact ⟨b', s', r', by rw [hp]⟩
  · exact (frameAway _ (slots _ (hq.isSlot place)) hf hp).elim

open Classical in
/-- Notification finality from the frozen slot coverage and the MDB range
invariants. P1's FrameOK excludes RAM frames at a notification's base.
[J] DevFrDisjA extends the cross-kind separation to device-backed frames. -/
theorem ntfnFinality_of_slotHeapA {s : S} {σ : State Unit} {th : TypedHeapA} {H : Heap}
    {OS : Set U64} {chains : List (List U64)}
    (cov : SlotHeapCovA th σ) (rel : StateRelA th (L.mem s) σ) (place : PlaceA th (L.ksb s))
    (links : MdbLk st OS chains s) (ranges : RngOneA64 st chains s) (kind : KindA st OS s)
    (nonzero : ∀ y ∈ OS, y ≠ 0#u64) (slots : ∀ y, IsSlotA th y → y ∈ OS)
    (nullOutside : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    (frames : FrameOK st H OS s) (hH : HeapOK H) {sl : CslotPtr} (hsl : AbsSlotA th sl)
    {p b : U64} {send recv : Bool} (ntfn : H p = some .ntfn)
    (cap : capAtA (L.mem s) (cslotAddrA sl) = .Notification p b send recv)
    (deviceFrames : DevFrDisjA st H OS s σ) :
    cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.Notification p b send recv) =
      ok (decide (isFinalCap' (absCapA (.Notification p b send recv)) σ)) := by
  refine ntfnFinality_refinesA rel place links ranges kind nonzero slots nullOutside hsl cap ?_
  have cap' : capA st s (cslotAddrA sl) = .Notification p b send recv := by
    simpa only [capAtA_eq] using cap
  apply cov.ntfnFinalCover rel place kind slots hsl cap'
  intro y hy hf eq
  cases hcap : capA st s y <;> simp only [hcap, isFrA, Bool.false_eq_true] at hf
  case Frame q size rights dev mapped ept asid va =>
    rw [hcap] at eq
    have base := (okinj (ptrA_eq (.Frame q size rights dev mapped ept asid va))).symm
    have same : q = p := base.symm.trans eq
    subst q
    cases dev
    · obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by
        cases size <;> exact ⟨_, rfl⟩
      have hq := frames y hy p size rights mapped ept asid va hcap bits hbits
      have hd := hq.disjK hH ntfn (fun z => by simp)
      have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ HKind.ntfn.bits := Nat.one_le_two_pow
      exfalso
      omega
    · obtain ⟨⟨bits, htype⟩, _⟩ := deviceFrames y hy p size rights mapped ept asid va hcap .ntfn ntfn
      cases htype

end
end
end Fl4ProofsA64.P3
