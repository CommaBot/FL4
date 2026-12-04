/-
P3 (AArch64, delete hooks W4, contract §35/§39): **`RdThA` at a non-final Thread cap** — the typed TCB witness the
Thread hook owes `Rd` (a non-final Thread cap's remainder is `Null`, removable).

* `rngKey_threadA`, `ptrA_threadA`, `of_kindA_threadA`;
* **`rdThA_of_nonfinalA`**: another `OS` slot holds a Thread cap of the same TCB (`other_of_nonfinalA`, `KindA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelStepAsmA
import Fl4ProofsA64.P3.DelRdXA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64}

theorem rngKey_threadA (t : U64) : RngKeyA (.Thread t) := by
  have h := physA_eq (.Thread t)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_threadA (t : U64) : ptrA (.Thread t) = t := by
  have h := ptrA_eq (.Thread t)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

theorem of_kindA_threadA {c : capability.Cap} (h : kindA c = 6) : ∃ q, c = .Thread q := by
  cases c <;> simp only [kindA] at h <;> first | exact ⟨_, rfl⟩ | omega

/-- **`RdThA` at a non-final Thread cap** (module docstring). -/
theorem rdThA_of_nonfinalA {th : TypedHeapA} {G : List (List U64)} {s : S} {σ : State Unit} {sl : CslotPtr}
    (F : FinStA st th OS G s σ) (hsl : AbsSlotA th sl)
    (hn : ∀ t, capA st s (cslotAddrA sl) = .Thread t → ¬ isFinalCap' (absCapA (.Thread t)) σ) :
    RdThA st OS s (cslotAddrA sl) := by
  intro t e
  obtain ⟨w, hw, ne, -, pw, kw⟩ := other_of_nonfinalA F hsl e (rngKey_threadA t) (hn t e)
  obtain ⟨q, eq⟩ := of_kindA_threadA (kw.trans rfl)
  rw [eq, ptrA_threadA, ptrA_threadA] at pw
  exact ⟨w, hw, ne, Or.inl (by rw [eq, pw])⟩

end

end

end Fl4ProofsA64.P3
