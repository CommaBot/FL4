/-
P3 (AArch64, delete hooks; entry record edit F1-F2, `SActA`): **`SActA` across a slot-only spec step**
(`SpecSlotA` keeps the scheduler action, both threads and every TCB's state). A leaf below `P3/DelSlotWA`. No named
premise; new module.
-/
import Fl4ProofsA64.P3.Stage3CapFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec

/-- **`SActA` across a slot-only spec step.** -/
theorem SActA.slotA {σ σ' : State Unit} (h : SActA σ) (HS : SpecSlotA σ σ') : SActA σ' where
  f1 := fun u e => by
    rw [HS.act] at e
    rw [HS.cur, HS.idle]
    exact h.f1 u e
  f2 := by
    obtain ⟨x, hx, hs⟩ := h.f2
    rw [HS.cur]
    rcases HS.kh σ.curThread with e | ⟨r, cs, cs', e1, -⟩ | ⟨y, y', e1, e2, g⟩
    · exact ⟨x, by rw [e]; exact hx, hs⟩
    · rw [hx] at e1; cases e1
    · rw [hx] at e1
      have hxy := KernelObject.tcb.inj (Option.some.inj e1)
      subst hxy
      exact ⟨y', e2, by rw [(tcbNcA_eq g).1]; exact hs⟩

end Fl4ProofsA64.P3
