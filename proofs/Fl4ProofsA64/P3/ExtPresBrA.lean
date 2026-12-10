/-
P3x (aarch64, W10-S5 V2, stage S1): **the frame bridge** — `SchedFrameA ∧ VmKA ⇒ NeR`.

Every spec function that already keeps the scheduler frame (`SPresInst`: IPC, notifications, replies, SCs, the
scheduler queues) and creates no `runningVM` thread (`VPresInst`) keeps `NE`: `SpecSchedA` keeps the current VCPU, lets
a TCB change only with its cap slots and VCPU / run links kept, and lets the other objects change only within
SC / notification / endpoint / reply (`FrameKindA`), all `ObjOk`. `ne_of_frame` is the bridge, `PI NeR` the instance
(low priority, after V1's leaf and combinator instances).

No named premise; pure `Fl4SpecA64` statements. New module.
-/
import Fl4ProofsA64.P3.ExtPresCoreA
import Fl4ProofsA64.P3.A64Wit2bNatA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-- **The bridge**: the scheduler frame plus "no new `runningVM` thread" keeps `NE`. -/
theorem ne_of_frame {σ σ' : State Unit} (hf : SchedFrameA σ σ') (hv : VmKA σ σ') : NeR σ σ' := fun h => by
  refine ⟨fun p ko hk => ?_, hf.1.vcur.trans h.2⟩
  rcases hf.1.kh p with e | ⟨x, x', a, b, k⟩ | ⟨o, o', a, b, f⟩
  · exact h.1 p ko (by rw [← e]; exact hk)
  · rw [b] at hk
    obtain rfl := Option.some.inj hk
    obtain ⟨hc, -, -, ht⟩ := h.1 p _ a
    obtain ⟨a1, b1, s1⟩ := ht x rfl
    refine ⟨fun c hc' => ?_, fun o e => (by cases e), fun v e => (by cases e), fun t e => ?_⟩
    · obtain ⟨i, hi⟩ := hc'
      refine hc c ⟨i, ?_⟩
      have h1 : tcbCnodeMap x' i = some c := hi
      rw [k.1] at h1; exact h1
    · obtain rfl := KernelObject.tcb.inj e
      refine ⟨k.2.1.trans a1, k.2.2.trans b1, fun v => ?_⟩
      obtain ⟨z, hz, vz⟩ := hv p x' b v
      rw [a] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      exact s1 vz
  · rw [b] at hk
    obtain rfl := Option.some.inj hk
    exact simple_ok (f.kind')

/-- A function keeping the scheduler frame and creating no `runningVM` thread keeps `NE`. -/
instance (priority := 10) {α : Type} {m : SMonad Unit α} [hs : SPresInst m] [hv : VPresInst m] : PI NeR m :=
  ⟨fun s x hx => ne_of_frame (hs.pres s x hx) (hv.pres s x hx)⟩

end

end Fl4ProofsA64.P3.Sched
