import Fl4ProofsA64.P3.Stage3KEntryExitA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `ScheduleSelectionInputsA` is refutable: `roots` is asked at every spec state the footprint does not exclude, and
neither `YieldQueueRelA` nor `MFrA` mentions the CDT, while `JAtZAX` determines it. -/
theorem selectionInputs_falseA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} {AR : A → HwRootA → Prop}
    (I : ScheduleSelectionInputsA (st := st) Z m κ s a σ AR)
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    {sl : CslotPtr} (hsl : AbsSlotA Z.th sl) : False := by
  have key : ∀ f, ((f : CslotPtr → Option CslotPtr) sl).map cslotAddrA = Z.G.par (cslotAddrA sl) := by
    intro f
    have H' : YieldQueueRelA (st := st) Z m κ s { σ with cdt := f } :=
      { sched :=
          { H.sched with
            sch := { H.sched.sch with }
            rest := { H.sched.rest with }
            scr := { H.sched.scr with }
            scp := { H.sched.scp with }
            run := H.sched.run
            actOn := H.sched.actOn
            inv := H.sched.inv.of_kheap rfl rfl
            rd := H.sched.rd }
        states := H.states
        mcp := H.mcp
        links := { H.links with } }
    have F : MFrA (st := st) Z m s s σ { σ with cdt := f } :=
      ⟨WritesIn.refl _ _, SKeepA.of_kheap rfl, SSzA.of_kheap rfl⟩
    have J := (I.roots Z.Q s _ H' F).1
    exact J.1.cdt.cdt sl hsl
  have h1 := key (fun _ => none)
  have h2 := key (fun _ => some sl)
  rw [← h2] at h1
  simp at h1

#print axioms selectionInputs_falseA

end Fl4ProofsA64.P3.Sched
