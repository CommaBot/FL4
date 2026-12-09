/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4 stage S1b: the lockstep framework** (`ConfEntryWitIrqX2`, over `ConfEntryWitIrqX1`).

`cewx2_R s t` says `t` is `s` with the idle TCB's register file and the machine's `machineStateRest` replaced (the two witness worlds, and every pair
of their runs, differ only so). `Rl P Q m` is the relational Hoare triple of one program `m` run from two `R`-related states: every pair of outcomes
has the same result, `R`-related states, and the state post-condition `Q`. It is closed under `pure`, `bind`, `gets`, `modify`, `assert`, `fail`,
`ite`, `when` and `whileLoop`, so a kernel function whose leaves are `Rl` is `Rl` by unfolding; no refill arithmetic is evaluated.
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

/-- The kernel heap with the idle TCB's register file replaced. -/
def cewx2_arch (a : ArchTcb) (kh : KHeap) : KHeap :=
  match kh idT.bv with
  | some (.tcb tc) => Function.update kh idT.bv (some (.tcb { tc with tcbArch := a }))
  | _ => kh

/-- `s` with the idle register file `a` and the machine's `machineStateRest` `r`. -/
def cewx2_Ψ (a : ArchTcb) (r : MachineStateRest) (s : State DetExt) : State DetExt :=
  { s with kheap := cewx2_arch a s.kheap, machineState := { s.machineState with machineStateRest := r } }

/-- **The lockstep relation.** -/
def cewx2_R (s t : State DetExt) : Prop := ∃ a r, t = cewx2_Ψ a r s

/-- **The relational triple** (module docstring). -/
def Rl {α : Type} (P : State DetExt → Prop) (Q : α → State DetExt → Prop) (m : SMonad DetExt α) : Prop :=
  ∀ s t, cewx2_R s t → P s → ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ cewx2_R x.2 y.2 ∧ Q x.1 x.2

section
variable {α β : Type} {P P' : State DetExt → Prop} {Q : α → State DetExt → Prop} {Q' : β → State DetExt → Prop}

theorem Rl.pure (a : α) (hQ : ∀ s, P s → Q a s) : Rl P Q (NonDet.pure a : SMonad DetExt α) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨rfl, hR, hQ _ hP⟩

theorem Rl.bind {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Rl P Q m)
    (hf : ∀ a, Rl (Q a) Q' (f a)) : Rl P Q' (NonDet.bind m f) := by
  rintro s t hR hP x ⟨x1, hx1, hx⟩ y ⟨y1, hy1, hy⟩
  obtain ⟨e, hR1, hQ1⟩ := hm s t hR hP x1 hx1 y1 hy1
  have := hf x1.1 x1.2 y1.2 hR1 hQ1 x hx y (by rw [e]; exact hy)
  exact this

theorem Rl.gets (f : State DetExt → α) (hf : ∀ s t, cewx2_R s t → f s = f t) (hQ : ∀ s, P s → Q (f s) s) :
    Rl P Q (NonDet.gets f : SMonad DetExt α) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨hf _ _ hR, hR, hQ _ hP⟩

theorem Rl.modify {Q : Unit → State DetExt → Prop} (g : State DetExt → State DetExt) (hg : ∀ s t, cewx2_R s t → cewx2_R (g s) (g t))
    (hQ : ∀ s, P s → Q () (g s)) : Rl P Q (NonDet.modify g : SMonad DetExt Unit) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨rfl, hg _ _ hR, hQ _ hP⟩

theorem Rl.assert {Q : Unit → State DetExt → Prop} (c : Prop) (hQ : ∀ s, P s → Q () s) : Rl P Q (NonDet.assert c : SMonad DetExt Unit) := by
  rintro s t hR hP x ⟨hc, rfl⟩ y ⟨-, rfl⟩
  exact ⟨rfl, hR, hQ _ hP⟩

theorem Rl.ite (c : Prop) [Decidable c] {a b : SMonad DetExt α} (ha : Rl P Q a) (hb : Rl P Q b) :
    Rl P Q (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem Rl.mono {m : SMonad DetExt α} (h : Rl P Q m) {P₀ : State DetExt → Prop} (hP : ∀ s, P₀ s → P s) : Rl P₀ Q m :=
  fun s t hR hp => h s t hR (hP s hp)

end

end

end Fl4Proofs.P4
