/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the spec finaliser's body frame, IRQ handler** (`finBodySpec_irqA`).

A final handler cap deletes its IRQ-node slot, which holds `Null` or a notification cap (`deletingIrqHandler_bodyA`).
The side condition depends on the cap's IRQ number, so the hook lemma here (`FinHookKA.bodyCapA`) gives `Pr` the cap
of the slot being finalised.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinIpcA
import Fl4ProofsA64.P3.Stage3ChCancelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {th : TypedHeapA} {OS : Set U64} {Fn : FinFnA} {W Wx : DelWA S A} {k : FinKindA}
  {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}

/-- **A finaliser hook keeps the body invariant**, the side condition read at the finalised cap. -/
theorem FinHookKA.bodyCapA (H : FinHookKA st k ar th OS Fn W Wx Rd Rz) {ct : ObjRef} {m : McState}
    {Pr : State Unit → capability.Cap → Prop} (hS : FinBodySpecCA Fn k ct m Pr)
    (hP : ∀ s a σ G (sl : CslotPtr), DStateA st th OS s σ G → W s a σ G → AbsSlotA th sl →
      Pr σ (capA st s (cslotAddrA sl))) :
    FinHookKA st k ar th OS Fn (DelWBodyA W ct m) (DelWBodyA Wx ct m) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  refine WP.spec_mono (H s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf) ?_
  rintro r ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩
  have k := hS c ac d σ _ σ' hW.2.1 (hc ▸ hP _ _ _ _ _ D hW.1 hsl) hk hac hmem
  have st' : DelBodyInvA ct m σ' ∧ DelOwnA σ' := ⟨BodyOKA.stepA hW.2.1 k, hW.2.2.stepA k⟩
  exact ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ⟨hWn h, st'⟩, fun h => ⟨hWx h, st'⟩⟩, hRd, hRz⟩

end

/-- The IRQ-node slot of a handler cap holds `Null` or a notification cap; the current SC is an SC. -/
def IrqPrA (σ : State Unit) (c : capability.Cap) : Prop :=
  CurScA σ ∧ ∀ irq, c = .IrqHandler irq →
    ∃ ac0, getCap (Z := Unit) (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) σ = ({(ac0, σ)}, False) ∧
      (ac0 = .nullCap ∨ ∃ r b rs, ac0 = .notificationCap r b rs) ∧
      ∀ r b rs, ac0 = .notificationCap r b rs → NtfnQNeA r σ ∧
        ∀ y q, σ.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ t

/-- **`FinBodySpecCA` for an IRQ handler cap** (module docstring). -/
theorem finBodySpec_irqA {ct : ObjRef} {m : McState} : FinBodySpecCA fl4FinaliseCap .irqHandler ct m IrqPrA := by
  intro c ac d σ x σ' _ hP hk hac hmem
  obtain ⟨irq, rfl⟩ : ∃ irq, c = .IrqHandler irq := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl⟩
  have ea : ac = .irqHandlerCap (BitVec.ofNat 13 irq.val) := (show absCapA (.IrqHandler irq) = ac from hac).symm
  subst ea
  have e : fl4FinaliseCap (Z := Unit) (.irqHandlerCap (BitVec.ofNat 13 irq.val)) d =
      finaliseCap (.irqHandlerCap (BitVec.ofNat 13 irq.val)) d := by unfold fl4FinaliseCap; rfl
  rw [e] at hmem
  unfold finaliseCap at hmem
  dsimp only at hmem
  split at hmem
  · obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hmem
    have e1 : σ' = σ1 := (Prod.mk.inj h2).2
    subst e1
    obtain ⟨ac0, hg, hac0, hq⟩ := hP.2 irq rfl
    rcases deletingIrqHandler_decompA hg hac0 (fun r b rs h => (hq r b rs h).1) h1 with
      K | ⟨K, act, r, b, rs, σa, σb, ea, k1, nk, hqa, hc, k2⟩
    · exact DelStepA.ofWk hP.1 K.toDWkA (Or.inl K) K.ch
    · have hcs : CurScA σa := by
        obtain ⟨y, j, hy⟩ := hP.1
        obtain ⟨y2, h2', -⟩ := k1.sc y j hy
        exact ⟨y2, j, by rw [k1.csc]; exact h2'⟩
      exact DelStepA.ofWk hP.1 K (Or.inr act)
        (ChKA.trans k1.ch (ChKA.trans (cancelAllSignals_chA hc hcs hqa
          (ntfnBlk_nkeepA nk (hq r b rs ea).2)) k2.ch))
  · have e1 : σ' = σ := (Prod.mk.inj hmem).2
    subst e1
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun y' _ hy => ⟨y', hy, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl rfl,
      fun _ x hx => ⟨x, hx, rfl⟩, id, CtScKA.refl _ _⟩, ChKA.refl _⟩

end

end Fl4ProofsA64.P3
