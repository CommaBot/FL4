/-
P3 (AArch64, delete hooks, contract §64 item 1): **the IRQ cleanup `PostDelHypA`** at `W ∧ DelPpTimeA`.

`objects::post_cap_deletion (IrqHandler i)` is `interrupt::deleted_irq_handler`: `set_irq_state i IRQ_INACTIVE`
(`ks_set` of `IRQ_STATE[i]`, `mask_irq i true`) and `irq_free i`. The spec side is `setIrqState .irqInactive` (the
IRQ state at `i` and the machine's IRQ mask). The memory side is `JStage3TA.irqWriteA` (`P3/DelIrqWriteA`); the arch
side keeps the arch relation and the clock relation by `DelArchA`'s `arIrqMask` / `arIrqFree` / `clockIrqMask` /
`clockIrqFree` (the two time fields are untouched by the IRQ mask, `clockFr`).

* **`setIrqInactive_refinesA`**: the concrete IRQ-state write and its spec step.
* **`postDelHookA`**: `PostDelHypA` at `W = DelJWQA s0 (DelXA6 …) ∧ DelPpTimeA`.

Named premises: [P] `DelArchA` (its IRQ fields). No new premise. New module.
-/
import Fl4ProofsA64.P3.DelIrqWriteA
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.IrqInvokePerformA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The spec's IRQ state after `setIrqState .irqInactive irq`. -/
def irqInactiveStA (σ : State Unit) (irq : U64) : Irq → IrqState :=
  Function.update σ.interruptStates (BitVec.ofNat 13 irq.val) .irqInactive

/-- The spec's machine state after `maskInterrupt true irq`. -/
def irqMaskedMsA (ms : MachineState) (irq : U64) : MachineState :=
  { ms with irqMasks := Function.update ms.irqMasks (BitVec.ofNat 13 irq.val) true }

/-- The spec state after the cleanup: the IRQ state at `irq` inactive and its mask set. -/
def irqPostStA (σ : State Unit) (irq : U64) : State Unit :=
  { σ with interruptStates := irqInactiveStA σ irq, machineState := irqMaskedMsA σ.machineState irq }

/-- **The IRQ-state write of the cleanup, and its spec step.** -/
theorem setIrqInactive_specA (σ : State Unit) (irq : U64) :
    ((), irqPostStA σ irq) ∈ (postCapDeletion (Z := Unit) (absCapA (.IrqHandler irq)) σ).1 := by
  show ((), irqPostStA σ irq) ∈ (setIrqState (Z := Unit) .irqInactive (BitVec.ofNat 13 irq.val) σ).1
  unfold setIrqState
  rw [nd_modify_bindA]
  have hm : ((), irqMaskedMsA σ.machineState irq) ∈
      (maskInterrupt true (BitVec.ofNat 13 irq.val) σ.machineState).1 := by
    unfold maskInterrupt irqMaskedMsA
    exact rfl
  simp only [decide_true]
  exact irqMachine_memA _ { σ with interruptStates := irqInactiveStA σ irq } hm

variable {ar : machine.Arch A}

/-- **The concrete cleanup of an IRQ handler** (module docstring). -/
theorem deletedIrqHandler_refinesA {AR : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (Da : DelArchA st ar AR Clock) {hw : HwRootA} (s : S) (a : A) (σ : State Unit) (irq : U64) (hi : irq.val < 5376)
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hAR : AR a hw) (hCl : Clock a σ.machineState)
    (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (hal' : ∀ j : U64, j.val < 5376 → Aligned (irqWordA (L.ksb s) j)) :
    interrupt.deleted_irq_handler st ar s a irq ⦃ r =>
      r.1 = L.wr s (irqWordA (L.ksb s) irq) 0#u64 ∧ AR r.2 hw ∧ Clock r.2 (irqMaskedMsA σ.machineState irq) ∧
      IrqRelA (L.mem r.1) (L.ksb r.1) (irqPostStA σ irq) ⦄ := by
  have hs : interrupt.state_off irq = ok (irqOffA irq) := by
    unfold interrupt.state_off
    obtain ⟨v, hv, e⟩ := spec_existsA P0.Consts.layout.ks.IRQ_STATE.spec
    subst v
    simp only [lift, bind_ok, hv, irqOffA]
  have h0 : (interrupt.IRQ_INACTIVE : U64) = 0#u64 := by rw [interrupt.IRQ_INACTIVE]
  have hset : interrupt.set_irq_state st ar s a interrupt.IRQ_INACTIVE irq ⦃ r =>
      r.1 = L.wr s (wa (L.ksb s) (irqOffA irq)) interrupt.IRQ_INACTIVE ∧ AR r.2 hw ∧ Clock r.2 σ.machineState ⦄ := by
    unfold interrupt.set_irq_state
    simp only [hs, bind_ok]
    refine WP.spec_bind (obj.ks_set.spec s (irqOffA irq) interrupt.IRQ_INACTIVE) ?_
    rintro s1 rfl
    refine WP.spec_bind (WP.spec_and (Da.arIrqMask a hw irq _ hAR) (Da.clockIrqMask a σ.machineState irq _ hCl)) ?_
    rintro a1 ⟨hA1, hC1⟩
    exact (WP.spec_ok _).2 ⟨rfl, hA1, hC1⟩
  unfold interrupt.deleted_irq_handler
  refine WP.spec_bind hset ?_
  rintro ⟨s1, a1⟩ ⟨rfl, hA1, hC1⟩
  refine WP.spec_bind (WP.spec_and (Da.arIrqFree a1 hw irq hA1) (Da.clockIrqFree a1 σ.machineState irq hC1)) ?_
  rintro a2 ⟨hA2, hC2⟩
  refine (WP.spec_ok _).2 ⟨by rw [h0]; rfl, hA2, Da.clockFr _ _ _ hC2 rfl rfl, ?_⟩
  have hal := hal' irq hi
  have hk : L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_INACTIVE) = L.ksb s :=
    (writesIn_wr (st := st) (v := interrupt.IRQ_INACTIVE) (s := s) hal).1
  change IrqRelA (L.mem (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_INACTIVE))
    (L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_INACTIVE)) (irqPostStA σ irq)
  rw [hk]
  constructor
  · intro j hj
    rw [L.mem_wr _ _ _ _ hal (hal' j hj)]
    change irqInactiveStA σ irq (BitVec.ofNat 13 j.val) = _
    unfold irqInactiveStA
    by_cases e : j = irq
    · subst e; simp [irqStOfA, h0] <;> exact Function.update_self ..
    · have en : irqWordA (L.ksb s) j ≠ irqWordA (L.ksb s) irq := by
        intro eq
        apply e
        apply UScalar.eq_of_val_eq
        have q := congrArg (fun u : U64 => u.val) eq
        rw [irqWordA_val hf hj, irqWordA_val hf hi] at q
        omega
      have ei : BitVec.ofNat 13 j.val ≠ BitVec.ofNat 13 irq.val := by
        intro eq
        apply e
        apply UScalar.eq_of_val_eq
        have q := congrArg BitVec.toNat eq
        have h1 : j.val < 2 ^ 13 := by omega
        have h2 : irq.val < 2 ^ 13 := by omega
        change j.val % 2 ^ 13 = irq.val % 2 ^ 13 at q
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at q
      exact (Function.update_of_ne ei _ _).trans (by rw [if_neg (Ne.symm en)]; exact h.st j hj)
  · exact h.node
  · exact h.nodeHi

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 2000000 in
/-- **`PostDelHypA` for the deletion loop** (module docstring), with `Φ`. -/
theorem postDelHookPA [J7PpA st J7] [J7PpKA st J7] {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop}
    (hΦ : KsKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n J7 Φ) (Da : DelArchA st ar AR Clock) (s0 : S) :
    PostDelHypA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) J7) s a σ G ∧
        DelPpTimeA Clock a σ) := by
  intro s a σ G cl D W hcl hnn hwf hno
  have hirq : ∃ irq, cl = .IrqHandler irq := by
    cases cl <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hnn | (simp only [CleanCapA] at hcl)
  obtain ⟨irq, rfl⟩ := hirq
  obtain ⟨⟨hkc, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, -, hBH, hCt, hFx⟩, hT⟩ := W
  have hi : irq.val < 5376 := hwf
  have hno' := hno irq rfl
  have hirqJ : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have hAR : AR a hw := J.j.1.ar
  have hf := J.sr.ksFit
  have hal' : ∀ j : U64, j.val < 5376 → Aligned (irqWordA (L.ksb s) j) := fun j hj => by
    have := irqWordA_val hf hj
    have := J.sr.toSchedSRN.ksb_al
    show _ % 8 = 0
    omega
  have e : objects.post_cap_deletion st ar s a (.IrqHandler irq) = interrupt.deleted_irq_handler st ar s a irq := by
    unfold objects.post_cap_deletion; rfl
  rw [e]
  refine WP.spec_mono (deletedIrqHandler_refinesA Da s a σ irq hi hirqJ hAR hT.2.1 hf hal') ?_
  rintro r ⟨hr1, hA2, hC2, hIrq2⟩
  have w : WritesIn st s r.1 (fun b => b = irqWordA (L.ksb s) irq) := by
    rw [hr1]; exact writesIn_wr (hal' irq hi)
  obtain ⟨J', osk⟩ := J.irqWriteA hi w hno' (U' := irqInactiveStA σ irq) (ms := irqMaskedMsA σ.machineState irq) rfl hIrq2 hA2
  have X' : Φ Bf r.1 (irqPostStA σ irq) := hΦ J X D.sub osk w.1 (fun b hb off => w.mem_eq hb (fun e => off (by
    have v := irqWordA_val hf hi
    have ksz : ksSizeA = 788736 := rfl
    rw [e, v]; omega))) rfl rfl
  have D' := DelXA.stepPpPA J' X' D osk w.1 hPA hBH hCt hFx
  exact ⟨fun y hy => osk.capA hy, _, setIrqInactive_specA σ irq, D'.1,
    ⟨⟨hkc.writes w, D'.2⟩, hT.1, hC2, hT.2.2.1, hT.2.2.2⟩⟩

/-- **`PostDelHypA` for the deletion loop** (module docstring). -/
theorem postDelHookA {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)] [J7PpKA st (J7LA st R7)]
    (Da : DelArchA st ar AR Clock) (s0 : S) :
    PostDelHypA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st R7)) s a σ G ∧
        DelPpTimeA Clock a σ) :=
  postDelHookPA ksKeep_std6A Da s0

end

end

end Fl4ProofsA64.P3
