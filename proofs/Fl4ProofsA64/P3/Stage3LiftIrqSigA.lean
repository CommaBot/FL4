/-
P3 (aarch64, A64-P3 Lift 1b): **the IRQ-state write of `IRQControl` issue** (`interrupt::set_irq_state(IRQ_SIGNAL, irq)`),
the signal twin of the cleanup's `set_irq_state(IRQ_INACTIVE)` (`P3/DelIrqPostA`).

`set_irq_state` is `ks_set` of `IRQ_STATE[irq]` and `mask_irq irq false` (an unmask); the spec's `setIrqState .irqSignal`
is the IRQ state at `irq` and the machine's IRQ mask. The memory side is `JStage3TA.irqWriteA` (`P3/DelIrqWriteA`), the
loop record `DelXA6` is kept by `DelXA.stepPpPA` with `ksKeep_std6A` as in `postDelHookPA`: an issue's restarted state is
the loop's record at the entry's ghost, so the issue arms reach `JStage3A` by `DelXA6G.toStage3A`.

* `setIrqSignal_specA`, `irqSigPostA`: the spec step.
* `set_irq_signalA`: the concrete write; [P] `hmask` (`mask_irq` keeps `AR`, `VcpuArchKeepsA.mask_irq`).
* `DelXA6.irqSignalA`: the loop record across the write; `hno`: no `OS` slot holds the IRQ's handler (an inactive IRQ,
  `irqInactive_noHandlerA`).
* `irqInactive_noHandlerA`: an inactive IRQ has no handler cap in `OS` (J5's `HandlersActiveA`).

Named premises: [P] `mask_irq` keeps `AR` (an argument). New module.
-/
import Fl4ProofsA64.P3.DelIrqPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The spec's IRQ state after `setIrqState .irqSignal irq`. -/
def irqSigStA (σ : State Unit) (irq : U64) : Irq → IrqState :=
  Function.update σ.interruptStates (BitVec.ofNat 13 irq.val) .irqSignal

/-- The spec's machine state after `maskInterrupt false irq`. -/
def irqUnmaskedMsA (ms : MachineState) (irq : U64) : MachineState :=
  { ms with irqMasks := Function.update ms.irqMasks (BitVec.ofNat 13 irq.val) false }

/-- The spec state after the issue's IRQ-state write: the state at `irq` signal and its mask clear. -/
def irqSigPostA (σ : State Unit) (irq : U64) : State Unit :=
  { σ with interruptStates := irqSigStA σ irq, machineState := irqUnmaskedMsA σ.machineState irq }

theorem setIrqSignal_specA (σ : State Unit) (irq : U64) :
    ((), irqSigPostA σ irq) ∈ (setIrqState (Z := Unit) .irqSignal (BitVec.ofNat 13 irq.val) σ).1 := by
  unfold setIrqState
  rw [nd_modify_bindA]
  have hm : ((), irqUnmaskedMsA σ.machineState irq) ∈
      (maskInterrupt false (BitVec.ofNat 13 irq.val) σ.machineState).1 := by
    unfold maskInterrupt irqUnmaskedMsA
    exact rfl
  have hn : (.irqSignal : IrqState) ≠ .irqInactive := by decide
  simp only [decide_eq_false hn]
  exact irqMachine_memA _ { σ with interruptStates := irqSigStA σ irq } hm

variable {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The concrete IRQ-state write of an issue** (module docstring). -/
theorem set_irq_signalA {AR : A → HwRootA → Prop} {hw : HwRootA} (s : S) (a : A) (σ : State Unit) (irq : U64)
    (hi : irq.val < 5376) (hmask : ∀ a, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (h : IrqRelA (L.mem s) (L.ksb s) σ) (hAR : AR a hw) (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hal' : ∀ j : U64, j.val < 5376 → Aligned (irqWordA (L.ksb s) j)) :
    interrupt.set_irq_state st ar s a interrupt.IRQ_SIGNAL irq ⦃ r =>
      r.1 = L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL ∧ AR r.2 hw ∧
      IrqRelA (L.mem r.1) (L.ksb r.1) (irqSigPostA σ irq) ⦄ := by
  have hs : interrupt.state_off irq = ok (irqOffA irq) := by
    unfold interrupt.state_off
    obtain ⟨v, hv, e⟩ := spec_existsA P0.Consts.layout.ks.IRQ_STATE.spec
    subst v
    simp only [lift, bind_ok, hv, irqOffA]
  have hn : (interrupt.IRQ_SIGNAL : U64) ≠ interrupt.IRQ_INACTIVE := by
    rw [interrupt.IRQ_SIGNAL, interrupt.IRQ_INACTIVE]
    decide
  unfold interrupt.set_irq_state
  simp only [hs, bind_ok, decide_eq_false hn]
  refine WP.spec_bind (obj.ks_set.spec s (irqOffA irq) interrupt.IRQ_SIGNAL) ?_
  rintro s' rfl
  refine WP.spec_bind (hmask a hAR) ?_
  rintro a' ha'
  refine (WP.spec_ok _).2 ⟨rfl, ha', ?_⟩
  have hal := hal' irq hi
  have hk : L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL) = L.ksb s :=
    (writesIn_wr (st := st) (v := interrupt.IRQ_SIGNAL) (s := s) hal).1
  change IrqRelA (L.mem (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL))
    (L.ksb (L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL)) (irqSigPostA σ irq)
  rw [hk]
  constructor
  · intro j hj
    rw [L.mem_wr _ _ _ _ hal (hal' j hj)]
    change irqSigStA σ irq (BitVec.ofNat 13 j.val) = _
    unfold irqSigStA
    by_cases e : j = irq
    · subst e; simp [irqStOfA, interrupt.IRQ_SIGNAL] <;> exact Function.update_self ..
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

/-- **An inactive IRQ has no handler cap in `OS`** (J5's `HandlersActiveA`; the issue decoder's `is_irq_active` is false). -/
theorem irqInactive_noHandlerA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {irq : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hact : L.mem s (irqWordA (L.ksb s) irq) = 0#u64) : ∀ y ∈ OS, capA st s y ≠ .IrqHandler irq := by
  intro y hy hc
  have hTr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hyG : y ∈ Z.G.chains.flatten := (hTr.lk.members y).2 ⟨hy, by rw [hc]; simp⟩
  exact (J.j5.1.2.2 y hyG irq hc).2 hact

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {m : McState} {ipa : U64}

set_option maxHeartbeats 2000000 in
/-- **The loop record across an issue's IRQ-state write** (module docstring). -/
theorem DelXA6.irqSignalA {s : S} {a : A} {σ : State Unit} {G : MdbGhostA} {irq : U64} (hi : irq.val < 5376)
    (hmask : ∀ a hw, AR a hw → ar.mask_irq a irq false ⦃ a' => AR a' hw ⦄)
    (hno : ∀ y ∈ OS, capA st s y ≠ .IrqHandler irq)
    (D : DStateA st Z.th OS s σ G)
    (X : DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ G) :
    interrupt.set_irq_state st ar s a interrupt.IRQ_SIGNAL irq ⦃ r =>
      r.1 = L.wr s (irqWordA (L.ksb s) irq) interrupt.IRQ_SIGNAL ∧ L.ksb r.1 = L.ksb s ∧ OSKeep st OS s r.1 ∧
      DStateA st Z.th OS r.1 (irqSigPostA σ irq) G ∧
      DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)) r.1 r.2
        (irqSigPostA σ irq) G ⦄ := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J, Y⟩, hPA, hZT, hBH, hCT, hFx⟩ := X
  have hirqJ : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have hAR : AR a hw := J.j.1.ar
  have hf := J.sr.ksFit
  have hal' : ∀ j : U64, j.val < 5376 → Aligned (irqWordA (L.ksb s) j) := fun j hj => by
    have := irqWordA_val hf hj
    have := J.sr.toSchedSRN.ksb_al
    show _ % 8 = 0
    omega
  refine WP.spec_mono (set_irq_signalA (ar := ar) (hw := hw) s a σ irq hi (fun a h => hmask a hw h) hirqJ hAR hf hal') ?_
  rintro r ⟨hr1, hA2, hIrq2⟩
  have w : WritesIn st s r.1 (fun b => b = irqWordA (L.ksb s) irq) := by
    rw [hr1]; exact writesIn_wr (hal' irq hi)
  obtain ⟨J', osk⟩ := J.irqWriteA hi w hno (U' := irqSigStA σ irq) (ms := irqUnmaskedMsA σ.machineState irq) rfl hIrq2 hA2
  have X' : Std6A st Z H OS Bf r.1 (irqSigPostA σ irq) :=
    ksKeep_std6A J Y D.sub osk w.1 (fun b hb off => w.mem_eq hb (fun e => off (by
      have v := irqWordA_val hf hi
      have ksz : ksSizeA = 788736 := rfl
      rw [e, v]; omega))) rfl rfl
  have D' := DelXA.stepPpPA J' X' D osk w.1 hPA hBH hCT hFx
  exact ⟨hr1, w.1, osk, D'.1, D'.2⟩

end

end

end Fl4ProofsA64.P3
