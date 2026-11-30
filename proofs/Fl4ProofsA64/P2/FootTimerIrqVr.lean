/-
# P2 (AArch64 local timer): `set_vm_root`'s read set for the timer interrupt's round-robin switch

The round-robin case of an accepted timer interrupt (`P2/FootTimerIrqRG.lean`, generated) switches back to the
current thread `t` (`switch_to_thread t`), so it runs `set_vm_root t`. On x86_64 that read set is `RdVm` (the
VTABLE slot, the kernel root word, the ASID table); AArch64's `set_vm_root` also reads `t`'s bound-VCPU word
(TCB offset 3664), its `HIGH_VSPACE` slot (offsets 192 / 200), its `STATE` and `RUN_VCPU` (3672), and, for a
nonzero `RUN_VCPU`, the guest's words. Its read set is P2-A64's `VmRootR` (`P2/AccessVmRoot.lean`).

`irq_vmRootR`: at a state `X` (the `schedule` state of the round-robin walk) with the entry state's kernel base,
the entry state's ASID table words and `RUN_VCPU(t) = 0`, `VmRootR R X t` holds once `R` holds `t`'s six TCB
words, the kernel root word and the ASID words (`TabRd`) of the entry state `s`. The word off them is this core's
`CUR_TIME` node word (`node_ne_field` for `t`'s TCB words; the kernel root word and the ASID words are `Ω`
words, outside the nodes: P1's `SgOK.ksΩ` and `AsidOff`). It is P2-A64's `vmRootR_of` (`P2/AccessVmTail.lean`)
with these facts supplied.

No named premises (the caller's `AsidOff` [J] and `RUN_VCPU(t) = 0` [J] are hypotheses here).
-/
import Fl4ProofsA64.P2.FootTimerIrqRSt
import Fl4ProofsA64.P2.AccessVmTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.PathObl (VmRootR TabRd VmRdW vmRootR_of AsidOff vtA_eq hvA_eq wadd_wadd)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R : U64 → Prop}

/-- **`set_vm_root t`'s read set at `X`** for a thread running no VCPU (module docstring). -/
theorem irq_vmRootR {T Cs Ω Sg : Set U64} {s X : S} {t : U64}
    (hT : TcbPlaced T) (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs)
    (hΩ : ∀ b ∈ Ω, OutsideObjs st T Cs s b) (hkrΩ : krA (L := L) s ∈ Ω) (hAs : AsidOff (L := L) Ω Sg s)
    (kX : L.ksb X = L.ksb s)
    (eAt : ∀ hi : U64, hi.val < 128 → L.mem X (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi))
    (hrv : L.mem X (runVcpuA t) = 0#u64)
    (rvc : R (vcA t)) (rvt : R (vtA t) ∧ R (core.num.U64.wrapping_add (vtA t) 8#u64))
    (rhv : R (hvA t) ∧ R (core.num.U64.wrapping_add (hvA t) 8#u64)) (rst : R (stA t)) (rrv : R (runVcpuA t))
    (hKr : R (krA (L := L) s)) (hTab : TabRd (L := L) R s) :
    VmRootR (L := L) R X t := by
  have ht' := hT t ht
  have hct : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
  have hv8 : core.num.U64.wrapping_add (vtA t) 8#u64 = core.num.U64.wrapping_add t 40#u64 := by
    rw [vtA_eq]; exact wadd_wadd ht' (by simp) (by simp) (by simp)
  have hh8 : core.num.U64.wrapping_add (hvA t) 8#u64 = core.num.U64.wrapping_add t 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd ht' (by simp) (by simp) (by simp)
  have kr : krA (L := L) X = krA (L := L) s := by unfold krA; rw [kX]
  -- every word read: aligned, in `R`, and not this core's `CUR_TIME` node word
  have fT : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → R (core.num.U64.wrapping_add t K) →
      Aligned (core.num.U64.wrapping_add t K) ∧ R (core.num.U64.wrapping_add t K) ∧
        L.nodeAt s (L.cpu s) layout.node.CUR_TIME ≠ core.num.U64.wrapping_add t K :=
    fun K h1 h2 hr => ⟨field_aligned ht' h1 h2, hr, node_ne_field hN hct ht ht' h1⟩
  have fΩ : ∀ b ∈ Ω, R b → Aligned b ∧ R b ∧ L.nodeAt s (L.cpu s) layout.node.CUR_TIME ≠ b :=
    fun b hb hr => ⟨(hΩ b hb).1, hr, fun e => out_ne_node (hΩ b hb) hcC hN hct (congrArg UScalar.val e)⟩
  have hRd : ∀ b, VmRdW (L := L) X t b →
      Aligned b ∧ R b ∧ L.nodeAt s (L.cpu s) layout.node.CUR_TIME ≠ b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact fT 3664#u64 (by simp) (by simp) rvc
    · have h1 := rvt.1
      rw [vtA_eq] at h1 ⊢
      exact fT 32#u64 (by simp) (by simp) h1
    · have h1 := rvt.2
      rw [hv8] at h1 ⊢
      exact fT 40#u64 (by simp) (by simp) h1
    · have h1 := rhv.1
      rw [hvA_eq] at h1 ⊢
      exact fT 192#u64 (by simp) (by simp) h1
    · have h1 := rhv.2
      rw [hh8] at h1 ⊢
      exact fT 200#u64 (by simp) (by simp) h1
    · rw [kr]; exact fΩ _ hkrΩ hKr
    · have h1 := rst
      rw [stA_eq] at h1 ⊢
      exact fT 3328#u64 (by simp) (by simp) h1
    · exact fT 3672#u64 (by simp) (by simp) rrv
    · rw [kX]
      exact fΩ _ (hAs hi hhi).1 (hTab hi hhi).1
    · rw [kX] at hne0 ⊢
      rw [eAt hi hhi] at hne0 ⊢
      exact fΩ _ ((hAs hi hhi).2.2 hne0 lo hlo).1 ((hTab hi hhi).2 lo hlo hne0)
  exact vmRootR_of hrv ⟨nodeAt_aligned hN hct (by simp [layout.node.CUR_TIME]), fun b hb => (hRd b hb).2.2⟩
    fun b hb => ⟨(hRd b hb).1, (hRd b hb).2.1⟩

end

end Fl4ProofsA64.P2
