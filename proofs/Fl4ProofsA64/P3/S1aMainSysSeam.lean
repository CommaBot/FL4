import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P1.S1aSchedWrResRun

/-!
P3 (aarch64, W36 slot 2): **`SysPlace` across the step-6 system call** (the 6 → 7 seam of the main line).

* **`wrResW_os`**: the whole write set `WrResW` of the step-6 `WriteRegisters(resume)` `Send` is off every `OS` slot (the TCB words it writes are at offsets `≥ 3328`, the node words in the node region; the same three leaves as `sspW_os`).
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section wr
variable {H : Heap} {OS : Set U64}

/-- A TCB word at offset `K ∈ [224, 4096)` is off every `OS` slot. -/
theorem os_apart_tcbw (hok : HeapOK H) (hsp : SlotPlaced H OS) {u K : U64} (hu : H u = some .tcb) (hA : TcbAddr u)
    (h1 : 224 ≤ K.val) (h2 : K.val < 4096) : ∀ z ∈ OS, ¬ (z.val ≤ (wa u K).val ∧ (wa u K).val < z.val + 32) := by
  have hf := hA.fits
  have v : (wa u K).val = u.val + K.val := waV (by omega)
  exact os_apart_tcb hok hsp hu (by rw [v]; omega) (by rw [v]; omega)

/-- **`WrResW` is off every `OS` slot** (module docstring). -/
theorem wrResW_os {kb : U64} (hok : HeapOK H) (hsp : SlotPlaced H OS) (hks : HeapKsOff H kb) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    {x : BS} (hkx : bL.ksb x = kb) (hcx : (bL.cpu x).val < 128) {r t : U64}
    (hr : H r = some .tcb) (hrA : TcbAddr r) (ht : H t = some .tcb) (htA : TcbAddr t) :
    ∀ b, WrResW bst x r t b → ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
  have hf : (bL.ksb x).val + ksSizeA ≤ 2 ^ 64 := by rw [hkx]; unfold ksSizeA; omega
  have nv : ∀ o : U64, o.val < 4288 → ∀ b, b = bL.nodeAt x (bL.cpu x) o →
      kb.val + 223488 ≤ b.val ∧ b.val < kb.val + 772352 := fun o ho b eb => by
    have h := Fl4ProofsA64.P3.Sched.nodeAt_valSc hf hcx ho
    rw [hkx] at h
    have hv : b.val = kb.val + 223488 + (bL.cpu x).val * 4288 + o.val := by rw [eb]; exact h
    omega
  have tw : ∀ {u K : U64}, H u = some .tcb → TcbAddr u → 224 ≤ K.val → K.val < 4096 →
      ∀ z ∈ OS, ¬ (z.val ≤ (wa u K).val ∧ (wa u K).val < z.val + 32) :=
    fun hu hA h1 h2 => os_apart_tcbw hok hsp hu hA h1 h2
  intro b hb
  unfold WrResW at hb
  rcases hb with e | e | e | e | e | e | e | e
  · subst e; rw [stA_eq]; exact tw hr hrA (by simp) (by simp)
  · subst e; exact tw ht htA (by simp) (by simp)
  · subst e; exact tw ht htA (by simp) (by simp)
  · subst e; exact tw ht htA (by simp) (by simp)
  · subst e; unfold faultA; exact tw ht htA (by simp) (by simp)
  · subst e; rw [stA_eq]; exact tw ht htA (by simp) (by simp)
  · subst e
    exact os_apart_node hks hsp (nv _ (by simp [layout.node.SCHED_ACTION]) _ rfl).1 (nv _ (by simp [layout.node.SCHED_ACTION]) _ rfl).2
  · unfold AppendPickW at e
    rcases e with ⟨w, hw, e | e⟩ | e | e | ⟨o, hPo, ho, -, e⟩
    · have hw' : w = r ∨ w = t := by simpa using hw
      subst e; rw [nextA_eq']
      rcases hw' with rfl | rfl
      · exact tw hr hrA (by simp [nextOff]) (by simp [nextOff])
      · exact tw ht htA (by simp [nextOff]) (by simp [nextOff])
    · have hw' : w = r ∨ w = t := by simpa using hw
      subst e; rw [prevA_eq']
      rcases hw' with rfl | rfl
      · exact tw hr hrA (by simp [prevOff]) (by simp [prevOff])
      · exact tw ht htA (by simp [prevOff]) (by simp [prevOff])
    · subst e; rw [inqA_eq]; exact tw hr hrA (by simp) (by simp)
    · subst e; rw [inqA_eq]; exact tw ht htA (by simp) (by simp)
    · subst e
      exact os_apart_node hks hsp (nv _ ho _ rfl).1 (nv _ ho _ rfl).2

end wr

end

end Fl4ProofsA64.P3
