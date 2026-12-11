import Fl4ProofsA64.P3.S1aMainRun10
import Fl4ProofsA64.P3.S1aSendWakeStep
import Fl4ProofsA64.P3.S1aMainSysSeam

/-!
P3 (aarch64, W36 slot 5): **the words the user step and `SendStepW` (entry 11) write, as places** (leaf of `main_run_11_exit`): off every `OS` slot, off a node word. Hypotheses only. No [S]/[J].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P3.Endp

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A saved-register word of a TCB is a TCB word at offset `[256, 4096)`. -/
theorem regA_K {r i : U64} (hr : TcbAddr r) (hi : i.val < 37) : ∃ K : U64, 256 ≤ K.val ∧ K.val < 4096 ∧ Endp.regA r i = wa r K := by
  obtain ⟨K, hK, ek⟩ := regA_field hr hi
  refine ⟨K, ?_, hK, ek⟩
  have h1 := Endp.regA_val hr hi
  rw [ek, field_val hr hK] at h1
  omega

/-- **The words of `t`'s state, `send_ipc`'s wake**: TCB words of `t` or `r` at offsets `[224, 4096)`, the two endpoint words, the scheduler action. -/
theorem sendW_cls {x : BS} {e r t b : U64} (hr : TcbAddr r) (ht : TcbAddr t) (w : b = stA t ∨ SendIpcW bst x e r b) :
    (∃ K : U64, 224 ≤ K.val ∧ K.val < 4096 ∧ (b = wa t K ∨ b = wa r K)) ∨ b = epHeadA e ∨ b = epTSA e ∨
      b = bL.nodeAt x (bL.cpu x) layout.node.SCHED_ACTION := by
  have rg : ∀ i : U64, i.val < 37 → b.val = (Endp.regA r i).val → ∃ K : U64, 224 ≤ K.val ∧ K.val < 4096 ∧ (b = wa t K ∨ b = wa r K) :=
    fun i hi hv => by
      obtain ⟨K, h1, h2, ek⟩ := regA_K hr hi
      exact ⟨K, by omega, h2, Or.inr (UScalar.eq_of_val_eq (by rw [hv, ek]))⟩
  rcases w with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨3328#u64, by simp, by simp, Or.inl (h.trans (stA_eq t))⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with ⟨reg, -, hv⟩ | h | h
    · exact Or.inl (rg _ (regIdxA_lt reg) hv)
    · exact Or.inl (rg layout.reg.MSG_INFO (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (by rw [h]))
    · exact Or.inl (rg layout.reg.BADGE (by simp [layout.reg.BADGE, layout.reg.X0]) (by rw [h]))
  · exact Or.inl ⟨nextOff .Ep, by simp [nextOff], by simp [nextOff], Or.inr (h.trans (nextA_eq' _ _))⟩
  · exact Or.inl ⟨prevOff .Ep, by simp [prevOff], by simp [prevOff], Or.inr (h.trans (prevA_eq' _ _))⟩
  · exact Or.inl ⟨3328#u64, by simp, by simp, Or.inr (h.trans (stA_eq r))⟩
  · exact Or.inr (Or.inr (Or.inr h))

/-- **`SendStepW` is off every `OS` slot** (the TCB words at `≥ 224`, the endpoint object, the node block; `schedule`'s words by `wrResW_os`). -/
theorem sendStep_os {H : Heap} {OS : Set U64} {kb : U64} (hok : HeapOK H) (hsp : SlotPlaced H OS) (hks : HeapKsOff H kb)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) {x : BS} (hkx : bL.ksb x = kb) (hcx : (bL.cpu x).val < 128) {e r t : U64}
    (hr : H r = some .tcb) (hrA : TcbAddr r) (ht : H t = some .tcb) (htA : TcbAddr t) (hE : EpPlaced H.tcbs e) (he : H e = some .ep) :
    ∀ b, SendStepW x e r t b → ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
  have W := wrResW_os hok hsp hks hkw hkx hcx ht htA hr hrA
  intro b hb
  by_cases hA : AppendPickW bst x t r b
  · exact W b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hA)))))))
  have hb' : b = stA t ∨ SendIpcW bst x e r b := by
    rcases hb with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h hA]
  have vh := epHeadA_val (ep := e)
  have vt := epTSA_val hE
  rcases sendW_cls hrA htA hb' with ⟨K, h1, h2, h | h⟩ | h | h | h
  · rw [h]; exact os_apart_tcbw hok hsp ht htA h1 h2
  · rw [h]; exact os_apart_tcbw hok hsp hr hrA h1 h2
  · rw [h]; exact os_apart_ep hok hsp he (by omega) (by omega)
  · rw [h]; exact os_apart_ep hok hsp he (by omega) (by omega)
  · exact W b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- A node word off the written ones: `SendStepW` does not write it. -/
theorem node_not_send {T : Set U64} {x : BS} {e r t o : U64} (hN : NodePlaced bst T x (bL.cpu x)) (hT : TcbPlaced T)
    (hr : r ∈ T) (ht : t ∈ T) (ho : o.val < 136) (hne : o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128)
    (hsa : o.val ≠ layout.node.SCHED_ACTION.val)
    (hEn : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ epHeadA e ∧ bL.nodeAt x (bL.cpu x) o ≠ epTSA e) :
    ¬ SendStepW x e r t (bL.nodeAt x (bL.cpu x) o) := by
  have ho' : o.val < 4288 := by omega
  have hmem : ∀ y ∈ [t, r], y ∈ T := by
    intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
  rintro (h | h | h)
  · rw [stA_eq] at h; exact node_ne_field hN ho' ht (hT t ht) (by simp) h
  · rcases sendW_cls (hT r hr) (hT t ht) (Or.inr h) with ⟨K, h1, h2, h' | h'⟩ | h' | h' | h'
    · exact node_ne_field hN ho' ht (hT t ht) h2 h'
    · exact node_ne_field hN ho' hr (hT r hr) h2 h'
    · exact (hEn o ho').1 h'
    · exact (hEn o ho').2 h'
    · exact nodeAt_ne hN ho' (by simp [layout.node.SCHED_ACTION]) hsa h'
  · rcases h with ⟨y, hy, e | e⟩ | e | e | ⟨o', hp, hlt, -, e⟩
    · exact nodeAt_ne_nextA hN ho' (hmem y hy) (hT y (hmem y hy)) _ e
    · exact nodeAt_ne_prevA hN ho' (hmem y hy) (hT y (hmem y hy)) _ e
    · exact inqA_ne_nodeAt hN ho' ht (hT t ht) e.symm
    · exact inqA_ne_nodeAt hN ho' hr (hT r hr) e.symm
    · exact nodeAt_ne hN ho' hlt (by omega) e

/-- A node word is no saved-register word of a TCB of `T`: the user step does not write it. -/
theorem node_not_usr {T : Set U64} {y : BS} {c o : U64} {rl : List (U64 × U64)} (hN : NodePlaced bst T y (bL.cpu y)) (ho : o.val < 4288)
    (hc : c ∈ T) (hca : TcbAddr c) (hrl : ∀ q ∈ rl, q.1.val < 37) : ¬ UsrAW [] rl c (bL.nodeAt y (bL.cpu y) o) := by
  have f : ∀ i : U64, i.val < 37 → bL.nodeAt y (bL.cpu y) o ≠ Endp.regA c i := fun i hi e => by
    obtain ⟨K, -, hK, ek⟩ := regA_K hca hi
    exact node_ne_field hN ho hc hca hK (e.trans ek)
  rintro (⟨q, hq, -⟩ | ⟨q, hq, e⟩ | e)
  · exact List.not_mem_nil hq
  · exact f _ (hrl q hq) e
  · exact f _ (by simp [layout.reg.FAULT_IP]) e

end

end Fl4ProofsA64.P3.Wit
