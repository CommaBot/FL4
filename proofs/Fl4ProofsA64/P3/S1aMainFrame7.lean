import Fl4ProofsA64.P3.S1aMainChain
import Fl4ProofsA64.P3.S1aRunUser2
import Fl4ProofsA64.P1.S1aSchedWrResRun
import Fl4ProofsA64.P1.S1aSchedWrRegs2
import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P2.FootTimerSet

/-!
P3 (aarch64, W36 slot 5, for slot 2): **the main line's step 7: transports over the user step and the `FAULT_IP` write**.
* `wr6_keep_omega`: the user registers (`UsrAW []`) and then `WrResW` keep every word of `Ω`;
* `BoundInv.wrFip`, `SCin.wrFip`, `SCq.wrFip`, `SgOK.wrFip`: the `FAULT_IP` write of a TCB keeps them.
Premises: hypotheses only. No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

variable {T Cs Ω Ac Sg : Set U64} {H : Heap} {y s z : BS} {Q : U64 → U64 → List U64} {R : U64 → List U64}
  {r t v : U64}

private theorem fipA (r : U64) : Endp.regA r layout.reg.FAULT_IP = wa r 528#u64 := by
  apply UScalar.eq_of_val_eq
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
  simp [U64.size_def, U64.numBits]

/-- The user step's registers and then `WrResW` write TCB and node words only. -/
theorem wr6_keep_omega {rl : List (U64 × U64)} (h : SchedQueuesInv bst T Cs Ω H s Q R) (hr : r ∈ T) (ht : t ∈ T)
    (hrl : ∀ q ∈ rl, q.1.val < 37) (wU : WritesIn bst y s (UsrAW [] rl r)) (wz : WritesIn bst s z (WrResW bst s r t)) :
    ∀ b ∈ Ω, bL.mem z b = bL.mem y b := by
  intro b hb
  have ho := h.omega b hb
  have hN := h.nodes _ h.cur
  have hmem : ∀ x ∈ [r, t], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have fr : ∀ K : U64, K.val < 4096 → wa r K ≠ b := fun K hK e =>
    out_ne_field ho hr (h.tcbs r hr) hK (congrArg UScalar.val e)
  have ft : ∀ K : U64, K.val < 4096 → wa t K ≠ b := fun K hK e =>
    out_ne_field ho ht (h.tcbs t ht) hK (congrArg UScalar.val e)
  have rg : ∀ i : U64, i.val < 37 → b ≠ Endp.regA r i := by
    intro i hi e
    have := Endp.regA_val (h.tcbs r hr) (i := i) hi
    have := congrArg UScalar.val e
    have := ho.2.1 r hr
    omega
  have eU : bL.mem s b = bL.mem y b := by
    refine wU.mem_eq ho.1 ?_
    rintro (⟨q, hq, -⟩ | ⟨q, hq, e⟩ | e)
    · simp at hq
    · exact rg _ (hrl q hq) e
    · exact rg _ (by simp [layout.reg.FAULT_IP]) e
  rw [← eU]
  refine wz.mem_eq ho.1 ?_
  rintro (e | e | e | e | e | e | e | w)
  · exact fr 3328#u64 (by simp) (by rw [e, stA_eq])
  · exact ft 528#u64 (by simp) e.symm
  · exact ft 504#u64 (by simp) e.symm
  · exact ft 512#u64 (by simp) e.symm
  · exact ft 3376#u64 (by simp) e.symm
  · exact ft 3328#u64 (by simp) (by rw [e, stA_eq])
  · have := ho.2.2 _ h.cur; rw [e, nodeAt_val hN (by simp [layout.node.SCHED_ACTION])] at this
    simp [layout.node.SCHED_ACTION] at this
  · rcases w with ⟨x, hx, e | e⟩ | e | e | ⟨o, -, hlt, -, e⟩
    · have := nextA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
    · have := prevA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
    · have := ho.2.1 r hr; rw [e, inqA_val (h.tcbs r hr)] at this; omega
    · have := ho.2.1 t ht; rw [e, inqA_val (h.tcbs t ht)] at this; omega
    · have := ho.2.2 _ h.cur; rw [e, nodeAt_val hN hlt] at this; omega

/-- A word of `Ω` is kept by the `FAULT_IP` write. -/
private theorem fip_omega (h : SchedQueuesInv bst T Cs Ω H s Q R) (hr : r ∈ T) :
    ∀ b ∈ Ω, bL.mem (bL.wr s (Endp.regA r layout.reg.FAULT_IP) v) b = bL.mem s b := by
  intro b hb
  have ho := h.omega b hb
  rw [fipA]
  exact bL.mem_wr_ne (field_aligned (h.tcbs r hr) (by simp) (by simp)) ho.1
    (out_ne_field ho hr (h.tcbs r hr) (by simp))

/-- `BoundInv` after the `FAULT_IP` write of a TCB. -/
theorem BoundInv.wrFip (h : SchedQueuesInv bst T Cs Ω H s Q R) (hB : BoundInv bst T Ac s) (hr : r ∈ T) :
    BoundInv bst T Ac (bL.wr s (Endp.regA r layout.reg.FAULT_IP) v) := by
  rw [fipA]
  have hN := h.nodes _ h.cur
  have hta := h.tcbs r hr
  have ha : Aligned (wa r 528#u64) := field_aligned hta (by simp) (by simp)
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem (bL.wr s (wa r 528#u64) v) (bL.nodeAt (bL.wr s (wa r 528#u64) v) (bL.cpu (bL.wr s (wa r 528#u64) v)) o) =
        bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o h1 h2 => by
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      exact bL.mem_wr_ne ha (nodeAt_aligned hN h1 h2)
        (fun e => node_ne_field hN h1 hr hta (by simp) (UScalar.eq_of_val_eq e).symm)
  have fl : ∀ x ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      bL.mem (bL.wr s (wa r 528#u64) v) (wa x K) = bL.mem s (wa x K) := fun x hx K h1 h2 h3 =>
    bL.mem_wr_ne ha (field_aligned (h.tcbs x hx) h1 h2) (fun e => field_ne hta (h.tcbs x hx) (by simp) h1
      (fun _ e' => h3 (by simpa using e'.symm)) (UScalar.eq_of_val_eq e))
  refine hB.keep (fun x hx => fl x hx _ (by simp) (by simp) (by simp))
    (fun x hx => by rw [inqA_eq]; exact fl x hx _ (by simp) (by simp) (by simp))
    (nd _ (by rw [act_val]; omega) (by rw [act_val])) (nd _ (by rw [curth0]; omega) (by rw [curth0]))
    (nd _ (by rw [idle8]; omega) (by rw [idle8]))
    (fun x hx => by rw [stA_eq]; exact fl x hx _ (by simp) (by simp) (by simp)) h.curT h.idleT

/-- `SCin` after the `FAULT_IP` write of a TCB. -/
theorem SCin.wrFip {sc : obj.Sc} {zt : Nat} (h : SchedQueuesInv bst T Cs Ω H s Q R) (hr : r ∈ T)
    (hS : SCin bst s Ω sc zt) : SCin bst (bL.wr s (Endp.regA r layout.reg.FAULT_IP) v) Ω sc zt :=
  hS.agree (fip_omega h hr)

/-- `SCq` after the `FAULT_IP` write of a TCB. -/
theorem SCq.wrFip {sc : obj.Sc} {zt : Nat} (h : SchedQueuesInv bst T Cs Ω H s Q R) (hr : r ∈ T)
    (hS : SCq bst s Ω sc zt) : SCq bst (bL.wr s (Endp.regA r layout.reg.FAULT_IP) v) Ω sc zt :=
  Fl4ProofsA64.P2.SCq.agree hS (fip_omega h hr)

/-- `SgOK` after any write. -/
theorem SgOK.wrFip {a : U64} (hS : SgOK bst Ω Sg s) : SgOK bst Ω Sg (bL.wr s a v) :=
  hS.ksb' (bL.ksb_wr _ _ _)

end Fl4ProofsA64.P3
