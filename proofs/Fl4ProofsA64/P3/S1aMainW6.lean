import Fl4ProofsA64.P3.S1aRunUser2
import Fl4ProofsA64.P1.S1aSchedWrResRun
import Fl4ProofsA64.P1.QueueCallers

/-!
P3 (aarch64, W36 slot 2): **the words step 6 does not write** (`wr6_keep_words`).

The write set of step 6 is `UsrAW [] rl r` (the user step's saved registers of the root thread `r` and the prefix's `FAULT_IP`) followed by `WrResW` (`TCBWriteRegisters(resume)`).
Both are words of `r`/`t` at the offsets `W6Off` (saved registers `256 .. 552`, `STATE` `3328`, `FAULT` `3376`, the scheduler links `3480`, `3488`, `IN_QUEUES` `3592`) or words of the core's node at `W6NOff`
(`0`, `SCHED_ACTION` `16`, `120`, `128` and the ready-queue area from `136`).
`wr6_keep_words` reads this off: a word of `r` or `t` at an offset outside `W6Off`, and a node word below `136` outside `W6NOff`, is the same before the step and after it.

Premises: hypotheses only (`TcbAddr`, `NodePlaced`, the two write sets). No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The TCB offsets step 6 may write. -/
def W6Off (k : Nat) : Prop := (256 ≤ k ∧ k < 552) ∨ k = 3328 ∨ k = 3376 ∨ k = 3480 ∨ k = 3488 ∨ k = 3592

/-- The node offsets step 6 may write. -/
def W6NOff (o : Nat) : Prop := o = 0 ∨ o = 16 ∨ o = 120 ∨ o = 128 ∨ 136 ≤ o

/-- **`WrResW` is words of `r`, `t` at `W6Off` or node words at `W6NOff`.** -/
theorem WrResW.shape {s : BS} {r t b : U64} (hr : TcbAddr r) (ht : TcbAddr t) (w : WrResW bst s r t b) :
    (∃ u, (u = r ∨ u = t) ∧ ∃ k : Nat, W6Off k ∧ b.val = u.val + k) ∨
      ∃ o : U64, W6NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt s (bL.cpu s) o := by
  have vr : ∀ K : U64, K.val < 4096 → (wa r K).val = r.val + K.val := fun K hK => field_val hr hK
  have vt : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val ht hK
  have e3328 : ∀ u : U64, TcbAddr u → (stA u).val = u.val + 3328 := fun u hu => by rw [stA_eq, field_val hu (by simp)]; simp
  rcases w with e | e | e | e | e | e | e | e
  · left; exact ⟨r, Or.inl rfl, 3328, by simp [W6Off], by rw [e, e3328 r hr]⟩
  · left; refine ⟨t, Or.inr rfl, 528, by simp [W6Off], ?_⟩; rw [e, vt _ (by simp)]; simp
  · left; refine ⟨t, Or.inr rfl, 504, by simp [W6Off], ?_⟩; rw [e, vt _ (by simp)]; simp
  · left; refine ⟨t, Or.inr rfl, 512, by simp [W6Off], ?_⟩; rw [e, vt _ (by simp)]; simp
  · left; refine ⟨t, Or.inr rfl, 3376, by simp [W6Off], ?_⟩; rw [e]; unfold faultA; rw [vt _ (by simp)]; simp
  · left; exact ⟨t, Or.inr rfl, 3328, by simp [W6Off], by rw [e, e3328 t ht]⟩
  · right; exact ⟨layout.node.SCHED_ACTION, by simp [W6NOff, layout.node.SCHED_ACTION], by simp [layout.node.SCHED_ACTION], e⟩
  · rcases e with ⟨x, hx, e | e⟩ | e | e | ⟨o, hP, ho, -, e⟩
    · left
      have hx' : x = r ∨ x = t := by simpa using hx
      refine ⟨x, hx', 3480, by simp [W6Off], ?_⟩
      rw [e]
      rcases hx' with rfl | rfl
      · rw [nextA_val hr]; simp [nextOff]
      · rw [nextA_val ht]; simp [nextOff]
    · left
      have hx' : x = r ∨ x = t := by simpa using hx
      refine ⟨x, hx', 3488, by simp [W6Off], ?_⟩
      rw [e]
      rcases hx' with rfl | rfl
      · rw [prevA_val hr]; simp [prevOff]
      · rw [prevA_val ht]; simp [prevOff]
    · left; exact ⟨r, Or.inl rfl, 3592, by simp [W6Off], by rw [e, inqA_val hr]⟩
    · left; exact ⟨t, Or.inr rfl, 3592, by simp [W6Off], by rw [e, inqA_val ht]⟩
    · right
      refine ⟨o, ?_, ho, e⟩
      rcases hP with h | h | h | h | h <;> simp [W6NOff, h]

/-- **The user step's words are saved registers of `r`** (`UsrAW [] rl r`, every register below `37`). -/
theorem UsrAW.shape {r b : U64} (hr : TcbAddr r) {rl : List (U64 × U64)} (hrl : ∀ q ∈ rl, q.1.val < 37)
    (w : UsrAW [] rl r b) : ∃ k : Nat, W6Off k ∧ b.val = r.val + k := by
  rcases w with ⟨p, hp, -⟩ | ⟨q, hq, e⟩ | e
  · exact absurd hp List.not_mem_nil
  · have h37 := hrl q hq
    have := Endp.regA_val hr (i := q.1) h37
    exact ⟨256 + 8 * q.1.val, by unfold W6Off; omega, by rw [e, this]; omega⟩
  · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    have := Endp.regA_val hr (i := layout.reg.FAULT_IP) (by omega)
    exact ⟨256 + 8 * 34, by unfold W6Off; omega, by rw [e, this, h34]⟩

/-- **A word of `r` or `t` outside `W6Off` is not a step-6 write; a node word below `136` outside `W6NOff` is not one either.** -/
theorem wr6_keep_words {T : Set U64} {y s z : BS} {r t : U64} {rl : List (U64 × U64)}
    (hrT : r ∈ T) (htT : t ∈ T) (hr : TcbAddr r) (ht : TcbAddr t) (hne : t.val ≠ r.val) (hrl : ∀ q ∈ rl, q.1.val < 37)
    (hN : NodePlaced bst T s (bL.cpu s))
    (wU : WritesIn bst y s (UsrAW [] rl r)) (wz : WritesIn bst s z (WrResW bst s r t)) :
    (∀ u, (u = r ∨ u = t) → ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → ¬ W6Off K.val →
        bL.mem z (wa u K) = bL.mem y (wa u K)) ∧
      (∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ W6NOff o.val →
        bL.mem z (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o)) := by
  have hk : bL.ksb s = bL.ksb y := wU.1
  have hc : bL.cpu s = bL.cpu y := wU.2.1
  have hr4 := hr.align
  have ht4 := ht.align
  have rf := hr.fits
  have tf := ht.fits
  constructor
  · intro u hu K hK8 hK hKo
    have uT : u ∈ T ∧ TcbAddr u := by rcases hu with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have uA : u.val % 4096 = 0 := by rcases hu with rfl | rfl <;> assumption
    have vb : (wa u K).val = u.val + K.val := field_val uT.2 hK
    have al : Aligned (wa u K) := by unfold Aligned; rw [vb]; omega
    -- the other thread is 4096 away
    have far : ∀ k : Nat, W6Off k → ∀ u' : U64, (u' = r ∨ u' = t) → (wa u K).val = u'.val + k → u' = u := by
      intro k hk u' hu' e
      rw [vb] at e
      have hk' : k < 4096 := by unfold W6Off at hk; omega
      have hu'A : u'.val % 4096 = 0 := by rcases hu' with rfl | rfl <;> assumption
      by_contra hne'
      have : u'.val ≠ u.val := fun h => hne' (UScalar.eq_of_val_eq h)
      have hrt : t.val ≠ r.val := hne
      rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> omega
    have e1 : bL.mem z (wa u K) = bL.mem s (wa u K) := by
      refine wz.mem_eq al ?_
      intro w
      rcases WrResW.shape hr ht w with ⟨u', hu', k, hk, ev⟩ | ⟨o, hP, ho, ev⟩
      · have := far k hk u' hu' ev
        subst this
        rw [vb] at ev
        exact hKo (by have : K.val = k := by omega
                      rw [this]; exact hk)
      · exact node_ne_field hN ho uT.1 uT.2 hK ev.symm
    have e2 : bL.mem s (wa u K) = bL.mem y (wa u K) := by
      refine wU.mem_eq al ?_
      intro w
      obtain ⟨k, hk, ev⟩ := UsrAW.shape hr hrl w
      have := far k hk r (Or.inl rfl) ev
      subst this
      rw [vb] at ev
      exact hKo (by have : K.val = k := by omega
                    rw [this]; exact hk)
    exact e1.trans e2
  · intro o ho h8 hoo
    have ho' : o.val < 4288 := by omega
    have al : Aligned (bL.nodeAt s (bL.cpu s) o) := nodeAt_aligned hN ho' h8
    have en : bL.nodeAt s (bL.cpu s) o = bL.nodeAt y (bL.cpu y) o := by
      rw [hc, nodeAt_of_ksb hk]
    rw [← en]
    have e1 : bL.mem z (bL.nodeAt s (bL.cpu s) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := by
      refine wz.mem_eq al ?_
      intro w
      rcases WrResW.shape hr ht w with ⟨u', hu', k, hk, ev⟩ | ⟨o', hP, ho2, ev⟩
      · have uT : u' ∈ T ∧ TcbAddr u' := by rcases hu' with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
        have hkk : k < 4096 := by unfold W6Off at hk; omega
        have := nodeAt_out hN ho' uT.1
        rw [ev] at this
        omega
      · exact nodeAt_ne hN ho' ho2 (fun h => hoo (h ▸ hP)) ev
    have e2 : bL.mem s (bL.nodeAt s (bL.cpu s) o) = bL.mem y (bL.nodeAt s (bL.cpu s) o) := by
      refine wU.mem_eq al ?_
      intro w
      obtain ⟨k, hk, ev⟩ := UsrAW.shape hr hrl w
      have hkk : k < 4096 := by unfold W6Off at hk; omega
      have := nodeAt_out hN ho' hrT
      omega
    exact e1.trans e2

end

end Fl4ProofsA64.P3
