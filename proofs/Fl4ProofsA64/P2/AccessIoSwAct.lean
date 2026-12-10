import Fl4ProofsA64.P2.AccessIoSw

/-!
P2 (aarch64, Wave 35 slot 5, Architect-approved copy): **`LT.schedRes` leaves `SCHED_ACTION` at `RESUME_CURRENT`** (`SwOK.schedRes_act`).

Specialised from `SwOK.schedRes` (`P2/AccessIoSw:279–329`), whose footprint `SwB` contains the `SCHED_ACTION` word (offset 16): its conclusion cannot say what that word holds afterwards.
The run is `set_action RESUME_CURRENT`, then `switch_sched_context`, `set_next_interrupt` (if `REPROGRAM`) and `send_pending`. Here the part after `set_action` is shown to write only
`SwB'` (`SwB` without offset 16), so the word keeps the value `set_action` gave it. The proof is that of `SwOK.schedRes` with the footprint `SwB'` for the three later steps (their `fp` lemmas take it as a parameter `B`).

* `SwB'`: `SwB` minus the `SCHED_ACTION` word; `SwOK.sw_fp'` (`SwOK.sw_fp` over `SwB'`);
* **`SwOK.schedRes_act`**: from `SwOK` at the start, the run's end state `y` has `mem y (nodeAt y (cpu y) SCHED_ACTION) = RESUME_CURRENT`, and the run writes `SwB`.
Stated for any store `st` (not the witness store), so that `SwOK.schedRes` can later be its corollary (`SwB x c zc b ↔ SwB' x c zc b ∨ b = nodeAt x (cpu x) SCHED_ACTION`).
Premises: `SwOK`. Not covered: the other five `SwNode` words. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} [L : LawfulStore st]
variable {T Cs Ω : Set U64} {x y : S} {c : U64} {zc : Nat}

/-- `SwB` without the `SCHED_ACTION` word (offset 16). -/
def SwB' (st : machine.Store S) [L : LawfulStore st] (x : S) (c : U64) (zc : Nat) (b : U64) : Prop :=
  (∃ o : U64, SwNode o ∧ o.val ≠ 16 ∧ b = L.nodeAt x (L.cpu x) o) ∨ InSC c zc b

/-- `SwOK.sw_fp` with the footprint `SwB'`: `switch_sched_context` does not write `SCHED_ACTION`. -/
theorem SwOK.sw_fp' {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (F : SwOK st T Cs Ω R W x c zc)
    {a a' : A} (h : sched.switch_sched_context st ar x a = ok (y, a')) :
    WritesIn st x y (SwB' st x c zc) := by
  have hi : L.mem x (scA (L.mem x (L.nodeA x layout.node.CUR_THREAD))) = L.mem x (L.nodeA x layout.node.CUR_SC) :=
    F.i.trans F.csc.symm
  exact (post_of_ok (sched.switch_sched_context.fp hA x a (T := T) (Ω := Ω) (Cs := Cs) (zt := zc) (zc := zc)
    (B := SwB' st x c zc) F.cpu F.np F.om (by rw [F.csc]; exact F.q) (fun h => absurd hi h)
    (Or.inl ⟨_, by simp [SwNode, layout.node.REPROGRAM], by simp [layout.node.REPROGRAM], rfl⟩)
    (Or.inl ⟨_, by simp [SwNode, layout.node.CONSUMED], by simp [layout.node.CONSUMED], rfl⟩)
    (Or.inl ⟨_, by simp [SwNode, layout.node.CUR_SC], by simp [layout.node.CUR_SC], rfl⟩)
    (fun h => absurd hi h)
    (fun b _ hb => by
      rw [F.csc] at hb
      rcases hb with hb | hb
      · exact Or.inr ⟨by unfold InRing at hb; omega, hb.2⟩
      · subst hb; exact Or.inr F.q.2.2.1.1)) h).1

/-- **`LT.schedRes` ends with `SCHED_ACTION = RESUME_CURRENT`** (module docstring). -/
theorem SwOK.schedRes_act {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (F : SwOK st T Cs Ω R W x c zc)
    {a a1 : A} (h : LT.schedRes st ar x a = ok (y, a1)) :
    L.mem y (L.nodeAt y (L.cpu y) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := by
  unfold PathObl.LT.schedRes at h
  rw [set_action_ok] at h
  simp only [bind_ok] at h
  obtain ⟨F4, w4⟩ := F.act_wr sched.ACTION_RESUME_CURRENT
  have aA := nodeAt_aligned F.np (off := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION])
  have m4 : L.mem (L.wr x (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT)
      (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := L.mem_wr_same aA
  revert h F4 w4 m4
  generalize L.wr x (L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT = s4
  intro h F4 w4 m4
  have k4 : L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION = L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION := wi_node w4 _
  have sa16 : layout.node.SCHED_ACTION.val = 16 := by simp [layout.node.SCHED_ACTION]
  have sa4 : layout.node.SCHED_ACTION.val < 4288 := by omega
  have aA4 : Aligned (L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION) := by rw [k4]; exact aA
  have m4' : L.mem s4 (L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := by
    rw [k4]; exact m4
  have off : ∀ {z : S}, WritesIn st s4 z (SwB' st s4 c zc) →
      L.mem z (L.nodeAt z (L.cpu z) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := fun w => by
    have notB : ¬ SwB' st s4 c zc (L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION) := by
      rintro (⟨o, ho, hne, e⟩ | hin)
      · exact nodeAt_ne F4.np sa4 ho.lt.1 (fun hv => hne (by omega)) e
      · have := F4.out layout.node.SCHED_ACTION sa4 (by omega)
        unfold Outside at this; unfold InSC at hin; omega
    rw [wi_node w]
    exact (w.2.2 _ aA4 notB).trans m4'
  obtain ⟨⟨s5, a3⟩, h5, h⟩ := bind_eq_ok h
  have w5 := F4.sw_fp' hA h5
  simp only [Aeneas.Std.uncurry_apply_pair, L.cur_cpu_eq, bind_ok] at h
  rw [node_get_ok] at h
  simp only [bind_ok, bind_tc_ok] at h
  obtain ⟨⟨s6, a4⟩, h6, h⟩ := bind_eq_ok h
  have np5 : NodePlaced st T s5 (L.cpu s5) := by rw [w5.2.1]; exact F4.np.ksb w5.1
  have nB : ∀ {z : S}, WritesIn st s4 z (SwB' st s4 c zc) → ∀ o, SwNode o → o.val ≠ 16 →
      SwB' st s4 c zc (L.nodeAt z (L.cpu z) o) := fun w o ho hne => Or.inl ⟨o, ho, hne, wi_node w o⟩
  have w6 : WritesIn st s4 s6 (SwB' st s4 c zc) := by
    by_cases hb : (L.mem s5 (L.nodeAt s5 (L.cpu s5) layout.node.REPROGRAM) != 0#u64) = true
    · rw [ite_eq_left hb] at h6
      obtain ⟨⟨s7, a5⟩, h7, h6⟩ := bind_eq_ok h6
      have w7 := w5.trans1 (post_of_ok (sched.set_next_interrupt.fp hA s5 a3 (T := T) (B := SwB' st s4 c zc) np5
        (nB w5 _ (by simp [SwNode, layout.node.ARMED]) (by simp [layout.node.ARMED]))) h7)
      simp only [Aeneas.Std.uncurry_apply_pair] at h6
      obtain ⟨s8, h8, h6⟩ := bind_eq_ok h6
      rw [eq_ok_of_spec (obj.node_set.spec (L := L) s7 _ _ _)] at h8
      have e := ok_inj_ff h6
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      cases ok_inj_ff h8
      have ec : L.nodeAt s7 (L.cpu s5) layout.node.REPROGRAM = L.nodeAt s4 (L.cpu s4) layout.node.REPROGRAM := by
        rw [nodeAt_of_ksb w7.1, w5.2.1]
      rw [ec]
      exact w7.trans1 ((writesIn_wr (nodeAt_aligned F4.np (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM]))).mono fun b hb =>
          Or.inl ⟨_, by simp [SwNode, layout.node.REPROGRAM], by simp [layout.node.REPROGRAM], hb⟩)
    · rw [ite_eq_right hb] at h6
      have e := ok_inj_ff h6
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact w5
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have np6 : NodePlaced st T s6 (L.cpu s6) := by rw [w6.2.1]; exact F4.np.ksb w6.1
  exact off (w6.trans1 (post_of_ok (smp.send_pending.fp hA s6 a4 (T := T) (B := SwB' st s4 c zc) np6
    (nB w6 _ (by simp [SwNode, layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))
    (nB w6 _ (by simp [SwNode, layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))) h))

end

end Fl4ProofsA64.P2.PathObl
