/-
# P2 (AArch64 vm timer, line P2-A64VT gen 2): **an accepted AArch64 VM-timer fire wakes nobody**

AArch64's `handle_vm_timer_irq_local` accepts a due timer only when `fire_ok` holds, the plan has no waiter
(`p.waiter = 0`) and the plan's notification, if any, is not `WAITING` (`VtCase.fire`, `P2/VtA.lean`). Then the due
thread's bound notification wakes nobody (`NoWake`, `P2/FootTimerFireNw.lean`), so the fire case of the VM-timer
path is the timer interrupt's non-waking fire walk (x86_64 line lvm's `AccessLvmTf`; x86_64's waking case
`AccessLvmTv` is not needed on AArch64):

* `fireTail_recv`: an accepted `fireTail` at an idle notification bound to the due thread blocked in `Recv` has the
  due thread as the plan's waiter;
* **`vt_noWake`**: from the plan (`plan_objects` / `same_plan` at the entry state: the plan's notification is the
  due thread's bound one), `fire_ok` after `update_timestamp`, `p.waiter = 0` and the not-`WAITING` check: either no
  bound notification, or one neither idle nor waiting, or an idle one whose bound thread is absent or not in
  `Recv` (an idle one bound to the due thread in `Recv` would make the due thread the waiter, `fireTail_recv`).

No named premises (`hNt`: P1's notifications typed in `H`, as `fire_tail_nw_core`'s).
-/
import Fl4ProofsA64.P2.VtA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **An accepted `fireTail` at an idle notification bound to the due thread in `Recv`** names it the waiter. -/
theorem fireTail_recv {X : S} {cpu : U64} {ct : obj.Tcb} {p : localtimer.TimerIrqPlan}
    (h : fireTail st X cpu ct p = ok true) (hn : p.ntfn ≠ 0#u64) (hi : L.epState X p.ntfn = obj.NTFN_IDLE)
    (hb : L.mem X (ntfnBtA p.ntfn) = p.tm) (h0 : p.tm ≠ 0#u64)
    (hr : L.mem X (stA p.tm) = sched.TS_BLOCKED_ON_RECV) : p.waiter = p.tm := by
  unfold fireTail at h
  rw [if_neg hn, eq_of_spec_fd (obj.Ntfn.state.spec (L := L) X _), hi] at h
  simp only [bind_ok] at h
  rw [if_neg (by simp [obj.NTFN_IDLE, obj.NTFN_ACTIVE]), if_pos trivial,
    eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) X _)] at h
  simp only [bind_ok] at h
  rw [hb, if_neg h0, if_neg (by simp)] at h
  rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) X _), hr] at h
  simp only [bind_ok] at h
  rw [if_neg (by simp [sched.TS_BLOCKED_ON_RECV, sched.TS_RUNNING_VM])] at h
  simp only [↓reduceIte, ite_true, eq_self_iff_true] at h
  by_contra hw
  rw [if_neg hw] at h
  exact Bool.false_ne_true (ok_inj_ff h)

set_option maxHeartbeats 4000000 in
/-- **An accepted AArch64 VM-timer fire wakes nobody** (module docstring). -/
theorem vt_noWake (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {now : U64} {ct : obj.Tcb}
    {tip p : localtimer.TimerIrqPlan} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    (etip : localtimer.plan_objects st s = ok tip) (eb : localtimer.same_plan tip p = ok true)
    (eu : sched.update_timestamp st ar s a = ok (s1, a1))
    (efo : localtimer.fire_ok st s1 (L.cpu s) ct p now = ok true) (hw : p.waiter = 0#u64)
    (hn : p.ntfn ≠ 0#u64 → ∃ x, obj.Ntfn.state st p.ntfn s1 = ok x ∧ x ≠ obj.NTFN_WAITING) :
    NoWake st s := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hX := hI.2.2.1
  have hO := hX.1
  have hSg := hI.2.2.2.1
  obtain ⟨n1, -, er⟩ := ut_now ar hA hN eu
  simp only at er
  have m1 : ∀ b, Aligned b → b ≠ ctA (L := L) s → b ≠ cnA (L := L) s → L.mem s1 b = L.mem s b :=
    fun b hb h1 h2 => by rw [er]; exact utW_mem hN n1 hb h1 h2
  have htcb1 : ∀ {y K : U64}, y ∈ T → K.val < 4096 → K.val % 8 = 0 →
      L.mem s1 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y K hy hK h8
    exact m1 _ (field_aligned (hT y hy) hK h8) (tcb_node_ne hN hy (hT y hy) hK (by simp [layout.node.CUR_TIME]))
      (tcb_node_ne hN hy (hT y hy) hK (by simp [layout.node.CONSUMED]))
  have hout1 : ∀ b, OutsideObjs st T Cs s b → L.mem s1 b = L.mem s b := fun b hb =>
    m1 b hb.1 (fun e => out_ne_node hb hcC hN (by simp [layout.node.CUR_TIME]) (congrArg UScalar.val e).symm)
      (fun e => out_ne_node hb hcC hN (by simp [layout.node.CONSUMED]) (congrArg UScalar.val e).symm)
  -- the due thread and its notification (as `fire_tail_nw_core`)
  obtain ⟨hpt, hpn⟩ := same_plan_tm eb
  have hp0 : p.tm ≠ 0#u64 := by
    intro e
    have h' := efo
    rw [fire_ok_eq, if_pos e] at h'
    exact Bool.false_ne_true (ok_inj_ff h')
  obtain ⟨TM, eTM⟩ : ∃ x, L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = x := ⟨_, rfl⟩
  obtain ⟨hpTM, hne, -, hpN⟩ : p.tm = TM ∧ TM ≠ 0#u64 ∧ TmHere st s TM ∧ p.ntfn = L.mem s (boundA TM) := by
    rcases plan_facts' etip with ⟨t1, -⟩ | ⟨t1, t2, t3, t4⟩
    · exact absurd (by rw [← hpt]; exact t1) hp0
    · rw [eTM] at t1
      rw [t1] at t2 t3 t4
      exact ⟨by rw [← hpt, t1], t2, t3, by rw [← hpn, t4]⟩
  obtain ⟨N, eN⟩ : ∃ x, L.mem s (boundA TM) = x := ⟨_, rfl⟩
  have hTMs : TM ∈ T ∧ FootLtArmed st s (L.cpu s) TM := by
    have := tmin_facts (BXI.blk hI) hcC (by rw [eTM]; exact hne)
    rwa [eTM] at this
  unfold NoWake
  rw [eTM, eN]
  by_cases hN0 : N = 0#u64
  · exact Or.inl hN0
  have nNt : N ∈ Nt := by
    have := hX.2.2.bnd _ hTMs.1 (by rw [eN]; exact hN0); rwa [eN] at this
  have oT : OutsideObjs st T Cs s (epTSA N) := ntfn_ts_out h0 (hNt N nNt)
  have oBt : OutsideObjs st T Cs s (ntfnBtA N) := h0.omega _ (hSg.sub _ (hO.ntB N nNt).2)
  have pn0 : p.ntfn ≠ 0#u64 := by rw [hpN, eN]; exact hN0
  have eS1 : L.epState s1 p.ntfn = L.epState s N := by
    rw [hpN, eN]; unfold LawfulStore.epState; rw [hout1 _ oT]
  obtain ⟨x, ex, hxw⟩ := hn pn0
  rw [eq_of_spec_fd (obj.Ntfn.state.spec (L := L) s1 _), eS1] at ex
  have hxe : L.epState s N = x := ok_inj_ff ex
  by_cases hI0 : L.epState s N = obj.NTFN_IDLE
  · refine Or.inr (Or.inr ⟨hI0, ?_⟩)
    by_cases hb0 : L.mem s (ntfnBtA N) = 0#u64
    · exact Or.inl hb0
    refine Or.inr fun hrecv => ?_
    have eB1 : L.mem s1 (ntfnBtA p.ntfn) = L.mem s (ntfnBtA N) := by rw [hpN, eN]; exact hout1 _ oBt
    have ft := fire_ok_tail efo
    obtain ⟨q1, -⟩ := fireTail_idle ft pn0 (by rw [eS1]; exact hI0) (by rw [eB1]; exact hb0)
    have eBt : L.mem s (ntfnBtA N) = TM := by rw [← eB1, q1, hpTM]
    rw [eBt] at hrecv
    have hs1 : L.mem s1 (stA p.tm) = sched.TS_BLOCKED_ON_RECV := by
      rw [hpTM, stA_eq, htcb1 hTMs.1 (K := 3328#u64) (by simp) (by simp), ← stA_eq]
      exact hrecv
    exact hp0 ((fireTail_recv ft pn0 (by rw [eS1]; exact hI0) q1 hp0 hs1).symm.trans hw)
  · exact Or.inr (Or.inl ⟨hI0, by rw [hxe]; exact hxw⟩)

end

end Fl4ProofsA64.P2
