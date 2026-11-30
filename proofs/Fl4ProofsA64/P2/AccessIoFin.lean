-- GENERATED from Fl4Proofs/P2/AccessIoFin.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for `syscall.finish` after a local invocation (line p2io)

The I/O port local path (and the other local paths that end with `finish`)
reach `finish` with nothing due (`schedulable_here` saw `TIMER_MIN` and
`RELEASE_HEAD` empty, and the invocation wrote neither), the action
`RESUME_CURRENT`, one domain. Then `schedule` is `LT.schedRes` (the action
write, `switch_sched_context`, the `REPROGRAM` check with
`set_next_interrupt`, `send_pending`), followed by `activate_thread` and
`vcpu.check` of a running thread.

* `sched.awaken.guard_nd` (`guard_none` its empty-queue case): nothing due
  (`NoDue`: `schedulable_here` accepts a non-empty timer queue whose earliest
  deadline is later than `CUR_TIME` and a release queue whose head is not
  ready, so `TIMER_MIN` / `RELEASE_HEAD` need not be empty): the guarded
  `awaken` reads the earliest timer's deadline and the release head's SC head
  refill besides the node's words; the guarded `awaken` reads the
  node's `CUR_TIME`, `TIMER_MIN`, `RELEASE_HEAD` and returns;
* `LT.check_domain_time_any`, `LT.schedule_res_eq` (any store);
* `LT.vcpu.check.guard_running` (`smp.send_pending.guard` is p2sl's, `AccessSched`);
* `LT.schedRes.guard`: composed from p2sl's `switch_sched_context.guard` /
  `set_next_interrupt.guard` (taken as hypotheses on the real run's states,
  with the real run keeping the kernel base and core index);
* `syscall.finish.guard_resume`: `finish` from those, p2sl's
  `activate_thread.guard` and a running current thread.

Generic over the Arch instance, no Arch premise. Premises: none.

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessTail
import Fl4ProofsA64.P2.FootTimerFin  -- a64: `PathObl.LT`
import Fl4ProofsA64.P2.AccessIoInv
import Fl4ProofsA64.P1.FastSched
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

-- a64: not ported LT.schedRes

-- a64: not ported LT.check_domain_time_any

-- a64: not ported LT.schedule_res_eq

-- a64: not ported timer.fire.guard_none

-- a64: not ported sched.awaken_loop.guard_none

-- a64: not ported sched.awaken.guard_none

-- a64: not ported LT.running_ne_vm

-- a64: not ported LT.vcpu.check.guard_running

-- a64: not ported LT.nd_at

-- a64: not ported LT.schedRes.guard

/-- **`timer.fire` with no timeout due** (the earliest timer empty or later
than `CUR_TIME`, `NoDue`'s first half) on the guarded store: it reads the
node's `CUR_TIME`, `TIMER_MIN` and the earliest timer's deadline. -/
theorem timer.fire.guard_nd {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (hRc : R (L.nodeAt s (L.cpu s) layout.node.CUR_TIME))
    (hRt : R (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (h : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) <
        L.mem s (tdA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) :
    timer.fire gS ar s a = ok (s, a) := by
  have hb : (0#u64 : U64) < timer.FIRE_BATCH := by unfold timer.FIRE_BATCH; decide
  unfold timer.fire timer.fire_loop
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok, bind_tc_ok]
  rw [obj.node_get.guard s _ _ hRc, node_get_ok]
  simp only [bind_ok, bind_tc_ok]
  rw [loop]
  unfold timer.fire_loop.body
  simp only [hb, ↓reduceIte, gst_cur_cpu, L.cur_cpu_eq, bind_ok, bind_tc_ok]
  rw [obj.node_get.guard s _ _ hRt, node_get_ok]
  simp only [bind_ok, bind_tc_ok, is_null_ok]
  by_cases h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, bind_ok, bind_tc_ok]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [obj.Tcb.timer_deadline.guard _ s (htd h0), eq_of_spec_fd (obj.Tcb.timer_deadline.val (L := L) s _)]
  simp only [bind_ok, bind_tc_ok]
  have h1' : L.mem s (tdA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) >
      L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) := h.resolve_left h0
  simp only [h1', ↓reduceIte, bind_ok, bind_tc_ok]

/-- **`awaken_loop` with no release due** (`NoDue`'s second half) on the
guarded store: the node's `RELEASE_HEAD`, the head's SC word and that SC's
head refill, and `CUR_TIME`. -/
theorem sched.awaken_loop.guard_nd (s : S) (fuel : U64)
    (hRc : R (L.nodeAt s (L.cpu s) layout.node.CUR_TIME))
    (hRr : R (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (h : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64 ∨
      ¬ ((L.refill s (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))
          (L.rhead s (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)))))).time ≤
        L.curTime s)) :
    sched.awaken_loop gS s fuel = ok s := by
  unfold sched.awaken_loop
  rw [loop]
  unfold sched.awaken_loop.body
  by_cases hf : fuel > 0#u64
  swap
  · simp only [hf, ↓reduceIte, bind_ok, bind_tc_ok]
  obtain ⟨f1, hf1, -⟩ := spec_ex_fd (U64.sub_spec (x := fuel) (y := 1#u64) (by scalar_tac))
  simp only [hf, ↓reduceIte, hf1, gst_cur_cpu, L.cur_cpu_eq, bind_ok, bind_tc_ok]
  rw [obj.node_get.guard s _ _ hRr, node_get_ok]
  simp only [bind_ok, bind_tc_ok, is_null_ok]
  by_cases h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, bind_ok, bind_tc_ok]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [obj.Tcb.sc.guard _ s (hrs h0).1, eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s _)]
  simp only [bind_ok, bind_tc_ok]
  rw [sporadic.ready.guard s _ (hrs h0).2 hRc, eq_of_spec_fd (sporadic.ready.spec (L := L) s _)]
  simp only [bind_ok, bind_tc_ok]
  simp only [h.resolve_left h0, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok]

/-- **`awaken` with nothing due** (`NoDue`) on the guarded store. -/
theorem sched.awaken.guard_nd {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (hRc : R (L.nodeAt s (L.cpu s) layout.node.CUR_TIME))
    (hRt : R (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))
    (hRr : R (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (hnd : NoDue (L := L) s) :
    sched.awaken gS ar s a = ok (s, a) := by
  unfold sched.awaken
  rw [timer.fire.guard_nd ar s a hRc hRt htd hnd.1]
  simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  rw [sched.awaken_loop.guard_nd s _ hRc hRr hrs hnd.2]
  simp only [bind_ok, bind_tc_ok]

/-- **`finish` after a local invocation** (module docstring): nothing due,
the action `RESUME_CURRENT`, then `LT.schedRes.guard`'s hypotheses, p2sl's
`activate_thread.guard` at the state `schedule` reaches, and a running
current thread at the state `activate_thread` reaches. -/
theorem syscall.finish.guard_resume {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) ∧ W (L.nodeAt s (L.cpu s) o))
    (hnd : NoDue (L := L) s)
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (ha : L.actionW s = sched.ACTION_RESUME_CURRENT)
    (hsw : ∀ s4, sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s4 →
      sched.switch_sched_context gS ar s4 a = sched.switch_sched_context st ar s4 a)
    (hfr : ∀ s4 s5 a3, sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s4 →
      sched.switch_sched_context st ar s4 a = ok (s5, a3) →
      L.ksb s5 = L.ksb s ∧ L.cpu s5 = L.cpu s ∧
      (L.mem s5 (L.nodeAt s5 (L.cpu s5) layout.node.REPROGRAM) ≠ 0#u64 →
        sched.set_next_interrupt gS ar s5 a3 = sched.set_next_interrupt st ar s5 a3 ∧
        ∀ s7 a5, sched.set_next_interrupt st ar s5 a3 = ok (s7, a5) → L.ksb s7 = L.ksb s ∧ L.cpu s7 = L.cpu s))
    (hact : ∀ s1 a1, sched.schedule st ar s a = ok (s1, a1) →
      sched.activate_thread gS ar s1 a1 = sched.activate_thread st ar s1 a1)
    (hvc : ∀ s1 a1 s2 a2, sched.schedule st ar s a = ok (s1, a1) →
      sched.activate_thread st ar s1 a1 = ok (s2, a2) →
      R (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) ∧ R (stA (L.curW s2)) ∧
        L.mem s2 (stA (L.curW s2)) = sched.TS_RUNNING) :
    syscall.finish gS ar s a = syscall.finish st ar s a := by
  have ct : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
  have ct8 : layout.node.CUR_TIME.val % 8 = 0 := by simp [layout.node.CUR_TIME]
  have tm : layout.node.TIMER_MIN.val < 4288 := by simp [layout.node.TIMER_MIN]
  have tm8 : layout.node.TIMER_MIN.val % 8 = 0 := by simp [layout.node.TIMER_MIN]
  have rh : layout.node.RELEASE_HEAD.val < 4288 := by simp [layout.node.RELEASE_HEAD]
  have rh8 : layout.node.RELEASE_HEAD.val % 8 = 0 := by simp [layout.node.RELEASE_HEAD]
  have sa : layout.node.SCHED_ACTION.val < 4288 := by simp [layout.node.SCHED_ACTION]
  have sa8 : layout.node.SCHED_ACTION.val % 8 = 0 := by simp [layout.node.SCHED_ACTION]
  have hac : sched.action st s = ok sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s), ha]
  have es : sched.schedule st ar s a = LT.schedRes st ar s a :=
    LT.schedule_res_eq st ar s a (awaken_none ar s a hnd.1 hnd.2) hac
  have eg : sched.schedule gS ar s a = LT.schedRes gS ar s a :=
    LT.schedule_res_eq _ ar s a
      (sched.awaken.guard_nd ar s a (hNd _ ct ct8).1 (hNd _ tm tm8).1 (hNd _ rh rh8).1 htd hrs hnd)
      (by rw [sched.action.guard s (hNd _ sa sa8).1]; exact hac)
  unfold syscall.finish
  rw [eg, LT.schedRes.guard ar s a hNd hsw hfr, ← es]
  refine bind_guard_congr rfl fun x1 hs1 => ?_
  obtain ⟨s1, a1⟩ := x1
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hact s1 a1 hs1]
  refine bind_guard_congr rfl fun x2 hs2 => ?_
  obtain ⟨s2, a2⟩ := x2
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨hc, hr, hs⟩ := hvc s1 a1 s2 a2 hs1 hs2
  rw [sched.cur_thread.guard s2 hc, cur_thread_ok]
  simp only [bind_ok, bind_tc_ok]
  have hv := LT.vcpu.check.guard_running (gS := gS) ar s2 a2 _ hr hs
  rw [hv.1, hv.2]

end

end Fl4ProofsA64.P2.PathObl
