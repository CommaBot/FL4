import Fl4ProofsA64.P1.S1aSchedWrRegs

/-!
P1 (aarch64, Wave 36 slot 3): **the values after `activate_thread` on a thread in `Restart`.**

The current thread `t` (as `switch_to_thread` leaves it) is in `Restart`, has no pending `yield_to` and is schedulable.
Then `activate_thread` (`sched.activate_thread.restartV`) writes exactly two words (`activateWr`): `NEXT_IP` (TCB offset 512)
gets `FAULT_IP` (528), and the state becomes `Running`. `set_thread_state`'s `schedule_tcb` leaves the scheduler action
alone because `t` stays schedulable.

`obj.Tcb.reg.val` and `obj.Tcb.set_reg.val` are the value forms of a register read and write.

Premises: the queue invariant at `s`; plain facts about words of `s`; the SC's `REFILL_MAX` word lies in `Ω`. No [S].
Not covered: a pending `yield_to`, a thread that is not schedulable (the action would become choose-new). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- Writing register `r` of a placed TCB writes the word at offset `K = 256 + 8 r`. -/
theorem obj.Tcb.set_reg.val (s : S) {t r v K : U64} (ht : TcbAddr t) (hr : r.val < 384) (hK : K.val = 256 + 8 * r.val) :
    obj.Tcb.set_reg st t s r v = ok (L.wr s (core.num.U64.wrapping_add t K) v) :=
  eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_reg.wrK s t r v ht hr) fun _ ⟨K', hK', e⟩ => by
    rw [e, show K' = K from UScalar.eq_of_val_eq (hK'.trans hK.symm)])

/-- Reading register `r` of a placed TCB reads the word at offset `K = 256 + 8 r`. -/
theorem obj.Tcb.reg.val (s : S) {t r K : U64} (ht : TcbAddr t) (hr : r.val < 384) (hK : K.val = 256 + 8 * r.val) :
    obj.Tcb.reg st t s r = ok (L.mem s (core.num.U64.wrapping_add t K)) := by
  unfold obj.Tcb.reg
  simp only [lift, bind_ok]
  refine eq_of_spec_fd (WP.spec_mono (L.read_spec s _) fun _ e => e.trans (congrArg (L.mem s) ?_))
  have := ht.fits
  apply UScalar.eq_of_val_eq
  rw [field_val ht (by omega), hK]
  simp [layout.tcb.REGS, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- The two writes of `activate_thread` on a thread in `Restart`. -/
def activateWr (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : S :=
  L.wr (L.wr s (core.num.U64.wrapping_add t 512#u64) (L.mem s (core.num.U64.wrapping_add t 528#u64)))
    (stA t) sched.TS_RUNNING

/-- **`activate_thread` on a schedulable current thread in `Restart`** (module docstring). -/
theorem sched.activate_thread.restartV (s : S) (a : A) {t sc : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hcur : L.curW s = t) (hy : L.mem s (yieldA t) = 0#u64)
    (hst : L.mem s (stA t) = sched.TS_RESTART) (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64)
    (hrel : L.mem s (inqA t) &&& sched.Q_RELEASE = 0#u64) (hactive : L.mem s (maxA sc) ≠ 0#u64) (hΩ : maxA sc ∈ Ω)
    (hres : L.actionW s = 0#u64) :
    sched.activate_thread st ar s a ⦃ s' a' => a' = a ∧ s' = activateWr st s t ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧ L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
      WritesIn st s s' (fun b => b = core.num.U64.wrapping_add t 512#u64 ∨ b = stA t) ⦄ := by
  have htT : t ∈ T := hcur ▸ h.curT
  have hta := h.tcbs t htT
  have hN := h.nodes _ h.cur
  have an : Aligned (core.num.U64.wrapping_add t 512#u64) := field_aligned hta (by simp) (by simp)
  have as_ : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have run : Runnable sched.TS_RUNNING := Or.inl rfl
  generalize e1 : L.wr s (core.num.U64.wrapping_add t 512#u64) (L.mem s (core.num.U64.wrapping_add t 528#u64)) = s1
  generalize e2 : L.wr s1 (stA t) sched.TS_RUNNING = s2
  have eW : activateWr st s t = s2 := by unfold activateWr; rw [e1, e2]
  have w1 : WritesIn st s s1 (· = core.num.U64.wrapping_add t 512#u64) := by rw [← e1]; exact writesIn_wr an
  have w12 : WritesIn st s1 s2 (· = stA t) := by rw [← e2]; exact writesIn_wr as_
  have w2 : WritesIn st s s2 (fun b => b = core.num.U64.wrapping_add t 512#u64 ∨ b = stA t) := w1.trans w12
  have fld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 →
      L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K) := by
    intro K hK hK8 n1 n2
    refine w2.mem_eq (field_aligned hta hK hK8) ?_
    rintro (e | e) <;> have ev := congrArg UScalar.val e
    · rw [field_val hta hK, field_val hta (by simp)] at ev; simp at ev; omega
    · rw [stA_eq, field_val hta hK, field_val hta (by simp)] at ev; simp at ev; omega
  have node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    rw [w2.2.1, nodeAt_of_ksb w2.1]
    refine w2.mem_eq (nodeAt_aligned hN ho h8) ?_
    rintro (e | e)
    · exact node_ne_field hN ho htT hta (by simp) e
    · rw [stA_eq] at e; exact node_ne_field hN ho htT hta (by simp) e
  have st1 : L.mem s1 (stA t) = sched.TS_RESTART := by
    refine (w1.mem_eq as_ fun e => ?_).trans hst
    have ev := congrArg UScalar.val e
    rw [stA_eq, field_val hta (by simp), field_val hta (by simp)] at ev; simp at ev
  have st2 : L.mem s2 (stA t) = sched.TS_RUNNING := by rw [← e2]; exact L.mem_wr_same as_
  have cur2 : L.curW s2 = t := (node _ (by rw [curth0]; omega) (by rw [curth0])).trans hcur
  have act2 : L.actionW s2 = 0#u64 := (node _ (by rw [act_val]; omega) (by rw [act_val])).trans hres
  -- the invariant through the two writes
  have h1 : SchedQueuesInv st T Cs Ω H s1 Q R := by
    rw [← e1]; exact inv_wr_field h htT (K := 512#u64) (by simp) (by simp) (by simp)
  have h2 : SchedQueuesInv st T Cs Ω H s2 Q R := by
    have nb : ¬ Blocked (L.mem s1 (stA t)) := by rw [st1]; exact not_blocked_restart
    have nbr : ¬ Blocked sched.TS_RUNNING := by
      simp [Blocked, sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]
    rw [← e2]
    exact (inv_set_state h1 htT nbr (Or.inr nb) ⟨fun _ _ _ _ _ => run, fun _ _ _ => run, fun _ => run⟩).congrX empty_congr
  -- `set_thread_state`: `t` stays schedulable
  have esch : sched.is_schedulable st s2 t = ok true := by
    have sc2 : L.mem s2 (scA t) = sc := (fld _ (by simp) (by simp) (by simp) (by simp)).trans hsc
    have inq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := fld _ (by simp) (by simp) (by simp) (by simp)
    have om : L.mem s2 (maxA sc) = L.mem s (maxA sc) := by
      refine w2.mem_eq (h.omega _ hΩ).1 ?_
      rintro (e | e)
      · exact out_ne_field (h.omega _ hΩ) htT hta (K := 512#u64) (by simp) (by rw [e])
      · exact out_ne_field (h.omega _ hΩ) htT hta (K := 3328#u64) (by simp) (by rw [e, stA_eq])
    exact eq_of_spec_fd (W7.R.ST.sched.is_schedulable.true_of s2 t (by rw [st2]; exact run) (by rw [sc2]; exact hsc0)
      (by rw [inq2]; exact hrel) (by rw [sc2]; unfold LawfulStore.rmax; rw [om]; exact hactive))
  have eset : sched.set_thread_state st s1 t sched.TS_RUNNING = ok s2 := by
    unfold sched.set_thread_state sched.schedule_tcb
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec s1 t _) fun _ e => e.trans e2), bind_ok,
      cur_thread_ok, bind_ok, cur2]
    have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t = ok true := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp
    have eac : sched.action st s2 = ok 0#u64 := eq_of_spec_fd (WP.spec_mono (sched.action.spec s2) fun _ e => e.trans act2)
    have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
    simp only [eqt, eac, esch, res0, bind_ok, ↓reduceIte]
  have eyield : obj.Tcb.yield_to st t s = ok 0#u64 :=
    eq_of_spec_fd (WP.spec_mono (obj.Tcb.yield_to.spec s t) fun _ e => e.trans hy)
  have estate : obj.Tcb.state st t s = ok sched.TS_RESTART :=
    eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s t) fun _ e => e.trans hst)
  have fip : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have nip : layout.reg.NEXT_IP.val = 32 := by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]
  have eread : obj.Tcb.reg st t s layout.reg.FAULT_IP = ok (L.mem s (core.num.U64.wrapping_add t 528#u64)) :=
    obj.Tcb.reg.val s hta (by rw [fip]; omega) (by rw [fip]; rfl)
  have ewrite : obj.Tcb.set_reg st t s layout.reg.NEXT_IP (L.mem s (core.num.U64.wrapping_add t 528#u64)) = ok s1 := by
    rw [obj.Tcb.set_reg.val s (K := 512#u64) hta (by rw [nip]; omega) (by rw [nip]; rfl), e1]
  have erun : sched.activate_thread st ar s a = ok (s2, a) := by
    unfold sched.activate_thread
    simp only [cur_thread_ok, hcur, eyield, bne_self_eq_false, estate, eread, ewrite, eset, bind_ok, bind_tc_ok,
      Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rw [erun]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, eW.symm, h2, cur2, st2, w2⟩

end

end Fl4ProofsA64.P1
