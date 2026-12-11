import Fl4ProofsA64.P1.S1aSchedResumeQ
import Fl4ProofsA64.P1.S1aBudgetSuff
import Fl4ProofsA64.P1.QueueFinal

/-!
P1 (aarch64, Wave 36 slot 3): **the values after `TCBWriteRegisters` with `resume` and no registers.**

`decode_write_registers` on a thread `t` other than the current one `r`, with `flags & 1 ≠ 0` and a register count of `0`:
`restart_caller` sets `r`'s state to `Restart` (`r` stays schedulable, so the scheduler action is untouched), `write_registers`
copies no register, sets `t`'s `NEXT_IP` word (TCB offset 512) to its `FAULT_IP` word (528) (`wrRegsPre`), and `restart t`
runs as in `sched.restart.resumeV`. `reschedule_required` is skipped because `t ≠ r`.

`tcb.decode_write_registers.resumeG` is the same for any register count, given what the two copy loops do (they write only
register words of `t` and keep the queue invariant); `resumeV` is its instance with no register (`resumeV2`, two registers,
is in `S1aSchedWrRegs2`).

`tcb.decode_write_registers.resumeV` starts before `restart_caller`; the reply, `r`'s return to `Running` and the final
`schedule` are the caller's (`sched.schedule.appendPickV`).

Premises: the queue invariant at `s`; the three message facts (length, flags, register count); plain facts about words of `s`;
the SC words read lie in `Ω`. `hready` and `hsuff` are plain hypotheses about the state after `restart`'s writes, to be supplied by
the witness state (a round-robin SC: head refill `time ≤ CUR_TIME`, `amount ≥ MIN_BUDGET`). No [S].
Not covered: a non-zero register count, `resume` clear, sporadic SCs. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- The state in which `restart` runs: `r`'s state set to `Restart`, then `t`'s `NEXT_IP` set to its `FAULT_IP`. -/
def wrRegsPre (st : machine.Store S) [L : LawfulStore st] (s : S) (r t : U64) : S :=
  L.wr (L.wr s (stA r) sched.TS_RESTART) (core.num.U64.wrapping_add t 512#u64)
    (L.mem (L.wr s (stA r) sched.TS_RESTART) (core.num.U64.wrapping_add t 528#u64))

/-- Fields of two different placed TCBs are different words. -/
theorem tcb_fields_ne {y z K K' : U64} (hy : TcbAddr y) (hz : TcbAddr z) (hne : y ≠ z) (hK : K.val < 4096)
    (hK' : K'.val < 4096) : (core.num.U64.wrapping_add y K).val ≠ (core.num.U64.wrapping_add z K').val := by
  rw [field_val hy hK, field_val hz hK']
  have := hy.align; have := hz.align
  have : y.val ≠ z.val := fun e => hne (UScalar.eq_of_val_eq e)
  omega

/-- A register word of the TCB `t`. -/
def RegWordOf (t b : U64) : Prop :=
  ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ K.val % 8 = 0 ∧ b = core.num.U64.wrapping_add t K

/-- **`TCBWriteRegisters` with `resume`, given what the copy loops do** (module docstring). -/
theorem tcb.decode_write_registers.resumeG (s : S) (a : A) (c : tcb.Ctx) {r t sc rsc flags w : U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {sm sL : S} {P : U64 → Prop}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hcur : L.curW s = r) (ht : t ∈ T) (tne : t ≠ r)
    -- the message
    (hlen : w.val + 2 ≤ c.length.val) (hflags : tcb.arg st s c 0#u64 = ok flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hcount : tcb.arg st s c 1#u64 = ok w) (hw36 : ¬ w > 36#u64)
    -- the copy loops, from the state after `restart_caller`
    (hl0 : tcb.write_registers_loop0 st (L.wr s (stA r) sched.TS_RESTART) t c.buf r w 0#u64 = ok sm)
    (hl1 : tcb.write_registers_loop1 st sm t c.buf r w 0#u64 = ok sL)
    (hP : ∀ b, P b → RegWordOf t b) (hwL : WritesIn st (L.wr s (stA r) sched.TS_RESTART) sL P)
    (hinvL : SchedQueuesInv st T Cs Ω H (L.wr s (stA r) sched.TS_RESTART) Q R → SchedQueuesInv st T Cs Ω H sL Q R)
    -- the caller
    (hrrun : Runnable (L.mem s (stA r))) (hrsc : L.mem s (scA r) = rsc) (hrsc0 : rsc ≠ 0#u64)
    (hrrel : L.mem s (inqA r) &&& sched.Q_RELEASE = 0#u64) (hractive : L.mem s (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    -- the thread being resumed
    (hst : L.mem s (stA t) = sched.TS_INACTIVE) (hinq : L.mem s (inqA t) = 0#u64)
    (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s (scTcbA sc) = t)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hnsp : L.mem s (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st (L.wr sL (core.num.U64.wrapping_add t 512#u64)
      (L.mem sL (core.num.U64.wrapping_add t 528#u64))) t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st (L.wr sL (core.num.U64.wrapping_add t 512#u64)
      (L.mem sL (core.num.U64.wrapping_add t 528#u64))) t) a sc 0#u64 = ok true)
    (hdom : L.mem s (domA t) = L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haff : L.mem s (affA t) = L.cpu s) (hres : L.actionW s = 0#u64) :
    tcb.decode_write_registers st ar s a t c ⦃ x s' a' => x = core.result.Result.Ok () ∧ a' = a ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧ L.curW s' = r ∧ L.actionW s' = t ∧
      L.mem s' (stA t) = sched.TS_RESTART ∧ L.mem s' (stA r) = sched.TS_RESTART ∧
      (∀ K : U64, 256 ≤ K.val → K.val < 3328 → K.val % 8 = 0 → L.mem s' (core.num.U64.wrapping_add t K) =
        L.mem (L.wr sL (core.num.U64.wrapping_add t 512#u64) (L.mem sL (core.num.U64.wrapping_add t 528#u64)))
          (core.num.U64.wrapping_add t K)) ∧
      WritesIn st s s' (fun b => b = stA r ∨ P b ∨ b = core.num.U64.wrapping_add t 512#u64 ∨ b = faultA t ∨ b = stA t ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.mem s' (faultA t) = 0#u64 ⦄ := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have hta := h.tcbs t ht
  have hra := h.tcbs r hrT
  have hN := h.nodes _ h.cur
  have asr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have an : Aligned (core.num.U64.wrapping_add t 512#u64) := field_aligned hta (by simp) (by simp)
  have run : Runnable sched.TS_RESTART := runnable_restart
  -- the writes before `restart`
  generalize e1 : L.wr s (stA r) sched.TS_RESTART = s1 at hl0 hwL hinvL
  have w1 : WritesIn st s s1 (· = stA r) := by rw [← e1]; exact writesIn_wr asr
  generalize e3 : L.wr sL (core.num.U64.wrapping_add t 512#u64) (L.mem sL (core.num.U64.wrapping_add t 528#u64)) = s2
    at hready hsuff ⊢
  have w12 : WritesIn st sL s2 (· = core.num.U64.wrapping_add t 512#u64) := by rw [← e3]; exact writesIn_wr an
  have wP : WritesIn st s s2 (fun b => (b = stA r ∨ P b) ∨ b = core.num.U64.wrapping_add t 512#u64) :=
    (w1.trans hwL).trans w12
  have w2 : WritesIn st s s2 (fun b => b = stA r ∨ RegWordOf t b) := wP.mono fun b hb => by
    rcases hb with (hb | hb) | hb
    · exact Or.inl hb
    · exact Or.inr (hP b hb)
    · exact Or.inr ⟨512#u64, by simp, by simp, by simp, hb⟩
  have out : ∀ b, Aligned b → (∀ y ∈ T, ∀ K : U64, K.val < 4096 → (core.num.U64.wrapping_add y K).val ≠ b.val) →
      L.mem s1 b = L.mem s b ∧ L.mem s2 b = L.mem s b := by
    intro b hb hn
    have n1 : b ≠ stA r := fun e => hn r hrT 3328#u64 (by simp) (by rw [e, stA_eq])
    refine ⟨w1.mem_eq hb n1, w2.mem_eq hb ?_⟩
    rintro (e | ⟨K, -, hK, -, e⟩)
    · exact n1 e
    · exact hn t ht K (by omega) (by rw [e])
  have om : ∀ b ∈ Ω, L.mem s1 b = L.mem s b ∧ L.mem s2 b = L.mem s b := fun b hb =>
    out b (h.omega b hb).1 fun y hy K hK => out_ne_field (h.omega b hb) hy (h.tcbs y hy) hK
  have node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s1 (L.nodeAt s1 (L.cpu s1) o) = L.mem s (L.nodeAt s (L.cpu s) o) ∧
      L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    rw [w1.2.1, nodeAt_of_ksb w1.1, w2.2.1, nodeAt_of_ksb w2.1]
    exact out _ (nodeAt_aligned hN ho h8) fun y hy K hK e =>
      node_ne_field hN ho hy (h.tcbs y hy) hK (UScalar.eq_of_val_eq e).symm
  have kt : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → 3328 ≤ K.val →
      L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K) := by
    intro K hK hK8 hge
    refine w2.mem_eq (field_aligned hta hK hK8) ?_
    rintro (e | ⟨K', -, hK', -, e⟩) <;> have ev := congrArg UScalar.val e
    · rw [stA_eq] at ev; exact tcb_fields_ne hta hra tne hK (by simp) ev
    · rw [field_val hta hK, field_val hta (by omega)] at ev; omega
  have kr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (core.num.U64.wrapping_add r K) = L.mem s (core.num.U64.wrapping_add r K) := by
    intro K hK hK8 hne
    refine w1.mem_eq (field_aligned hra hK hK8) fun e => ?_
    have ev := congrArg UScalar.val e
    rw [stA_eq, field_val hra hK, field_val hra (by simp)] at ev; simp at ev; omega
  have sr1 : L.mem s1 (stA r) = sched.TS_RESTART := by rw [← e1]; exact L.mem_wr_same asr
  have rne : ∀ b, RegWordOf t b → stA r ≠ b := by
    rintro b ⟨K, -, hK, -, rfl⟩ e
    have ev := congrArg UScalar.val e
    rw [stA_eq] at ev
    exact tcb_fields_ne hra hta (Ne.symm tne) (by simp) (by omega) ev
  have sr2 : L.mem s2 (stA r) = sched.TS_RESTART := by
    refine (w12.mem_eq asr (rne _ ⟨512#u64, by simp, by simp, by simp, rfl⟩)).trans ?_
    exact (hwL.mem_eq asr fun hb => rne _ (hP _ hb) rfl).trans sr1
  have cur1 : L.curW s1 = r := (node _ (by rw [curth0]; omega) (by rw [curth0])).1.trans hcur
  have act1 : L.actionW s1 = 0#u64 := (node _ (by rw [act_val]; omega) (by rw [act_val])).1.trans hres
  -- `restart_caller`: the caller stays schedulable
  have esch : sched.is_schedulable st s1 r = ok true := by
    have esc1 : L.mem s1 (scA r) = rsc := (kr _ (by simp) (by simp) (by simp)).trans hrsc
    have einq : L.mem s1 (inqA r) = L.mem s (inqA r) := kr _ (by simp) (by simp) (by simp)
    exact eq_of_spec_fd (W7.R.ST.sched.is_schedulable.true_of s1 r (by rw [sr1]; exact run) (by rw [esc1]; exact hrsc0)
      (by rw [einq]; exact hrrel) (by rw [esc1]; unfold LawfulStore.rmax; rw [(om _ hrΩ).1]; exact hractive))
  have erc : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller sched.set_thread_state sched.schedule_tcb
    rw [cur_thread_ok, bind_ok, hcur,
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec s r _) fun _ e => e.trans e1), bind_ok,
      cur_thread_ok, bind_ok, cur1]
    have eqr : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq r r = ok true := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp
    have eac : sched.action st s1 = ok 0#u64 := eq_of_spec_fd (WP.spec_mono (sched.action.spec s1) fun _ e => e.trans act1)
    have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
    simp only [eqr, eac, esch, res0, bind_ok, ↓reduceIte]
  -- `restart` at `s2`
  have h1 : SchedQueuesInv st T Cs Ω H s1 Q R := by
    have nb : ¬ Blocked (L.mem s (stA r)) := by
      intro hb
      obtain ⟨v1, v2, v3, v4, v5⟩ := ts_vals
      revert hb hrrun
      generalize L.mem s (stA r) = v
      intro hrrun hb
      unfold Runnable at hrrun; unfold Blocked at hb
      rcases hrrun with e | e | e <;> subst e <;> simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
        sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY] at hb
    rw [← e1]
    exact (inv_set_state h hrT not_blocked_restart (Or.inr nb)
      ⟨fun _ _ _ _ _ => run, fun _ _ _ => run, fun _ => run⟩).congrX empty_congr
  have h2 : SchedQueuesInv st T Cs Ω H s2 Q R := by
    rw [← e3]; exact inv_wr_field (hinvL h1) ht (K := 512#u64) (by simp) (by simp) (by simp)
  have cur2 : L.curW s2 = r := (node _ (by rw [curth0]; omega) (by rw [curth0])).2.trans hcur
  have tne2 : t ≠ L.curW s2 := by rw [cur2]; exact tne
  have dom2 : L.mem s2 (domA t) = L.mem s2 (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN) := by
    have d : layout.ks.CUR_DOMAIN.val < 4096 := by simp [layout.ks.CUR_DOMAIN]
    have d8 : layout.ks.CUR_DOMAIN.val % 8 = 0 := by simp [layout.ks.CUR_DOMAIN]
    have ks := (out _ (ks_aligned h (o := layout.ks.CUR_DOMAIN) (by omega) d8) fun y hy K hK e => by
      rw [field_val (h.tcbs y hy) hK, ks_val h (by omega)] at e
      have := h.ksOut y hy; omega).2
    rw [w2.1, ks, ← hdom]
    exact kt _ (by simp) (by simp) (by simp)
  obtain ⟨⟨s3, a3⟩, ers, hp⟩ := W7.R.ST.specEx
    (sched.restart.resumeV (ar := ar) s2 a h2 ht tne2 (sc := sc)
      (by rw [stA_eq, kt _ (by simp) (by simp) (by simp), ← stA_eq]; exact hst)
      ((kt _ (by simp) (by simp) (by simp)).trans hinq) ((kt _ (by simp) (by simp) (by simp)).trans hsc) hsc0
      ((om _ hΩ.1).2.trans hbound) (by rw [(om _ hΩ.2.1).2]; exact hactive) ((om _ hΩ.2.2).2.trans hnsp) hΩ hready hsuff
      dom2 (by rw [w2.2.1]; exact (kt _ (by simp) (by simp) (by simp)).trans haff)
      ((node _ (by rw [act_val]; omega) (by rw [act_val])).2.trans hres))
  simp only [WP.uncurry'_pair] at hp
  obtain ⟨ea, esq, h3, W3, act3, st3⟩ := hp
  have ft3 : L.mem s3 (faultA t) = 0#u64 := by
    have aft : Aligned (faultA t) := field_aligned hta (K := 3376#u64) (by simp) (by simp)
    have ast : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
    have hN2' := h2.nodes _ h2.cur
    have o16 : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
    have an' : Aligned (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) := nodeAt_aligned hN2' o16 (by rw [act_val])
    have W1 : WritesIn st (resumeWr st s2 t) s3 (· = L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) := by
      rw [esq]; exact writesIn_wr an'
    have n1 : faultA t ≠ L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION := fun e =>
      node_ne_field hN2' o16 ht hta (K := 3376#u64) (by simp) (e.symm.trans (show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl))
    have W2 : WritesIn st (L.wr s2 (faultA t) fl4_abi.consts.fault.NullFault) (resumeWr st s2 t) (· = stA t) := by
      unfold resumeWr; exact writesIn_wr ast
    have n2 : faultA t ≠ stA t := fun e => by
      have ev := congrArg UScalar.val e
      rw [show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl, stA_eq, field_val hta (by simp),
        field_val hta (by simp)] at ev
      simp at ev
    rw [W1.mem_eq aft n1, W2.mem_eq aft n2, L.mem_wr_same aft]
    simp [fl4_abi.consts.fault.NullFault]
  have hN2 := h2.nodes _ h2.cur
  have cur3 : L.curW s3 = r := by
    refine Eq.trans ?_ cur2
    unfold LawfulStore.curW
    rw [W3.2.1, nodeAt_of_ksb W3.1]
    have o0 : layout.node.CUR_THREAD.val < 4288 := by rw [curth0]; omega
    refine W3.mem_eq (nodeAt_aligned hN2 o0 (by rw [curth0])) ?_
    rintro (e | e | e)
    · exact node_ne_field hN2 o0 ht hta (K := 3376#u64) (by simp) e
    · rw [stA_eq] at e; exact node_ne_field hN2 o0 ht hta (by simp) e
    · exact nodeAt_ne hN2 o0 (by rw [act_val]; omega) (by rw [curth0, act_val]; omega) e
  have sr3 : L.mem s3 (stA r) = sched.TS_RESTART := by
    refine (W3.mem_eq asr ?_).trans sr2
    rintro (e | e | e)
    · have ev := congrArg UScalar.val e
      rw [stA_eq] at ev
      exact tcb_fields_ne hra hta (Ne.symm tne) (K' := 3376#u64) (by simp) (by simp) ev
    · have ev := congrArg UScalar.val e
      rw [stA_eq, stA_eq] at ev
      exact tcb_fields_ne hra hta (Ne.symm tne) (by simp) (by simp) ev
    · rw [stA_eq] at e
      exact node_ne_field hN2 (by rw [act_val]; omega) hrT hra (by simp) e.symm
  have regs3 : ∀ K : U64, 256 ≤ K.val → K.val < 3328 → K.val % 8 = 0 →
      L.mem s3 (core.num.U64.wrapping_add t K) = L.mem s2 (core.num.U64.wrapping_add t K) := by
    intro K _ hK hK8
    refine W3.mem_eq (field_aligned hta (by omega) hK8) ?_
    rintro (e | e | e)
    · have ev := congrArg UScalar.val e
      rw [show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl, field_val hta (by omega),
        field_val hta (by simp)] at ev
      simp at ev; omega
    · have ev := congrArg UScalar.val e
      rw [stA_eq, field_val hta (by omega), field_val hta (by simp)] at ev
      simp at ev; omega
    · exact node_ne_field hN2 (by rw [act_val]; omega) ht hta (by omega) e.symm
  -- `write_registers`
  have eadd : tcb.N_FRAME + tcb.N_GP = ok 36#u64 := by unfold tcb.N_FRAME tcb.N_GP; rfl
  have ereg : obj.Tcb.reg st t sL layout.reg.FAULT_IP = ok (L.mem sL (core.num.U64.wrapping_add t 528#u64)) := by
    unfold obj.Tcb.reg
    simp only [lift, bind_ok]
    refine eq_of_spec_fd (WP.spec_mono (L.read_spec sL _) fun _ e => e.trans (congrArg (L.mem sL) ?_))
    have := hta.fits
    apply UScalar.eq_of_val_eq
    simp [layout.tcb.REGS, layout.reg.FAULT_IP, core.num.U64.wrapping_add_val_eq,
      core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    try omega
  have eset : ∀ v, obj.Tcb.set_reg st t sL layout.reg.NEXT_IP v =
      ok (L.wr sL (core.num.U64.wrapping_add t 512#u64) v) := by
    intro v
    have nv : layout.reg.NEXT_IP.val = 32 := by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]
    refine eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_reg.wrK sL t _ v hta (by rw [nv]; omega)) fun _ ⟨K, hK, e⟩ => ?_)
    have k : K = 512#u64 := UScalar.eq_of_val_eq (by rw [hK, nv]; rfl)
    rw [e, k]
  have eqf : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t r = ok false := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp [tne]
  have ewr : tcb.write_registers st ar s1 a t true w c.buf = ok (s3, a3) := by
    unfold tcb.write_registers tcb.post_modify_registers
    simp only [cur_thread_ok, cur1, eadd, hw36, hl0, hl1, ereg, eset, e3, ers, cur3, eqf, bind_ok, bind_tc_ok,
      Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  unfold tcb.decode_write_registers
  have hlen2 : ¬ c.length < 2#u64 := by scalar_tac
  rw [if_neg hlen2, hflags, bind_ok, hcount, bind_ok]
  have h2le : 2 ≤ c.length.val := by omega
  step as ⟨i, hi⟩
  have i0 : ¬ i < w := by scalar_tac
  have eqc : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW s) = ok false := by rw [hcur]; exact eqf
  have bit : (flags &&& 1#u64 != 0#u64) = true := by simpa using hbit
  simp only [i0, cur_thread_ok, eqc, erc, lift, bit, ewr, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨trivial, ea, h3, cur3, act3, st3, sr3, regs3, ?_, ft3⟩
  refine (wP.trans W3).mono fun b hb => ?_
  rcases hb with ((hb | hb) | hb) | (hb | hb | hb)
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hb, w2.2.1, nodeAt_of_ksb w2.1])))))

/-- **`TCBWriteRegisters` with `resume` and no registers** (module docstring). -/
theorem tcb.decode_write_registers.resumeV (s : S) (a : A) (c : tcb.Ctx) {r t sc rsc flags : U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hcur : L.curW s = r) (ht : t ∈ T) (tne : t ≠ r)
    -- the message
    (hlen : ¬ c.length < 2#u64) (hflags : tcb.arg st s c 0#u64 = ok flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hcount : tcb.arg st s c 1#u64 = ok 0#u64)
    -- the caller
    (hrrun : Runnable (L.mem s (stA r))) (hrsc : L.mem s (scA r) = rsc) (hrsc0 : rsc ≠ 0#u64)
    (hrrel : L.mem s (inqA r) &&& sched.Q_RELEASE = 0#u64) (hractive : L.mem s (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    -- the thread being resumed
    (hst : L.mem s (stA t) = sched.TS_INACTIVE) (hinq : L.mem s (inqA t) = 0#u64)
    (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s (scTcbA sc) = t)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hnsp : L.mem s (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st (wrRegsPre st s r t) t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st (wrRegsPre st s r t) t) a sc 0#u64 = ok true)
    (hdom : L.mem s (domA t) = L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haff : L.mem s (affA t) = L.cpu s) (hres : L.actionW s = 0#u64) :
    tcb.decode_write_registers st ar s a t c ⦃ x s' a' => x = core.result.Result.Ok () ∧ a' = a ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧ L.curW s' = r ∧ L.actionW s' = t ∧
      L.mem s' (stA t) = sched.TS_RESTART ∧ L.mem s' (stA r) = sched.TS_RESTART ∧
      WritesIn st s s' (fun b => b = stA r ∨ b = core.num.U64.wrapping_add t 512#u64 ∨ b = faultA t ∨ b = stA t ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  have l0 : ∀ x : S, tcb.write_registers_loop0 st x t c.buf r 0#u64 0#u64 = ok x := by -- audit:sat-ok proved have, not a premise
    intro x
    unfold tcb.write_registers_loop0
    rw [loop]
    have c1 : (0#u64 : U64) < 17#u64 := by decide
    have c0 : ¬ ((0#u64 : U64) < 0#u64) := by decide
    simp [tcb.write_registers_loop0.body, tcb.N_FRAME, c1, c0]
  have l1 : ∀ x : S, tcb.write_registers_loop1 st x t c.buf r 0#u64 0#u64 = ok x := by -- audit:sat-ok proved have, not a premise
    intro x
    unfold tcb.write_registers_loop1
    rw [loop]
    have c1 : (0#u64 : U64) < 19#u64 := by decide
    have c0 : ¬ ((17#u64 : U64) < 0#u64) := by decide
    have add : (0#u64 + 17#u64 : Result U64) = ok 17#u64 := by rfl
    simp [tcb.write_registers_loop1.body, tcb.N_GP, tcb.N_FRAME, c1, c0, add]
  have hlen0 : (0#u64 : U64).val + 2 ≤ c.length.val := by scalar_tac
  refine WP.spec_mono (tcb.decode_write_registers.resumeG (ar := ar) s a c (P := fun _ => False) h hcur ht tne hlen0 hflags
    hbit hcount (by decide) (l0 _) (l1 _) (fun _ hb => hb.elim) (WritesIn.refl _ _) id hrrun hrsc hrsc0 hrrel hractive hrΩ
    hst hinq hsc hsc0 hbound hactive hnsp hΩ hready hsuff hdom haff hres) fun p hp => ?_
  obtain ⟨x, s', a'⟩ := p
  simp only [WP.uncurry'_pair] at hp ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, w, -⟩ := hp
  refine ⟨e1, e2, e3, e4, e5, e6, e7, w.mono fun b hb => ?_⟩
  rcases hb with hb | hb | hb
  · exact Or.inl hb
  · exact hb.elim
  · exact Or.inr hb

end

end Fl4ProofsA64.P1
