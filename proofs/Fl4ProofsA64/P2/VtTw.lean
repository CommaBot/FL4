-- GENERATED from Fl4Proofs/P2/AccessLvmTw.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line lvm, gen 8): **the acc walk of `local_vm_timer_irq`**, by reuse of the timer interrupt's walks

`localvm.handle_vm_timer_irq_local` is, by its text (`vtimer_eq`, gen 3), a block of checks (`vtimerHead`: the
timer interrupt's IRQ / plan checks, then the VM ones: `RUNNING_VM`, the bound notification `n` and quiet,
`vm_running`, `current_vm_ok`, `sched_quiet`) and the work `vtimerTail`, which is `handle_timer_irq_local`'s tail
with one `vcpu::check` of the current thread inserted before `check_budget` (and `finish` for the inline
`schedule; activate_thread; vcpu::check`). So an accepted run is

  VM head ; [`update_timestamp` … the three cases … ] ; `vcpu::check` (no-op) ; [`check_budget` ; `handle_interrupt`
  ; `schedule` ; `activate_thread`] ; `vcpu::check` (no-op)

and the bracketed parts are exactly what the timer interrupt's walks prove on the guarded store. Those walks were
split (gen 8, `P2/FootTimerIrqAcc.lean`, `P2/FootTimerIrqRG.lean`) into `irq_accG_quiet_core` /
`irq_accG_rr_core`, which take the facts `current_ok` gave instead of `current_ok` itself (the same facts
`current_vm_ok` gives) and return `IrqTailG`: every guarded call of the tail, plus the frame at the
`activate_thread` state (the current thread's non-link words, the `VFar` words). Here:

* `vm_running_true`; `vtimer_split` (the head read back), `vtimerTail_split` (the tail's
  equations, with `IrqCase` for its three cases), `vtimer_sel` (quiet, round-robin or fire, as `irq_sel`);
* `vtimerTail_replay` (the tail on another store answering each call as `st`), `vtimerHead.guardE`
  (`vtimerHead.guard` with the IRQ-state and plan answers given as equations);
* **`vtimer_accG`**: an accepted VM-timer run is the same run on any `GRd` / `GWr` store answering `IrqRd` /
  `IrqWr` (as the timer interrupt's `irq_accG`), the kernel-global words, the bound VCPU's `PENDING` and the bound
  notification's `TAIL_STATE`; both `vcpu::check`s are `vcpu.check_np` / `vcpu.check.guard_vmq` (PENDING = 0 and
  the notification quiet, the words unchanged: `IrqTailG.tK4` / `.fr4` at the `activate_thread` state, which
  `activate_id` keeps since the thread is `RUNNING_VM`). The fire case is a premise `hF` (as `irq_accG`'s).

No named premises (`hF`, the fire case, is discharged or named at the `LocalPath` level).

AArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): the declarations the VM-timer local path uses; a line
`-- a64: not ported` marks one left out; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.VtA  -- a64: x86_64 P2.AccessLvmPo
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.PathObl (ScAcc rhA tmA RdHead NodeSt)

/-! ## The run read back -/

section split
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

-- a64: not ported vm_running_true

set_option maxHeartbeats 4000000 in
/-- **An accepted VM-timer run, its checks read back** (module docstring). -/
theorem vtimer_split {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    ∃ (mx : U64) (tip : localtimer.TimerIrqPlan), layout.irq.MAX = ok mx ∧ ¬ irq > mx ∧
      interrupt.irq_state st s irq = ok interrupt.IRQ_TIMER ∧
      localtimer.plan_objects st s = ok tip ∧ localtimer.same_plan tip p = ok true ∧
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM ∧
      obj.Tcb.bound_ntfn st (L.curW s) s = ok n ∧ localvm.ntfn_quiet st s n = ok true ∧
      localvm.vm_running st s (L.curW s) = ok true ∧
      localvm.current_vm_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true ∧
      localtimer.sched_quiet st s (L.cpu s) = ok true ∧
      vtimerTail st ar s a irq p (L.curW s) (L.cscW s) (L.cpu s) = ok (true, s', a') := by
  rw [vtimer_eq] at h
  unfold vtimerHead at h
  rw [L.cur_cpu_eq] at h
  simp only [bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨mx, emx, h⟩ := bind_eq_ok h
  by_cases c1 : irq > mx
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  obtain ⟨i1, ei1, h⟩ := bind_eq_ok h
  by_cases c2 : (i1 != interrupt.IRQ_TIMER) = true
  · rw [if_pos c2] at h; simp at h
  rw [if_neg c2] at h
  have hi1 : i1 = interrupt.IRQ_TIMER := by by_contra hne; exact c2 (bne_iff_ne.mpr hne)
  subst hi1
  obtain ⟨tip, etip, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  rw [cur_thread_ok, eq_of_spec_fd (sched.cur_sc.spec (L := L) s)] at h
  simp only [bind_ok] at h
  rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)] at h
  simp only [bind_ok] at h
  by_cases c3 : (L.mem s (stA (L.curW s)) != sched.TS_RUNNING_VM) = true
  · rw [if_pos c3] at h; simp at h
  rw [if_neg c3] at h
  have hst : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    by_contra hne; exact c3 (bne_iff_ne.mpr hne)
  obtain ⟨i3, e3, h⟩ := bind_eq_ok h
  by_cases c4 : (i3 != n) = true
  · rw [if_pos c4] at h; simp at h
  rw [if_neg c4] at h
  have e3' : i3 = n := by by_contra hne; exact c4 (bne_iff_ne.mpr hne)
  subst e3'
  obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, eb2, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, eb3, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  exact ⟨mx, tip, emx, c1, ei1, etip, eb, hst, e3, eb1, eb2, eb3, eb4, h⟩

-- a64: not ported vtimerTail_split

/-- **An accepted VM-timer run is quiet, round-robin or fire** (`irq_sel`'s cases). -/
theorem vtimer_sel {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    IrqQuiet st ar s a ∨ IrqFire st ar s a := by  -- a64: no round-robin case
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, et⟩ := vtimer_split ar h
  obtain ⟨s1, a1, now, i2, b4, due, -, -, -, -, -, eu, enow, -, ei2, eb4, edue, hc, -⟩ :=  -- a64
    vtimerTail_split ar et
  have key : ∀ s1' a1' now' i2' b4' due', sched.update_timestamp st ar s a = ok (s1', a1') →
      sched.cur_time st s1' = ok now' → sched.consumed st s1' = ok i2' →
      sporadic.sufficient st ar s1' a1' (L.cscW s) i2' = ok b4' →
      localtimer.timer_due st s1' (L.cpu s) now' = ok due' → b4' = b4 ∧ due' = due := by
    intro s1' a1' now' i2' b4' due' eu' enow' ei2' eb4' edue'
    rw [eu] at eu'
    have e1 := ok_inj_ff eu'
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    rw [enow] at enow'
    obtain rfl := ok_inj_ff enow'
    rw [ei2] at ei2'
    obtain rfl := ok_inj_ff ei2'
    rw [eb4] at eb4'
    rw [edue] at edue'
    exact ⟨(ok_inj_ff eb4').symm, (ok_inj_ff edue').symm⟩
  cases hc with
  | quiet h4 hd =>
    refine Or.inl fun s1' a1' now' i2' b4' due' e1 e2 e3 e4 e5 => ?_
    obtain ⟨rfl, rfl⟩ := key s1' a1' now' i2' b4' due' e1 e2 e3 e4 e5
    exact ⟨h4, hd⟩
  | fire h4 hd _ _ _ =>  -- a64: VtCase
    refine Or.inr fun s1' a1' now' i2' b4' due' e1 e2 e3 e4 e5 => ?_
    obtain ⟨rfl, rfl⟩ := key s1' a1' now' i2' b4' due' e1 e2 e3 e4 e5
    exact ⟨h4, hd⟩

end split

/-! ## Replaying the work, and the head with given answers -/

section replay
variable {S : Type} {st st' : machine.Store S} {A : Type} (ar : machine.Arch A)

-- a64: not ported vtimerTail_replay

end replay

section headE
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

/-- **`vtimerHead.guard` with the IRQ-state and plan answers given as equations** (`IrqTailG.gi1` / `.gtip`). -/
theorem vtimerHead.guardE (s : S) {A : Type} (a : A) (irq : U64) (p : localtimer.TimerIrqPlan) (n csc : U64)
    (gi1 : interrupt.irq_state gS s irq = interrupt.irq_state st s irq)
    (gtip : localtimer.plan_objects gS s = localtimer.plan_objects st s)
    (hcsc : sched.cur_sc st s = ok csc) (hR : LvmRd st R s (L.curW s) csc)
    (hn : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    {T1 T2 : U64 → U64 → U64 → Result (Bool × S × A)}
    (hT : T1 (L.curW s) csc (L.cpu s) = T2 (L.curW s) csc (L.cpu s)) :
    vtimerHead gS s a irq p n T1 = vtimerHead st s a irq p n T2 := by
  unfold vtimerHead
  rw [PathObl.gst_cur_cpu, L.cur_cpu_eq]
  simp only [bind_ok]
  rw [gi1, gtip,
    PathObl.sched.cur_thread.guard s hR.cur, cur_thread_ok, PathObl.sched.cur_sc.guard s hR.curSc, hcsc]
  simp only [bind_ok]
  rw [PathObl.obj.Tcb.state.guard _ s hR.state, PathObl.obj.Tcb.bound_ntfn.guard _ s hR.bntfn,
    PathObl.localvm.ntfn_quiet.guard s n hn, vm_running.guard s _ hR.rv,  -- a64
    PathObl.localvm.current_vm_ok.guard s _ _ _ hR.idle hR.aff hR.yld hR.sc hR.scCore hR.dom hR.curDom,  -- a64
    sched_quiet.guard s hR.act hR.domTime hR.ipi hR.ipiHi, hT]  -- a64

end headE

/-! ## The walk -/

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 16000000 in
/-- **An accepted VM-timer run on the guarded store**, quiet or round-robin, the fire case a premise (module
docstring). `v` is the current thread's bound VCPU (`hvb`). -/
theorem vtimer_accG {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : IrqOk st s → ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hIq : IrqOk st s → ∀ i, interrupt.state_off irq = ok i → R (core.num.U64.wrapping_add (L.ksb s) i))
    (hD1 : IrqOk st s → R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : IrqOk st s → R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hRn : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (fN : n ≠ 0#u64 → VFar st T Cs Scs Z s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (hF : IrqFire st ar s a → localvm.handle_vm_timer_irq_local gS ar s a irq p n = ok (true, s', a'))
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    localvm.handle_vm_timer_irq_local gS ar s a irq p n = ok (true, s', a') := by
  have hsel := vtimer_sel ar h
  obtain ⟨mx, tip, emx, hle, ei1, etip, eb, hstv, en, enq, evr, eok, eq, et⟩ := vtimer_split ar h
  obtain ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, ecb,  -- a64
    ehi, efin⟩ := vtimerTail_split ar et
  obtain ⟨s5, a5, s6, a6, t, esc, eac, ett, evc5⟩ := vfinish_split ar efin
  have hv0 := vm_running_true evr  -- a64: `RUN_VCPU ≠ 0`
  have hnq := nq_true enq
  obtain ⟨haff, hy0, hsct, hcore⟩ := PathObl.vxa_current_vm_ok_true eok  -- a64
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hX := hI.2.2.1
  have hS := hI.2.2.2.2
  have hO := hX.1
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hO hS hcs
  -- `s → s1`: the timestamp update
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
  -- the guarded store: what it admits (a64: no `vcpu::check` before `check_budget`)
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  have nR : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) := fun o h1 h2 =>
    gRd hok _ (nodeAt_aligned hN h1 h2) (Or.inl ⟨o, h1, h2, rfl⟩)
  have cR : ∀ K : U64, 256 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3576 ≤ K.val) →
      K.val ≠ 3496 → K.val ≠ 3504 → R (core.num.U64.wrapping_add (L.curW s) K) := fun K h1 h2 h3 h4 h5 h6 =>
    gRd hok _ (field_aligned ht' h2 h3) (Or.inr (Or.inl ⟨K, h1, h2, h3, h4, h5, h6, rfl⟩))
  have scR : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → Aligned b → R b := fun b hb ha =>
    gRd hok _ ha (Or.inr (Or.inr (Or.inl hb)))
  have rSt : R (stA (L.curW s)) := by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rVc : R (core.num.U64.wrapping_add (L.curW s) 3672#u64) :=  -- a64: `RUN_VCPU`
    cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rBn : R (core.num.U64.wrapping_add (L.curW s) 3368#u64) :=
    cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rMx : R (maxA (L.cscW s)) := scR _ hcq.2.2.2.1 hcq.2.2.2.2
  have rCore : R (scCoreA (L.cscW s)) := by
    obtain ⟨hP, hz⟩ := hO.sc _ hcs
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
    have hcv : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
    exact scR _ ⟨by unfold scCoreA; rw [hv]; omega, by unfold scCoreA; rw [hv, hcv]; omega⟩
      (by unfold Aligned scCoreA; rw [hv, hcv]; omega)
  have hR : LvmRd st R s (L.curW s) (L.cscW s) :=
    { cur := nR _ (by rw [curth_val]; omega) (by rw [curth_val])
      curSc := nR _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      rv := rVc  -- a64
      bntfn := rBn
      aff := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      yld := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      sc := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      scCore := rCore
      idle := nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
      dom := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      curDom := hD1 hok
      state := rSt
      maxA := by rw [hsct]; exact rMx
      inq := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      act := nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      domTime := hD2 hok
      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])
      ipiHi := nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]) }  -- a64
  -- the tail, quiet or round-robin, by the timer interrupt's cores
  have ecpu : st.cur_cpu s = ok (L.cpu s) := by rw [L.cur_cpu_eq]
  have ecsc : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec (L := L) s)
  have hwS : IrqOk st s → L.mem s (stA (L.curW s)) = sched.TS_RESTART → ∀ X,
      L.mem X (stA (L.curW s)) = sched.TS_RESTART → L.mem X (affA (L.curW s)) = L.cpu s →
      gS.write X (stA (L.curW s)) sched.TS_RUNNING = st.write X (stA (L.curW s)) sched.TS_RUNNING :=
    fun _ hr => absurd (hstv.symm.trans hr) (by simp [sched.TS_RUNNING_VM, sched.TS_RESTART])
  have fin : IrqTailG st gS ar R T Cs Scs Z s a irq (L.cpu s) (L.curW s) (L.cscW s) now i2 p b4 s1 s3 s4 s5 s6
      a1 a3 a4 a5 t → due = false →
      localvm.handle_vm_timer_irq_local gS ar s a irq p n = ok (true, s', a') := by
    intro G hd
    subst hd
    have et' := G.et
    subst et'
    -- `activate_thread` keeps the `RUNNING_VM` thread
    have hy5 : L.mem s5 (yieldA (L.curW s)) = 0#u64 := by
      unfold yieldA; rw [G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hy0
    have hs5 : L.mem s5 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
      rw [stA_eq, G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]
    have eac' := activate_nr ar s5 a5  -- a64: x86_64 `activate_id`
      (by rw [G.cur4]; exact hy5)
      (by rw [G.cur4, hs5, hstv]; simp [sched.TS_RUNNING_VM, sched.TS_RESTART])
    rw [eac'] at eac
    obtain ⟨rfl, rfl⟩ : s5 = s6 ∧ a5 = a6 := by
      have e := ok_inj_ff eac
      simp only [Prod.mk.injEq] at e
      exact e
    -- the final `vcpu.check` reads its words only (a64: AArch64's `vcpu::check`, `vcpu.check.guard_idle`)
    have hb5 : L.mem s5 (boundA (L.curW s)) = n := by
      unfold boundA; rw [G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]
      rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en
    have hr5 : L.mem s5 (runVcpuA (L.curW s)) ≠ 0#u64 := by
      unfold runVcpuA; rw [G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hv0
    have hq5 : n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n s5 = ok x → x ≠ obj.NTFN_ACTIVE := fun hn x ex =>
      hnq hn x (by rw [← ntfn_state_congr (G.fr4 _ (fN hn))]; exact ex)
    have gvc5 := PathObl.vcpu.check.guard_idle (gS := gS) ar s5 a5 (L.curW s) G.rSt rVc hr5 rBn
      (fun h0 => by rw [hb5] at h0 ⊢; exact ⟨hRn h0, hq5 h0⟩)
    have gfin : localvm.finish gS ar s4 a4 = ok (s', a') := by
      unfold localvm.finish
      rw [G.gsc, esc]
      simp only [bind_ok, uncurry_apply_pair]
      rw [G.gac, eac']
      simp only [bind_ok, uncurry_apply_pair]
      rw [G.gt, ett]
      simp only [bind_ok]
      rw [gvc5]
      exact evc5
    have hTl : vtimerTail gS ar s a irq p (L.curW s) (L.cscW s) (L.cpu s) =
        vtimerTail st ar s a irq p (L.curW s) (L.cscW s) (L.cpu s) := by
      rw [et]
      exact vtimerTail_replay ar eu G.gu enow G.gnow erel G.gb3 ei2 G.gi2 eb4 G.gb4 edue G.gdue hc
        (fun h => nomatch h) (fun h => nomatch h) ecb G.gcb ehi G.ghi gfin  -- a64
    rw [vtimer_eq, vtimerHead.guardE (gS := gS) s a irq p n (L.cscW s) G.gi1 G.gtip ecsc hR
      hRn (T1 := vtimerTail gS ar s a irq p) (T2 := vtimerTail st ar s a irq p) hTl,
      ← vtimer_eq]
    exact h
  rcases hsel with hq | hq  -- a64: no round-robin case
  · obtain ⟨rfl, rfl⟩ := hq s1 a1 now i2 b4 due eu enow ei2 eb4 edue
    exact fin (irq_accG_quiet_core ar hA hI gRd gWr hIq hD1 hD2 hwS ecpu emx hle ei1 etip eb (cur_thread_ok s)
      ecsc haff hsct hcore hy0 eq eu enow erel ei2 eb4 edue ecb ehi esc eac ett) rfl
  · exact hF hq

end main

end Fl4ProofsA64.P2
