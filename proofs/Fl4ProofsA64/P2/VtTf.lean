-- GENERATED from Fl4Proofs/P2/AccessLvmTf.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line lvm, gen 9): **`local_vm_timer_irq`'s fire case when the signal wakes nobody**

The timer interrupt's fire walk split over its prefix as the quiet / round-robin walks were in gen 8:
`irq_accG_fire_core` (`P2/FootTimerFireP.lean`: the checks, `update_timestamp`, `check_budget`,
`handle_interrupt`, from the facts `current_ok` gave) and `fire_tail_nw_core` (`P2/FootTimerFireNw.lean`: `fire`,
`schedule`, `activate_thread` when `NoWake`, returning the frame at the `schedule` result instead of the final
`vcpu::check`). Here:

* `fireTail_vm`: an accepted `fireTail` whose notification is quiet, idle or not waiting, and bound to a thread
  running a VM is impossible (`fireTail_idle`);
* **`vtimer_accG_fnw`**: an accepted VM-timer run in the fire case with `NoWake` is the same run on any `GRd` /
  `GWr` store answering `FireRd` / `FireWr` (as `fire_tail_nw`), the kernel-global words, the IRQ state word, a
  declined-or-not `fire_ok` (`gfire`), the tree's deadline / height writes (`hwH` / `hwD`), the bound VCPU's
  `PENDING` and the bound notification's `TAIL_STATE`. Both `vcpu::check`s are no-ops (`vcpu.check_np` /
  `vcpu.check.guard_vmq`): the fire's writes miss `PENDING` (`sP`: not the due notification's state / badge word)
  and the bound notification's `TAIL_STATE` (the due notification is not the current thread's: an idle bound
  notification of a thread running a VM declines `fire_ok`, `fireTail_vm`);
* `fire_rdV` / `fire_wrV`: `FireRd` / `FireWr` under `ownV` (typed regions: `rpV`, `wpermV_of_own'`) from
  `VexitEnt`'s layout fields;
* **`vtimer_acc_fnw_own`**: `PathObl.acc` of that case on `guard st (VexitRS …) (VexitWS …)` from `VtmEnt` and
  `hNt`; **`vtimer_move_fnw`**: its `PathObl.move` (`fire_wr_nondecV`, `stepOK_height` / `stepOK_deadline`, `hM`);
* **`vtimer_localPathW`**: `vtimer_localPath` with `hF` / `hFm` asked only for the waking fire case.

Premises: `VtmEnt`, `hNt` (P1's notifications typed in `H`), and for `move` **`hM` [J]** (the map memory agrees
with the entry on every thread's `AFFINITY`, as `IrqEntK.mem`). The waking fire case (`¬ NoWake`: the due
notification wakes its waiting / receiving thread, then `schedule` may switch) stays [W] `hF` / `hFm` of
`vtimer_localPathW`.

AArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): the declarations the VM-timer local path uses; a line
`-- a64: not ported` marks one left out; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.VtTw  -- a64: x86_64 P2.AccessLvmTj
import Fl4ProofsA64.P2.FootTimerFireOwn
import Fl4ProofsA64.P2.FootTimerFireAk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Owner)

section help
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **An accepted `fireTail` cannot signal a quiet notification bound to a thread running a VM** (module
docstring). -/
theorem fireTail_vm {s : S} {cpu c : U64} {ct : obj.Tcb} {p : localtimer.TimerIrqPlan}
    (h : fireTail st s cpu ct p = ok true) (hn : p.ntfn ≠ 0#u64)
    (hA : L.epState s p.ntfn ≠ obj.NTFN_ACTIVE)
    (hW : L.epState s p.ntfn = obj.NTFN_IDLE ∨ L.epState s p.ntfn ≠ obj.NTFN_WAITING)
    (hbt : L.mem s (ntfnBtA p.ntfn) = c) (hc0 : c ≠ 0#u64) (hst : L.mem s (stA c) = sched.TS_RUNNING_VM) :
    False := by
  by_cases hI : L.epState s p.ntfn = obj.NTFN_IDLE
  · obtain ⟨e1, e2⟩ := fireTail_idle h hn hI (by rw [hbt]; exact hc0)
    rw [hbt] at e1
    rw [← e1] at e2
    exact e2 hst
  · have hW' := hW.resolve_left hI
    unfold fireTail at h
    rw [if_neg hn, eq_of_spec_fd (obj.Ntfn.state.spec (L := L) s _)] at h
    simp only [bind_ok] at h
    rw [if_neg hA, if_neg hI, if_neg hW'] at h
    exact Bool.false_ne_true (ok_inj_ff h)

end help

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 32000000 in
/-- **An accepted VM-timer run in the fire case, nobody woken, on the guarded store** (module docstring). -/
theorem vtimer_accG_fnw {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    (gRd : IrqOk st s → (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) →
      ∀ w, Aligned w → FireRd st T Z s w → R w)
    (gWr : IrqOk st s → (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) →
      ∀ w, Aligned w → FireWr st T Z s w → w ≠ stA (L.curW s) → W w)
    (hIq : ∀ i, interrupt.state_off irq = ok i → R (core.num.U64.wrapping_add (L.ksb s) i))
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (gfire : ∀ (s1 : S), L.ksb s1 = L.ksb s → L.cpu s1 = L.cpu s →
      (∀ b, Aligned b → b ≠ ctA (L := L) s → b ≠ cnA (L := L) s → L.mem s1 b = L.mem s b) → ∀ now : U64,
      localtimer.fire_ok gS s1 (L.cpu s) (L.curW s) p now = localtimer.fire_ok st s1 (L.cpu s) (L.curW s) p now)
    (hwH : ∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y →
      (L.mem X (tdA y) ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val ∧ v.val >>> 8 = (L.cpu s).val) →
      gS.write X (thA y) v = st.write X (thA y) v)
    (hwD : ∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y → L.mem X (affA y) = L.cpu s →
      L.mem s (affA y) = L.cpu s →
      (L.mem X (tdA y) ≠ 0#u64 ∨ v ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val) →
      gS.write X (tdA y) v = st.write X (tdA y) v)
    (hRn : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (fN : n ≠ 0#u64 → VFar st T Cs Scs Z s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (hq : IrqFire st ar s a) (hNW : NoWake st s)
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    localvm.handle_vm_timer_irq_local gS ar s a irq p n = ok (true, s', a') := by
  obtain ⟨mx, tip, emx, hle, ei1, etip, eb, hstv, en, enq, evr, eok, eq, et⟩ := vtimer_split ar h
  obtain ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, ecb,  -- a64
    ehi, efin⟩ := vtimerTail_split ar et
  obtain ⟨s5, a5, s6, a6, t, esc, eac, ett, evc5⟩ := vfinish_split ar efin
  have hv0 := vm_running_true evr  -- a64: `RUN_VCPU ≠ 0`
  have hnq := nq_true enq
  obtain ⟨haff, hy0, hsct, hcore⟩ := PathObl.vxa_current_vm_ok_true eok  -- a64
  obtain ⟨rfl, rfl⟩ := hq s1 a1 now i2 b4 due eu enow ei2 eb4 edue
  have efo : localtimer.fire_ok st s1 (L.cpu s) (L.curW s) p now = ok true := by
    cases hc with
    | quiet _ hd => exact absurd hd (by decide)
    | fire _ _ hf _ _ => exact hf  -- a64: VtCase
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hX := hI.2.2.1
  have hS := hI.2.2.2.2
  have hO := hX.1
  have hSg := hI.2.2.2.1
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hO hS hcs
  -- `s → s1`: the timestamp update
  obtain ⟨n1, -, er⟩ := ut_now ar hA hN eu
  simp only at er
  have k1 : L.ksb s1 = L.ksb s := by rw [er, utW_ksb]
  have c1 : L.cpu s1 = L.cpu s := by rw [er, utW_cpu]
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
  -- the due thread and its notification (a64: no `vcpu::check` before `check_budget`)
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  have hTm := fire_tmHere etip eb efo
  obtain ⟨hTM0, hpN⟩ := plan_ntfn etip eb efo
  have gRd' := gRd hok hTm
  have gWr' := gWr hok hTm
  -- a64: `ok1` reads the plan's notification state (an `FNt` word)
  have gns : p.ntfn ≠ 0#u64 → obj.Ntfn.state gS p.ntfn s1 = obj.Ntfn.state st p.ntfn s1 := by
    intro hn0
    have hb0 : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 := by
      rw [← hpN]; exact hn0
    obtain ⟨r1, r2⟩ := hO.ntP _ (hX.2.2.bnd _ (tmin_facts (BXI.blk hI) hcC hTM0).1 hb0)
    have hv : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
    rw [hpN]
    exact PathObl.obj.Ntfn.state.guard (gS := gS) _ s1 (gRd' _
      (by unfold Aligned; rw [ntfn_word_val r1 r2 (by rw [hv]; omega)]; omega)
      (Or.inr (Or.inr ⟨hTM0, hb0, _, by rw [hv]; omega, by rw [hv], rfl⟩)))
  -- the guarded store: what it admits
  have nR : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) := fun o h1 h2 =>
    gRd' _ (nodeAt_aligned hN h1 h2) (Or.inl (Or.inl ⟨o, h1, h2, rfl⟩))
  have cR : ∀ K : U64, 256 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3576 ≤ K.val) →
      K.val ≠ 3496 → K.val ≠ 3504 → R (core.num.U64.wrapping_add (L.curW s) K) := fun K h1 h2 h3 h4 h5 h6 =>
    gRd' _ (field_aligned ht' h2 h3) (Or.inl (Or.inr (Or.inl ⟨K, h1, h2, h3, h4, h5, h6, rfl⟩)))
  have scR : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → Aligned b → R b := fun b hb ha =>
    gRd' _ ha (Or.inl (Or.inr (Or.inr (Or.inl hb))))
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
      curDom := hD1
      state := rSt
      maxA := by rw [hsct]; exact rMx
      inq := cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      act := nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      domTime := hD2
      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])
      ipiHi := nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]) }  -- a64
  have ecpu : st.cur_cpu s = ok (L.cpu s) := by rw [L.cur_cpu_eq]
  have ecsc : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec (L := L) s)
  -- the prefix and the fire tail, by the timer interrupt's cores
  have G := irq_accG_fire_core (gS := gS) ar hA hI (fun _ w ha hw => gRd' w ha (Or.inl hw))
    (fun _ w ha hw hn => gWr' w ha (Or.inl hw) hn) (fun _ => hIq) (fun _ => hD1) (fun _ => hD2) ecpu emx hle ei1
    etip eb (cur_thread_ok s) ecsc haff hsct hcore eq eu enow erel ei2 eb4 edue efo ecb ehi
  obtain ⟨gsc, rSt', post⟩ := fire_tail_nw_core (gS := gS) ar hA hI hNt hok gRd' gWr' hD2
    (fun hr => absurd (hstv.symm.trans hr) (by simp [sched.TS_RUNNING_VM, sched.TS_RESTART])) hwH hwD hNW etip eb eq
    hy0 eu enow erel ei2 eb4 edue efo ecb emx hle ei1 ehi
  obtain ⟨hcur4, tK4, fr4, gac, post5⟩ := post s5 a5 esc
  -- the due notification is not the current thread's bound one
  have hnN : n ≠ 0#u64 → L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 →
      ¬ SaD (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))))
      (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := by
    intro hn0 hNF0 hsd
    have hbn : L.mem s (boundA (L.curW s)) = n := by
      rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en
    have hnNt : n ∈ Nt := by rw [← hbn]; exact hX.2.2.bnd _ hcT (by rw [hbn]; exact hn0)
    have q1 := (tmin_facts (BXI.blk hI) hcC hTM0).1
    obtain ⟨p1, p2⟩ := hO.ntP _ hnNt
    have eTS : core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE = epTSA n := by
      apply UScalar.eq_of_val_eq
      unfold epTSA
      simp [core.num.U64.wrapping_add_val_eq, layout.ntfn.TAIL_STATE, layout.ep.TAIL_STATE]
    have hNNt := hX.2.2.bnd _ q1 hNF0
    obtain ⟨r1, r2⟩ := hO.ntP _ hNNt
    -- the two notifications coincide
    have eN : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) = n := by
      rcases hsd with e | e
      · rw [eTS] at e
        apply UScalar.eq_of_val_eq
        have ev := congrArg UScalar.val e
        rw [epTSA_val' (by omega), epTSA_val' (by omega)] at ev
        omega
      · exfalso
        rw [eTS] at e
        have ev := congrArg UScalar.val e
        rw [epTSA_val' (by omega), ntfnBdA_val ⟨r1, r2⟩] at ev
        omega
    -- its state and bound thread at `s1`
    have oT : OutsideObjs st T Cs s (epTSA n) := by rw [← eTS]; exact (fN hn0).1
    have oBt : OutsideObjs st T Cs s (ntfnBtA n) := h0.omega _ (hSg.sub _ (hO.ntB n hnNt).2)
    have eSt1 : L.epState s1 n = L.epState s n := by unfold LawfulStore.epState; rw [hout1 _ oT]
    have hbt : L.mem s1 (ntfnBtA n) = L.curW s := by
      rw [hout1 _ oBt, ← hbn]; exact hX.2.2.bs.tb _ hcT (by rw [hbn]; exact hn0)
    have hst1 : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING_VM := by
      rw [stA_eq, htcb1 hcT (by simp) (by simp), ← stA_eq]; exact hstv
    have hA1 : L.epState s1 n ≠ obj.NTFN_ACTIVE := by
      rw [eSt1]
      exact hnq hn0 _ (eq_of_spec_fd (obj.Ntfn.state.spec (L := L) s n))
    have hpn : p.ntfn = n := hpN.trans eN
    have hW1 : L.epState s1 n = obj.NTFN_IDLE ∨ L.epState s1 n ≠ obj.NTFN_WAITING := by
      rw [eSt1]
      have hNW' := hNW
      unfold NoWake at hNW'
      rw [eN] at hNW'
      rcases hNW' with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd e hn0
      · exact Or.inr e
      · exact Or.inl e
    rw [← hpn] at hA1 hW1 hbt
    exact fireTail_vm (fire_ok_tail efo) (by rw [hpn]; exact hn0) hA1 hW1 hbt
      (fun e => ht'.ne0 (by rw [e]; simp)) hst1
  -- `activate_thread` keeps the `RUNNING_VM` thread
  have hy5 : L.mem s5 (yieldA (L.curW s)) = 0#u64 := by
    unfold yieldA; rw [tK4 _ (by simp) (by simp) (Or.inl (by simp))]; exact hy0
  have hs5 : L.mem s5 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
    rw [stA_eq, tK4 _ (by simp) (by simp) (Or.inl (by simp))]
  have eac' := activate_nr ar s5 a5  -- a64: x86_64 `activate_id`
    (by rw [hcur4]; exact hy5)
    (by rw [hcur4, hs5, hstv]; simp [sched.TS_RUNNING_VM, sched.TS_RESTART])
  have eac2 := eac
  rw [eac'] at eac2
  obtain ⟨rfl, rfl⟩ : s5 = s6 ∧ a5 = a6 := by
    have e := ok_inj_ff eac2
    simp only [Prod.mk.injEq] at e
    exact e
  obtain ⟨gt, -, -⟩ := post5 s5 a5 eac
  have ht : t = L.curW s := by
    rw [cur_thread_ok, hcur4] at ett
    exact (ok_inj_ff ett).symm
  subst ht
  -- the final `vcpu.check` reads its words only (a64: AArch64's `vcpu::check`, `vcpu.check.guard_idle`)
  have hb5 : L.mem s5 (boundA (L.curW s)) = n := by
    unfold boundA; rw [tK4 _ (by simp) (by simp) (Or.inl (by simp))]
    rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en
  have hr5 : L.mem s5 (runVcpuA (L.curW s)) ≠ 0#u64 := by
    unfold runVcpuA; rw [tK4 _ (by simp) (by simp) (Or.inr (by simp))]; exact hv0
  have hq5 : n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n s5 = ok x → x ≠ obj.NTFN_ACTIVE := fun hn x ex =>
    hnq hn x (by rw [← ntfn_state_congr (fr4 _ (fN hn) (fun ⟨h1, h2⟩ => hnN hn h1 h2))]; exact ex)
  have gvc5 := PathObl.vcpu.check.guard_idle (gS := gS) ar s5 a5 (L.curW s) rSt' rVc hr5 rBn
    (fun h0 => by rw [hb5] at h0 ⊢; exact ⟨hRn h0, hq5 h0⟩)  -- a64
  have gfin : localvm.finish gS ar s4 a4 = ok (s', a') := by
    unfold localvm.finish
    rw [gsc, esc]
    simp only [bind_ok, uncurry_apply_pair]
    rw [gac, eac']
    simp only [bind_ok, uncurry_apply_pair]
    rw [gt, ett]
    simp only [bind_ok]
    rw [gvc5]
    exact evc5
  have gfire1 := gfire s1 k1 c1 m1 now
  have hTl : vtimerTail gS ar s a irq p (L.curW s) (L.cscW s) (L.cpu s) =
      vtimerTail st ar s a irq p (L.curW s) (L.cscW s) (L.cpu s) := by
    rw [et]
    exact vtimerTail_replay ar eu G.gu enow G.gnow erel G.gb3 ei2 G.gi2 eb4 G.gb4 edue G.gdue hc
      (fun _ => gfire1) (fun _ => gns) ecb G.gcb ehi G.ghi gfin  -- a64
  rw [vtimer_eq, vtimerHead.guardE (gS := gS) s a irq p n (L.cscW s) G.gi1 G.gtip ecsc hR
    hRn (T1 := vtimerTail gS ar s a irq p) (T2 := vtimerTail st ar s a irq p) hTl,
    ← vtimer_eq]
  exact h

end main

section own
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}

-- a64: not ported fnt_ownEV

-- a64: not ported fnt_ownV

-- a64: not ported fire_rdV

-- a64: not ported fire_wrV

-- a64: not ported fire_wr_nondecV

-- a64: not ported pending_not_sad

variable {A : Type} (ar : machine.Arch A) {lk : S → U64 → Prop}

-- a64: not ported vtimer_acc_fnw_own


-- a64: not ported vtimer_move_fnw

end own


section lp
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {irq n : U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
  {p : SProg Bool} {m : U64 → U64}

-- a64: not ported vtimer_localPathW

end lp

end Fl4ProofsA64.P2
