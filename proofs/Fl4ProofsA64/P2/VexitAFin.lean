/-
# P2 (AArch64 vcpu run, line P2-A64V gen 4): the exit's `finish` at a resume state on a guarded store

`localvm.finish` (`schedule`, `activate_thread`, `vcpu.check` of the current thread) at a state `X` where the
exit's checks left nothing to do: the action is `RESUME_CURRENT`, no timer and no release is due, and the current
thread `ct` (yielding to nobody, `RUNNING` after `complete_run`) runs on the current SC. Composed from P2-A64T's
generated guards, no `schedule` guard of its own (Architect 19:48Z):

* `schedule`: `Fl4ProofsA64.P2.sched.schedule.guard_nodue` (`P2/FootTimerSetG.lean`) with its `hsw` / `hfr` from
  `Fl4ProofsA64.P2.resume_hsw_hfr` (`P2/FootTimerSetR.lean`); this pair is x86_64 `AccessLvmFin`'s
  `sched.schedule.guard_resumeP`, composed in place (no port needed);
* the real `schedule` is `schedTail` (`schedule_resume`), whose writes (`schedTail_fp`) miss `ct`'s words and the
  `CUR_THREAD` node word, so `ct` is still current, yields to nobody and is `RUNNING` at `activate_thread`;
* `activate_thread`: `Fl4ProofsA64.P2.activate_thread.gw` (`P2/FootTimerIrqAcc.lean`; a `RUNNING` thread does
  not restart, so its `STATE` write premise is vacuous), its writes `activate_fp`;
* the last `vcpu.check` of `ct` (`RUNNING`, not `RUNNING_VM`): `PathObl.vcpu.check.guard_nvm`.

**`vxa_finish`**: `localvm.finish gS = localvm.finish st` at `X`, from P1 facts at `X` (placement, the current
SC's `SCq`, `resume_hsw_hfr`'s release-head facts) and the guard sets covering this core's node, the current SC,
`ct`'s `YIELD_TO` / `STATE` / `SC` / `IN_QUEUES` / `FAULT_IP` (read) and `NEXT_IP` (write), `DOMAIN_TIME`, the
release head's SC and the earliest timer's deadline.

No named premises (hypotheses only).
-/
import Fl4ProofsA64.P2.VexitAAcc
import Fl4ProofsA64.P2.FootTimerIrqAcc
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.PathObl (ScAcc rhA tmA RdHead NodeSt)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
variable {T Cs Ω : Set U64}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **The exit's `finish` at a resume state runs the same on the guarded store** (module docstring). -/
theorem vxa_finish (hA : P0.ArchTotal ar) (X : S) (a : A) {zc : Nat}
    (hcC : L.cpu X ∈ Cs) (hN : NodePlaced st T X (L.cpu X)) (hTp : TcbPlaced T)
    (homega : ∀ b ∈ Ω, OutsideObjs st T Cs X b) (hct : L.curW X ∈ T)
    (hsame : L.mem X (scA (L.curW X)) = L.cscW X) (hc : SCq st X Ω (L.cscW X) zc)
    (hmx : L.rmax X (L.cscW X) ≠ 0#u64)
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X (L.cpu X) o) ∧ W (L.nodeAt X (L.cpu X) o))
    (hSc : ScAcc R W (L.cscW X) zc) (hsc : R (scA (L.curW X)))
    (hdt : R (core.num.U64.wrapping_add (L.ksb X) layout.ks.DOMAIN_TIME))
    (hrs : L.mem X (rhA (L := L) X) ≠ 0#u64 → ∃ zr, L.mem X (rhA (L := L) X) ∈ T ∧
      R (scA (L.mem X (rhA (L := L) X))) ∧
      SCq st X Ω (L.mem X (scA (L.mem X (rhA (L := L) X)))) zr ∧
      L.rmax X (L.mem X (scA (L.mem X (rhA (L := L) X)))) ≠ 0#u64 ∧
      (∀ b, InSC (L.mem X (scA (L.mem X (rhA (L := L) X)))) zr b → Aligned b → R b) ∧
      (L.mem X (scA (L.mem X (rhA (L := L) X))) ≠ L.cscW X →
        ∀ b, InSC (L.mem X (scA (L.mem X (rhA (L := L) X)))) zr b → Outside b (L.cscW X) zc) ∧
      (L.mem X (scA (L.mem X (rhA (L := L) X))) = L.cscW X → zr = zc))
    (htd : L.mem X (tmA (L := L) X) ≠ 0#u64 → L.mem X (tmA (L := L) X) ∈ T ∧
      R (core.num.U64.wrapping_add (L.mem X (tmA (L := L) X)) 3528#u64))
    (hT : L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem X (L.nodeAt X (L.cpu X) layout.node.CUR_TIME) <
        L.mem X (tdA (L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN))))
    (h2 : L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD) ≠ 0#u64 →
      R (scA (L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD))) ∧
      RdHead (L := L) R X (L.mem X (scA (L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD)))))
    (hRl : RelNone st X) (ha : L.actionW X = sched.ACTION_RESUME_CURRENT)
    (hy0 : L.mem X (yieldA (L.curW X)) = 0#u64) (hrun : L.mem X (stA (L.curW X)) = sched.TS_RUNNING)
    (rYt : R (yieldA (L.curW X))) (rSt : R (stA (L.curW X))) (rFi : R (regA (L.curW X) layout.reg.FAULT_IP))
    (wNx : W (regA (L.curW X) layout.reg.NEXT_IP)) (rIq : R (inqA (L.curW X))) :
    localvm.finish gS ar X a = localvm.finish st ar X a := by
  have hta := hTp _ hct
  have hres := resume_hsw_hfr (gS := gS) ar hA X a hcC hN hTp homega hct hsame hc hmx hNd hSc hsc hdt hrs htd
  have gsc : sched.schedule gS ar X a = sched.schedule st ar X a :=
    sched.schedule.guard_nodue ar X a hNd (fun hne => (htd hne).2) hT h2 hRl ha hres.1 hres.2
  have hcu : (layout.node.CUR_THREAD).val < 4288 ∧ (layout.node.CUR_THREAD).val % 8 = 0 := by
    rw [curth_val]; omega
  have hsa : (layout.node.SCHED_ACTION).val < 4288 ∧ (layout.node.SCHED_ACTION).val % 8 = 0 := by
    rw [act_val]; omega
  -- node guard facts at any state on `X`'s node
  have nst : ∀ Y : S, (∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt X (L.cpu X) o) → NodeSt (L := L) R W Y := by
    intro Y e
    unfold PathObl.NodeSt
    rw [e, e]
    exact ⟨(hNd _ hcu.1 hcu.2).1, (hNd _ hsa.1 hsa.2).1, (hNd _ hsa.1 hsa.2).2⟩
  unfold localvm.finish
  rw [gsc]
  refine PathObl.bind_guard_congr rfl ?_
  rintro ⟨s4, a4⟩ e4
  try simp only [Aeneas.Std.uncurry_apply_pair]
  -- `schedule` is `schedTail` here; its writes miss `ct` and `CUR_THREAD`
  have hfp := schedTail_fp ar hA X a (zc := zc)
    (B := fun b => (∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add (L.curW X) K) ∧
      b ≠ L.nodeAt X (L.cpu X) layout.node.CUR_THREAD)
    hcC hN hTp homega hct hsame hc
    (fun o ho _ hz => by
      refine ⟨fun K hK => node_ne_field hN ho hct hta hK, fun e => hz ?_⟩
      have e' := congrArg UScalar.val e
      rw [nodeAt_val hN ho, nodeAt_val hN hcu.1, curth_val] at e'
      omega)
    (fun b hb hin => by
      have hO := homega b (hc.2.1 b hb hin)
      exact ⟨fun K hK e => out_ne_field hO hct hta hK (congrArg UScalar.val e).symm,
        fun e => out_ne_node hO hcC hN hcu.1 (congrArg UScalar.val e).symm⟩)
  rw [← schedule_resume ar X a hT hRl ha, e4, WP.spec_ok] at hfp
  have w := hfp
  have k4 : L.ksb s4 = L.ksb X := w.1
  have c4 : L.cpu s4 = L.cpu X := w.2.1
  have e4N : ∀ o, L.nodeAt s4 (L.cpu s4) o = L.nodeAt X (L.cpu X) o := fun o => by rw [c4, nodeAt_of_ksb k4]
  have tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s4 (core.num.U64.wrapping_add (L.curW X) K) = L.mem X (core.num.U64.wrapping_add (L.curW X) K) :=
    fun K hK h8 => w.mem_eq (field_aligned hta hK h8) (fun hb => hb.1 K hK rfl)
  have hcur4 : L.curW s4 = L.curW X := by
    unfold LawfulStore.curW
    rw [e4N]
    exact w.mem_eq (nodeAt_aligned hN hcu.1 hcu.2) (fun hb => hb.2 rfl)
  have hy4 : L.mem s4 (yieldA (L.curW X)) = 0#u64 := by
    unfold yieldA; rw [tK _ (by simp) (by simp)]; exact hy0
  have hst4 : L.mem s4 (stA (L.curW X)) = sched.TS_RUNNING := by
    rw [stA_eq, tK _ (by simp) (by simp), ← stA_eq]; exact hrun
  have hsc4 : L.mem s4 (scA (L.curW X)) = L.cscW X := by
    rw [scA_eq, tK _ (by simp) (by simp), ← scA_eq]; exact hsame
  have rMx : R (maxA (L.cscW X)) := hSc.rd _ hc.2.2.2.2 hc.2.2.2.1
  have hnr : ¬ (sched.TS_RUNNING = sched.TS_RESTART) := by simp [sched.TS_RUNNING, sched.TS_RESTART]
  -- `activate_thread`
  have gac : sched.activate_thread gS ar s4 a4 = sched.activate_thread st ar s4 a4 :=
    activate_thread.gw ar s4 a4 (t := L.curW X) hcur4 hta hy4 (nst s4 e4N) rYt rSt rFi wNx
      (fun hr => absurd (hst4.symm.trans hr) hnr) hsc (by rw [hsc4]; exact rMx) rIq
  rw [gac]
  refine PathObl.bind_guard_congr rfl ?_
  rintro ⟨s5, a5⟩ e5
  try simp only [Aeneas.Std.uncurry_apply_pair]
  have hN4 : NodePlaced st T s4 (L.cpu s4) := by rw [c4]; exact hN.ksb k4
  obtain ⟨w45, hst5⟩ := activate_fp ar hTp hct hN4 hcur4 hy4 e5
  have e5N : ∀ o, L.nodeAt s5 (L.cpu s5) o = L.nodeAt X (L.cpu X) o := fun o => by
    rw [w45.2.1, nodeAt_of_ksb w45.1, e4N]
  have hcur5 : L.curW s5 = L.curW X := by
    have e : L.curW s5 = L.curW s4 := by
      unfold LawfulStore.curW
      rw [w45.2.1, nodeAt_of_ksb w45.1]
      refine w45.mem_eq (nodeAt_aligned hN4 hcu.1 hcu.2) ?_
      rintro (e | e | e)
      · exact tcb_node_ne hN4 hct hta (by simp) hcu.1 e.symm
      · rw [stA_eq] at e
        exact tcb_node_ne hN4 hct hta (by simp) hcu.1 e.symm
      · have e' := congrArg UScalar.val e
        rw [nodeAt_val hN4 hcu.1, nodeAt_val hN4 hsa.1, curth_val, act_val] at e'
        omega
    rw [e, hcur4]
  have hs5 : L.mem s5 (stA (L.curW X)) = sched.TS_RUNNING := by
    rcases hst5 with e | e
    · exact e
    · rw [e, hst4]
  -- the current thread and the last `vcpu.check`
  rw [PathObl.sched.cur_thread.guard s5 (by rw [e5N]; exact (hNd _ hcu.1 hcu.2).1)]
  refine PathObl.bind_guard_congr rfl fun t et => ?_
  rw [cur_thread_ok, hcur5] at et
  rw [← ok_inj_ff et]
  exact PathObl.vcpu.check.guard_nvm (gS := gS) ar s5 a5 _ rSt
    (by rw [hs5]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM])

end

end Fl4ProofsA64.P2
