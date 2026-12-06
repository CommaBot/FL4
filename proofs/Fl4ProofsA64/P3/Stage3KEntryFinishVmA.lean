/-
P3 (aarch64, A64 P6 guest-A, E1): **`syscall.finish` at the record, with the guest resumed** (A1e).

`JStage3A.finishVmEA` is `JStage3A.finishEA` without the [S4] `hNative`: the thread `activate_thread` leaves current may
be in `TS_RUNNING_VM`. After the scheduler (`scheduleRecFFA`) and the activation (`activateA`: the entry record, or the live-VM
record), the guest-resume case runs `vcpu::check` at the record (`JStage3A.vcpuCheckVmA`): the exit record is `KExitAt`
(the caller ends in `Running`: no run link, or a pending signal) or `KExitVmAt` (the guest resumes).

Named premises: those of `finishEA` without `hNative`, and [P] `VcpuPlatAgreeA`, `VcpuArchKeepsA`, `VcpuVmRootA`
(`FinPlatA`'s new fields). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryActRecA
import Fl4ProofsA64.P3.Stage3KEntryVmFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

/-- The spec's `finish` outcome from its three steps. -/
theorem fl4Finish_memA {limit : Nat} {view : State Unit → Fl4TimerView} {σ τ1 τ2 ρ : State Unit}
    (step : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit view σ).1)
    (hact : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1)
    (hchk : ((), ρ) ∈ (fl4VcpuCheck (Z := Unit) τ2.curThread τ2).1) :
    ((), ρ) ∈ (fl4Finish (Z := Unit) limit view σ).1 := by
  unfold fl4Finish fl4FinishAfterSchedule
  exact mem_bindA.2 ⟨((), τ1), step, mem_bindA.2 ⟨((), τ2), hact,
    mem_bindA.2 ⟨(τ2.curThread, τ2), Set.mem_singleton _, hchk⟩⟩⟩

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **`syscall.finish` at the record, the guest-resume `finish` included** (module docstring). -/
theorem JStage3A.finishVmEA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hVP : Vcpu.VcpuPlatAgreeA ar) (hVK : Vcpu.VcpuArchKeepsA ar AR) (hVR : Vcpu.VcpuVmRootA st ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view) (arK : ArRootKeepA ar AR)
    (toUs : ∀ a', Fl4TicksToUsAgreeA ar a') :
    syscall.finish st ar s a ⦃ r =>
      StepPostA (KExitA st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have T := JStage3A.scheduleRecFFA hA hPl arch hCs h1 J (JStage3A.fire_budgetA hA hPl J hcore hSw B hSig) G arK
  unfold syscall.finish
  refine WP.spec_bind (reachedResultA T) ?_
  rintro ⟨s1, a1⟩ ⟨scheduled, f, σ1, τ1, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, B1, hf, tail, step', H3, J2⟩
  simp only [uncurry_apply_pair]
  dsimp only at J2 H3 scheduled
  have step := fl4Schedule_of_tail kLimitA view hf tail
  have facts := exitFactsA h1 J1 J2 R1 B1 tail
  refine WP.spec_bind (JStage3A.activateA (ar := ar) hA hPl h1 J2 facts (toUs a1)) ?_
  rintro ⟨s2, a2⟩ ⟨ea, τ2, e1, J3o, hidle⟩
  simp only [uncurry_apply_pair]
  rw [show sched.cur_thread st s2 = ok (L.curW s2) from eq_of_spec_fd (sched.cur_thread.spec s2), bind_ok]
  have hmemAct : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 := by rw [e1]; exact Set.mem_singleton _
  rcases J3o with ⟨J3, hnvm⟩ | ⟨J3, CI, O, R, AI, hni, V, SA, act2, y, hy, hv⟩
  · -- the current thread runs no guest
    have H4 := J3.toJStage3A.yieldQueueA
    have ht := H4.sched.curT
    obtain ⟨y0, hy0⟩ := J3.toJStage3A.sinv.curTcb
    have hy' : τ2.kheap (specPtr (L.curW s2)) = some (.tcb y0) := by rw [← H4.sched.sch.curThread]; exact hy0
    obtain ⟨run, spec⟩ := vcpu_check_off_vmA (ar := ar) (s := s2) H4 a2 ht hy' (hnvm y0 hy0)
    rw [run, WP.spec_ok]
    have hcur : τ2.curThread = specPtr (L.curW s2) := H4.sched.sch.curThread
    refine ⟨τ2, fl4Finish_memA step hmemAct (by rw [hcur, spec]; exact Set.mem_singleton _), ?_⟩
    refine KExitA.ofSame st ar ⟨_, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, J3, fun hni => ?_⟩
    exact JSyscallA.ofSchedExitAt kLimitA view hf R1 tail hmemAct J3 J2.scNZ hni facts.2.2.2.2.2.2.2 (hidle hni)
  · -- the current thread runs a guest
    have H4 := J3.yieldQueueA
    have ht := H4.sched.curT
    have hcur : τ2.curThread = specPtr (L.curW s2) := H4.sched.sch.curThread
    have hy' : τ2.kheap (specPtr (L.curW s2)) = some (.tcb y) := by rw [← hcur]; exact hy
    have hvm : L.mem s2 (stA (L.curW s2)) = sched.TS_RUNNING_VM := by
      have hcode := (J3.ep.at_tcb ht hy').st
      refine UScalar.eq_of_val_eq (hcode.trans ?_)
      rw [hv]; unfold sched.TS_RUNNING_VM; rfl
    refine WP.spec_mono (JStage3A.vcpuCheckVmA hVP hVK hVR J3 CI O R AI hni V act2 ht hcur hvm) ?_
    rintro r ⟨σ', hsp, hk⟩
    refine ⟨σ', fl4Finish_memA step hmemAct (by rw [hcur, hsp]; exact Set.mem_singleton _), ?_⟩
    rcases hk with k | k
    · exact KExitA.ofSame st ar k
    · exact KExitA.ofVmSame st ar k

end

end

end Fl4ProofsA64.P3.Sched
