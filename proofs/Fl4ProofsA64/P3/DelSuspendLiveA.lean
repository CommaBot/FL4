/-
P3 (AArch64, delete hooks, contract §90 Step-0 / §93): **`sched.suspend` at the Stage-3 record with a live VCPU run**
(`RUN_VCPU ≠ 0` allowed), the arm `JStage3TA.suspend_recA` leaves out.

* `fl4CancelRun_detA`: at a record state `fl4CancelRun t` is deterministic (one outcome, the one S4's
  `vcpu_cancel_run_stage3TA` names), and keeps the idle thread.
* `JStage3TA.suspend_liveRecA`: FL4's `sched.suspend` first runs `vcpu.cancel_run`
  (`vcpu_cancel_run_stage3TA`); at the post-state `RUN_VCPU = 0`, so the second, inner `cancel_run` is a no-op
  (`cancel_run_quietA`) and `suspend_recA` applies there (`suspReadyA` gives its readiness). On the spec side
  `fl4CancelRun t` at the intermediate state is quiet (`fl4CancelRun_quietA`), so
  `(fl4CancelRun t >>= suspend t) σ` is the outcome `suspend_recA` gives at `σ1`.
  It also posts `SchedValidA` at the end and, at `J7 = J7LA`, that `Std6A` is kept across both steps.
  The writes are stated in two steps: `VcpuWrNoStA` at the entry state, then `SchedStepNWA` at `s1` / `σ1`.

Premises: [P] `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`; the caller facts of `suspend_recA` (`hQ7`, `hti`, `hidles`)
and S4's `VcpuRec6A` / `SchedValidA` at the entry. New module.
-/
import Fl4ProofsA64.P3.DelThrSusA
import Fl4ProofsA64.P3.TcbCancelRunA
import Fl4ProofsA64.P3.VcpuDelStepsA
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.Stage3DelSvSuspendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`fl4CancelRun t` at a record state has the one outcome it is given** (and keeps the idle thread). -/
theorem fl4CancelRun_detA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) {σ1 : Fl4SpecA64.State Unit}
    (hcan : ((), σ1) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1) :
    fl4CancelRun (Z := Unit) (specPtr t) σ = ({((), σ1)}, False) ∧ σ1.idleThread = σ.idleThread := by
  obtain ⟨xt, hkt, -, hrv⟩ := J.j.2.1.tcb t ht
  by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
  · have h := fl4CancelRun_noneA hkt (by rw [hrv, hr0]; unfold optRefA; simp)
    rw [h] at hcan
    have e : σ1 = σ := congrArg Prod.snd (show ((), σ1) = ((), σ) from hcan)
    subst e
    exact ⟨h, rfl⟩
  · have hvcV : L.mem s (runVcpuA t) ∈ Z.V := (J.vcRun.run t ht).resolve_left hr0
    obtain ⟨xv, hkv, -, -⟩ := J.j.2.1.obj _ hvcV
    have h := fl4CancelRun_someA hkt hkv (by rw [hrv]; unfold optRefA; simp [hr0])
    rw [h] at hcan
    have e := congrArg Prod.snd (show ((), σ1) = ((), _) from hcan)
    subst e
    exact ⟨h, rfl⟩

/-- **`fl4CancelRun t` changes no TCB other than `t`'s** (tcbregr). -/
theorem fl4CancelRun_blkOthA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) {σ1 : Fl4SpecA64.State Unit}
    (hcan : ((), σ1) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1) : BlkOthA (specPtr t) σ σ1 := by
  obtain ⟨xt, hkt, -, hrv⟩ := J.j.2.1.tcb t ht
  by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
  · have h := fl4CancelRun_noneA hkt (by rw [hrv, hr0]; unfold optRefA; simp)
    rw [h] at hcan
    have e : σ1 = σ := congrArg Prod.snd (show ((), σ1) = ((), σ) from hcan)
    subst e
    exact PreO.refl σ1
  · have hvcV : L.mem s (runVcpuA t) ∈ Z.V := (J.vcRun.run t ht).resolve_left hr0
    obtain ⟨xv, hkv, -, -⟩ := J.j.2.1.obj _ hvcV
    have h := fl4CancelRun_someA hkt hkv (by rw [hrv]; unfold optRefA; simp [hr0])
    rw [h] at hcan
    have e := congrArg Prod.snd (show ((), σ1) = ((), _) from hcan)
    subst e
    have hne' : ∀ p, σ.kheap p = some (.archObj (.vcpu xv)) → specPtr t ≠ p := fun p hp c => by
      rw [c, hp] at hkt; cases hkt
    have hne := hne' _ hkv
    refine PreO.trans (BlkOthA.updA (t := specPtr t)
      (o := .archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } })) hkv
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) ?_
    exact BlkOthA.updA (t := specPtr t)
      (o := .tcb { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } })
      (by simp only [Function.update_of_ne hne]; exact hkt)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)

/-- **`fl4CancelRun t` keeps the queues and the scheduler action** (tcbregr). -/
theorem fl4CancelRun_sameQ
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) {σ1 : Fl4SpecA64.State Unit}
    (hcan : ((), σ1) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1) :
    σ1.readyQueues = σ.readyQueues ∧ σ1.releaseQueue = σ.releaseQueue ∧ σ1.schedulerAction = σ.schedulerAction ∧
      ∀ p b sz, σ.kheap p = some (.archObj (.dataPage b sz)) → σ1.kheap p = some (.archObj (.dataPage b sz)) := by
  obtain ⟨xt, hkt, -, hrv⟩ := J.j.2.1.tcb t ht
  by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
  · have h := fl4CancelRun_noneA hkt (by rw [hrv, hr0]; unfold optRefA; simp)
    rw [h] at hcan
    have e : σ1 = σ := congrArg Prod.snd (show ((), σ1) = ((), σ) from hcan)
    subst e
    exact ⟨rfl, rfl, rfl, fun _ _ _ h => h⟩
  · have hvcV : L.mem s (runVcpuA t) ∈ Z.V := (J.vcRun.run t ht).resolve_left hr0
    obtain ⟨xv, hkv, -, -⟩ := J.j.2.1.obj _ hvcV
    have h := fl4CancelRun_someA hkt hkv (by rw [hrv]; unfold optRefA; simp [hr0])
    rw [h] at hcan
    have e := congrArg Prod.snd (show ((), σ1) = ((), _) from hcan)
    subst e
    have hne' : ∀ p, σ.kheap p = some (.archObj (.vcpu xv)) → ∀ q b sz, σ.kheap q = some (.archObj (.dataPage b sz)) →
        q ≠ p := fun p hp q b sz hq c => by rw [c, hp] at hq; cases hq
    refine ⟨rfl, rfl, rfl, fun q b sz hq => ?_⟩
    have n1 : q ≠ specPtr t := fun c => by rw [c, hkt] at hq; cases hq
    have n2 := hne' _ hkv q b sz hq
    simp only [updKSc_kheap, Function.update_of_ne n1, Function.update_of_ne n2]
    exact hq

set_option maxHeartbeats 1600000 in
/-- **`sched.suspend` at the record, live VCPU run allowed** (module docstring). -/
theorem JStage3TA.suspend_liveRecA {ar : machine.Arch A} [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T)
    (hQ7 : ∀ Q Rl, J7 { Z with Q := Q, R := Rl } = J7 Z)
    (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) :
    sched.suspend st ar s a t ⦃ out => out.2 = a ∧ ∃ (s1 : S) (σ1 σ' : Fl4SpecA64.State Unit)
      (stack' : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64),
      (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ =
        ({((), σ')}, False) ∧
      ((), σ1) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1 ∧
      WritesIn st s s1 (VcpuWrNoStA st Z OS s) ∧
      WritesIn st s1 out.1 (SchedStepNWA (st := st) N E Rp Z m σ1 s1) ∧
      SchedFrameA σ1 σ' ∧ OSKeep st OS s out.1 ∧
      (∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ∧
      JStage3TA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st) J7
        out.1 out.2 σ' m ∧
      SchedValidA σ' ∧
      (∀ R7 : Set U64 → JSlotA S, J7 = J7LA st R7 → (∀ y, IsSlotA Z.th y → y ∈ OS) →
        Std6A st Z H OS Bf s σ → Std6A st Z H OS Bf out.1 σ') ∧
      BlkOthA (specPtr t) σ σ' ⦄ := by
  have hcr := vcpu_cancel_run_stage3TA (ar := ar) (Clock := fun _ _ => True) J hSV R6 trivial ht
  unfold sched.suspend
  refine WP.spec_bind hcr ?_
  rintro ⟨s1, a1⟩ ⟨σ1, ha1, hcan, J1, hSV1, R1, -, -, -, hrw1, -, -, -, osk1, w1, -⟩
  dsimp only at ha1 hcan J1 R1 hrw1 osk1 w1 ⊢
  subst a1
  obtain ⟨hdet, hid⟩ := fl4CancelRun_detA J ht hcan
  obtain ⟨x1, X⟩ := J1.suspReadyA hCs h1 ht hrw1
  have key := J1.suspend_recA (J.curCore_lt hCs) hmb hmax htu ht X hQ7 (by rw [hid]; exact hti) hidles
  unfold sched.suspend at key
  rw [cancel_run_quietA s1 a t hrw1, bind_ok] at key
  refine WP.spec_mono key ?_
  rintro ⟨s', a'⟩ ⟨ea, σ', stk', Q, Rl, sp, w, F, osk, hy, J', KB'⟩
  have hq1 : fl4CancelRun (Z := Unit) (specPtr t) σ1 = ({((), σ1)}, False) := by
    obtain ⟨x', hx', -, hrv⟩ := J1.j.2.1.tcb t ht
    exact fl4CancelRun_quietA hx' (by rw [hrv, hrw1]; unfold optRefA; simp)
  rw [nd_bind_oneSc hq1] at sp
  refine ⟨ea, s1, σ1, σ', stk', Q, Rl, ?_, hcan, w1, w, F, OSKeep.transA osk1 osk, hy, J', ?_, ?_, PreO.trans (fl4CancelRun_blkOthA J ht hcan) KB'⟩
  · rw [nd_bind_oneSc hdet]
    exact sp
  · exact suspend_schedValid (specPtr t) σ1 hSV1 ((), σ') (by rw [sp]; rfl)
  · intro R7 e sub h
    subst e
    have capE : ∀ u ∈ OS, capA st s1 u = capA st s u := fun u hu => osk1.capA hu
    have h1c : Std6A st Z H OS Bf s1 σ1 :=
      ⟨UtWinCapA.keepA capE h.utWin, h.devWin.keepA capE, R1.vcBack, R1.runBack, R1.snap, R1.vcOS, R1.userFr, R1.frTh, R1.bfSpec, R1.vcSym1,
        R1.vcSym2, h.heapWin, h.coresAll, DelInvA.keepW h.zwf fun y hy => capE y (sub y hy), R1.frOff,
        FrAgA.nilA⟩
    exact Std6GA.schedStepA J1 h1c sub w osk F

end

end

end Fl4ProofsA64.P3
