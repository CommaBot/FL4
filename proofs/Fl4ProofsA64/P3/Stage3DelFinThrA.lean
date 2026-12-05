/-
P3 (AArch64, A64-P3 DelBodyA slice 2): **the spec finaliser's body frame, Thread** (`finBodySpec_threadA`).

A final thread cap runs `fl4CancelRun t` and the end of the thread's VCPU run (a `DcA` step, the caller not `runningVM`:
`NotRunVmA`), then `unbind_notification`, `unbind_from_sc` (an SC unbind that can make the current thread unscheduled), `suspend`
(`cancel_ipc`, the restart-PC write, the dequeues, `Inactive`; it can end in `choose_new_thread`) and
`prepare_thread_delete` (VCPU dissociate and `fpu_release`, a `DlA` step). Every step is an `RsA` step
(`Stage3DelFinScA`), so the whole is.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinScA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-! ## `fpu_release` and the VCPU / TCB hooks in the `DlA` calculus -/

theorem MlkA.stateAssert' (P : MachineState → Prop) : MlkA (NonDet.stateAssert P) :=
  MlkA.ro fun _ _ h => by rw [h.2]

theorem readFpuState_mlkA : MlkA readFpuState := by
  unfold readFpuState; exact MlkA.bind (MlkA.stateAssert' _) fun _ => MlkA.gets _

theorem writeFpuState_mlkA (fpu : FpuState) : MlkA (writeFpuState fpu) := by
  unfold writeFpuState
  exact MlkA.bind (MlkA.stateAssert' _) fun _ => MlkA.bind (MlkA.modify _ fun _ => rfl) fun _ => MlkA.lift _

theorem enableFpu_mlkA : MlkA enableFpu := by
  unfold enableFpu; exact MlkA.bind (MlkA.lift _) fun _ => MlkA.modify _ fun _ => rfl

theorem disableFpu_mlkA : MlkA disableFpu := by
  unfold disableFpu; exact MlkA.bind (MlkA.lift _) fun _ => MlkA.modify _ fun _ => rfl

theorem archThreadSet_dlA (f : ArchTcb → ArchTcb) (t : ObjRef) : NdDlA (archThreadSet (Z := Unit) f t) := by
  unfold archThreadSet
  intro σ r hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy
    obtain rfl : y = (x, σ) := hy
    obtain ⟨ko, -, e⟩ := Sched.setObject_memA hr
    rw [e]; exact dlA_updTcbA (Sched.getTcb_kheapA hg) rfl rfl rfl

theorem saveFpuState_dlA (t : ObjRef) : NdDlA (saveFpuState (Z := Unit) t) := by
  unfold saveFpuState
  exact NdDlA.bind (NdDlA.machine readFpuState_mlkA) fun _ => asUser_dlA _ _

theorem loadFpuState_dlA (t : ObjRef) : NdDlA (loadFpuState (Z := Unit) t) := by
  unfold loadFpuState
  exact NdDlA.bind (asUser_dlA _ _) fun _ => NdDlA.machine (writeFpuState_mlkA _)

theorem setArmCurrentFpuOwner_dlA (o : Option ObjRef) : NdDlA (setArmCurrentFpuOwner (Z := Unit) o) := by
  unfold setArmCurrentFpuOwner
  refine NdDlA.bind (NdDlA.gets _) fun c => NdDlA.bind ?_ fun _ =>
    NdDlA.bind (NdDlA.modify fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ => ?_
  · cases c with
    | none => exact NdDlA.npure _
    | some x => exact archThreadSet_dlA (fun a => { a with tcbCurFpu := false }) x
  · cases o with
    | none => exact NdDlA.npure _
    | some x => exact archThreadSet_dlA (fun a => { a with tcbCurFpu := true }) x

theorem switchLocalFpuOwner_dlA (o : Option ObjRef) : NdDlA (switchLocalFpuOwner (Z := Unit) o) := by
  unfold switchLocalFpuOwner
  refine NdDlA.bind (NdDlA.gets _) fun c => NdDlA.bind (NdDlA.machine enableFpu_mlkA) fun _ =>
    NdDlA.bind ?_ fun _ => ?_
  · cases c with
    | none => exact NdDlA.npure _
    | some x => exact saveFpuState_dlA _
  · cases o with
    | none =>
      dsimp only
      exact NdDlA.bind (NdDlA.machine disableFpu_mlkA) fun _ => setArmCurrentFpuOwner_dlA _
    | some x =>
      dsimp only
      exact NdDlA.bind (loadFpuState_dlA _) fun _ => setArmCurrentFpuOwner_dlA _

theorem fpuRelease_dlA (t : ObjRef) : NdDlA (fpuRelease (Z := Unit) t) := by
  unfold fpuRelease
  exact NdDlA.bind (NdDlA.gets _) fun _ => NdDlA.when (switchLocalFpuOwner_dlA _)

theorem prepareThreadDelete_dlA (t : ObjRef) : NdDlA (prepareThreadDelete (Z := Unit) t) := by
  unfold prepareThreadDelete
  refine NdDlA.bind (archThreadGet_dlA _ _) fun o => ?_
  cases o with
  | none =>
    dsimp only
    first
      | exact NdDlA.bind (NdDlA.pure _) fun _ => fpuRelease_dlA _
      | exact fpuRelease_dlA _
  | some v =>
    dsimp only
    exact NdDlA.bind (dissociateVcpuTcb_dlA _ _) fun _ => fpuRelease_dlA _

theorem fl4CancelRun_dlA (t : ObjRef) : NdDlA (fl4CancelRun (Z := Unit) t) := by
  unfold fl4CancelRun
  refine NdDlA.bind (getRunVcpu_dlA _) fun o => ?_
  cases o with
  | none => exact NdDlA.pure _
  | some vc => exact NdDlA.bind (fl4VcpuExtUpdate_dlA _ _) fun _ => setRunVcpu_dlA _ _

theorem NotRunVmA.dl {σ σ' : State Unit} (h : NotRunVmA σ) (k : DlA σ σ') : NotRunVmA σ' := by
  intro x hx hs
  obtain ⟨x0, h0, e⟩ := k.tcb _ x hx
  rw [k.cur] at h0
  exact h x0 h0 (e.symm.trans hs)

/-! ## The Thread finaliser -/

theorem unbindNotification_rsA (t : ObjRef) : PresR RsA (unbindNotification (Z := Unit) t) := by
  unfold unbindNotification
  rsres

theorem unbindFromSc_rsA (t : ObjRef) : PresR RsA (unbindFromSc (Z := Unit) t) := by
  unfold unbindFromSc
  refine PresR.bind (rs_ofEq (threadGet_eqPres _ _)) fun o => ?_
  cases o with
  | none => exact PresR.bind (PresR.pure _) fun _ => PresR.pure _
  | some p => exact PresR.bind (unbindTcb_rsA _) fun _ => scUnbindYieldFrom_rsA _

theorem suspend_rsA (t : ObjRef) : PresR RsA (Fl4SpecA64.suspend (Z := Unit) t) := by
  unfold Fl4SpecA64.suspend getThreadState updateRestartPc schedContextCancelYieldTo
  rsres

theorem finaliseCap_threadRs (t : ObjRef) (d : Bool) : PresR RsA (finaliseCap (Z := Unit) (.threadCap t) d) := by
  unfold finaliseCap
  refine PresR.bind (PresR.when (unbindNotification_rsA _)) fun _ => PresR.bind (PresR.when (unbindFromSc_rsA _)) fun _ =>
    PresR.bind (PresR.when (suspend_rsA _)) fun _ =>
      PresR.bind (PresR.when (rs_ofDl (prepareThreadDelete_dlA _))) fun _ => PresR.pure _

/-- The thread cap's own hook before `finalise_cap`: the thread's VCPU run ends, and its VCPU's. -/
def fl4ThreadPre (t : ObjRef) : SMonad Unit Unit := do
  fl4CancelRun t
  let vOpt ← archThreadGet ArchTcb.tcbVcpu t
  match vOpt with
  | some v => fl4VcpuEndRun v
  | none => pure ()

theorem threadPre_rsA (t : ObjRef) (d : Bool) {σ : State Unit} (hn : NotRunVmA σ) {y : Unit × State Unit}
    (hy : y ∈ (NonDet.when (d = true) (fl4ThreadPre t) σ).1) : RsA σ y.2 := by
  unfold NonDet.when at hy
  split at hy
  · unfold fl4ThreadPre at hy
    obtain ⟨a, ha, hy⟩ := mem_bindA.1 hy
    have k1 : DlA σ a.2 := fl4CancelRun_dlA t σ a ha
    obtain ⟨b, hb, hy⟩ := mem_bindA.1 hy
    have k2 : DlA a.2 b.2 := archThreadGet_dlA _ _ a.2 b hb
    have hn' : NotRunVmA b.2 := NotRunVmA.dl (NotRunVmA.dl hn k1) k2
    have R12 : RsA σ b.2 := PreO.trans k1.rs k2.rs
    obtain ⟨vOpt, s2⟩ := b
    cases vOpt with
    | none =>
      obtain rfl : y = ((), s2) := hy
      exact R12
    | some v => exact PreO.trans R12 (fl4VcpuEndRun_dcA v s2 hn' y hy).rs
  · obtain rfl : y = ((), σ) := hy
    exact PreO.refl σ

/-- **`FinBodySpecA` for a thread cap** (module docstring). -/
theorem finBodySpec_threadA {ct : ObjRef} {m : McState} :
    FinBodySpecA fl4FinaliseCap .thread ct m (fun σ => CurScA σ ∧ NotRunVmA σ) := by
  intro c ac d σ x σ' _ hP hk hac hmem
  have hA : ∃ t, ac = .threadCap t := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · subst e
      cases c <;> simp [finKindA] at hk
      exact ⟨_, rfl⟩
    · subst e
      cases c <;> simp [finKindA] at hk
      simp [CapEqA, absCapA] at hac
  obtain ⟨t, rfl⟩ := hA
  have e : fl4FinaliseCap (Z := Unit) (.threadCap t) d =
      (NonDet.when (d = true) (fl4ThreadPre t) >>= fun _ => finaliseCap (.threadCap t) d) := by
    unfold fl4FinaliseCap fl4ThreadPre; rfl
  rw [e] at hmem
  obtain ⟨y, hy, hmem⟩ := mem_bindA.1 hmem
  have R1 : RsA σ y.2 := threadPre_rsA t d hP.2 hy
  have R2 : RsA y.2 σ' := finaliseCap_threadRs t d y.2 (x, σ') hmem
  exact (PreO.trans R1 R2).step hP.1

end

end Fl4ProofsA64.P3.Sched
