/-
P4 (DESIGN.md §9), confidentiality **C8-A2b B2: `invokeSetDomain` with a real domain change and an FPU release** (policy `gD`, `PolicyWfNI`), in two runs that differ in the hidden notification `0`.
The target thread `1` owns the FPU and moves from domain `0` to domain `1`: `switchLocalFpuOwner none` runs in both. No premises. The policy gives every domain the label `lo`.
-/
import Fl4ProofsA64.P4.ConfWitStage3
import Fl4ProofsA64.P4.ConfWitSched2
import Fl4ProofsA64.P4.AcDom

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem fpuTog_ex {f : MachineRestMonad Unit} (b : Bool) (ms : MachineState) :
    ∃ ms', ((), ms') ∈ ((do machineOpLift f; NonDet.modify fun s => { s with fpuEnabled := b } : MachineMonad Unit) ms).1 := by
  obtain ⟨⟨u, ms1⟩, h⟩ := ml_ex f ms
  exact ⟨_, mem_bind_ndD (x := ((), ms1)) h rfl⟩

theorem asUserFpu_mem {S : State DetExt} {x0 : Tcb} (hk : S.kheap 1 = some (.tcb x0)) (fs : FpuState) :
    ((), updK S 1 (.tcb (fpuSv fs x0))) ∈ ((asUser 1 (setFPUState fs) : SMonad DetExt Unit) S).1 := by
  unfold asUser
  refine mem_bind_ndD (x := (x0, S)) (getsThe_mem _ (getTcb_eq.2 hk)) ?_
  refine mem_bind_ndD (x := (archTcbContextGet x0.tcbArch, S)) rfl ?_
  refine mem_bind_ndD (x := (((), (⟨fs, (archTcbContextGet x0.tcbArch).userRegs⟩ : UserContext)), S)) ⟨Set.mem_singleton _, rfl⟩ ?_
  refine mem_bind_ndD (x := (fpuSv fs x0, S)) rfl ?_
  exact mem_bind_ndD (x := ((), updK S 1 (.tcb (fpuSv fs x0)))) (show ((), _) ∈ ((setObject 1 (.tcb (fpuSv fs x0)) : SMonad DetExt Unit) S).1 by rw [setObject_eq (o' := .tcb (fpuSv fs x0)) hk rfl]; exact Set.mem_singleton _) rfl

/-- **`switchLocalFpuOwner none` has an outcome** when the thread `1` owns the FPU. -/
theorem fpuRel_ex {σ : State DetExt} {x0 : Tcb} (ho : σ.archState.armCurrentFpuOwner = some 1) (hk : σ.kheap 1 = some (.tcb x0)) :
    NEat (switchLocalFpuOwner none : SMonad DetExt Unit) σ := by
  unfold switchLocalFpuOwner
  refine NEat.bind_of (some 1) σ (by rw [← ho]; exact rfl) ?_
  obtain ⟨ms1, h1⟩ := fpuTog_ex (f := enableFpuImpl) true σ.machineState
  have h1' : ((), ms1) ∈ ((enableFpu : MachineMonad Unit) σ.machineState).1 := h1
  obtain ⟨mr1, e1⟩ := fpuToggle_eval true (Or.inl rfl) h1'
  refine NEat.bind_of () _ (doMachineOp_mem_rev h1') ?_
  have hk1 : ({ σ with machineState := ms1 } : State DetExt).kheap 1 = some (.tcb x0) := hk
  have hr : (ms1.fpuState, ms1) ∈ ((readFpuState : MachineMonad FpuState) ms1).1 := by
    unfold readFpuState
    exact mem_bind_ndD (x := ((), ms1)) ⟨by rw [e1], rfl⟩ rfl
  have hs : ((), updK { σ with machineState := ms1 } 1 (.tcb (fpuSv ms1.fpuState x0))) ∈ ((saveFpuState 1 : SMonad DetExt Unit) { σ with machineState := ms1 }).1 := by
    unfold saveFpuState
    exact mem_bind_ndD (x := (ms1.fpuState, { σ with machineState := ms1 })) (doMachineOp_mem_rev hr) (asUserFpu_mem hk1 _)
  refine NEat.bind_of () _ hs ?_
  obtain ⟨ms2, h2⟩ := fpuTog_ex (f := disableFpuImpl) false ms1
  have h2' : ((), ms2) ∈ ((disableFpu : MachineMonad Unit) ms1).1 := h2
  refine NEat.bind_of () _ (doMachineOp_mem_rev h2') ?_
  unfold setArmCurrentFpuOwner
  refine NEat.bind_of (some 1) _ (by rw [← ho]; exact rfl) ?_
  refine NEat.bind_of () _ (show ((), _) ∈ ((threadSet (fun t => { t with tcbArch := { t.tcbArch with tcbCurFpu := false } }) 1 : SMonad DetExt Unit) _).1 by
    rw [threadSet_eq (x := fpuSv ms1.fpuState x0) _ (by simp [updK_kheap])]; exact Set.mem_singleton _) ?_
  exact NEat.bind_of () _ rfl (NEat.pure () _)

theorem prepD_ex {σ : State DetExt} {x0 : Tcb} (hv : σ.archState.armCurrentVcpu = none) (ho : σ.archState.armCurrentFpuOwner = some 1) (hk : σ.kheap 1 = some (.tcb x0))
    (hx : x0.tcbArch.tcbVcpu = none) (hd : σ.curDomain ≠ 1) : NEat (archPrepareSetDomain 1 1 : SMonad DetExt Unit) σ := by
  have hf : ((), σ) ∈ ((vcpuFlushIfCurrent 1 : SMonad DetExt Unit) σ).1 := by
    unfold vcpuFlushIfCurrent
    refine mem_bind_ndD (x := (σ.archState.armCurrentVcpu, σ)) rfl (mem_bind_ndD (x := (x0.tcbArch.tcbVcpu, σ)) (mem_bind_ndD (x := (x0, σ)) (getsThe_mem _ (getTcb_eq.2 hk)) rfl) ?_)
    show ((), σ) ∈ ((NonDet.when (x0.tcbArch.tcbVcpu = σ.archState.armCurrentVcpu.map Prod.fst) vcpuFlush : SMonad DetExt Unit) σ).1
    unfold NonDet.when
    rw [if_pos (by simp [hv, hx])]
    unfold vcpuFlush
    refine mem_bind_ndD (x := (σ.archState.armCurrentVcpu, σ)) rfl ?_
    show ((), σ) ∈ ((NonDet.when (σ.archState.armCurrentVcpu ≠ none) _ : SMonad DetExt Unit) σ).1
    unfold NonDet.when
    rw [if_neg (by simp [hv])]
    exact Set.mem_singleton _
  unfold archPrepareSetDomain
  refine NEat.bind_of σ.curDomain σ rfl ?_
  unfold NonDet.when
  rw [if_pos hd]
  refine NEat.bind_of () σ hf ?_
  unfold fpuRelease
  refine NEat.bind_of (some 1) σ (by rw [← ho]; exact rfl) ?_
  unfold NonDet.when
  rw [if_pos rfl]
  exact fpuRel_ex ho hk

/-- `setDomain` to any domain `d` has an outcome; it rewrites only the thread's `tcbDomain`. -/
theorem setDomain_new {σ : State DetExt} {x0 : Tcb} (hk : σ.kheap 1 = some (.tcb x0)) (hn : NoSwitch σ) (d : Domain) :
    ∃ σ' : State DetExt, ((), σ') ∈ ((setDomain 1 d : SMonad DetExt Unit) σ).1 ∧ SameShape σ' (updK σ 1 (.tcb { x0 with tcbDomain := d })) := by
  have hk1 : (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue 1)).kheap 1 = some (.tcb x0) := by simpa [rqMap, rqUpd] using hk
  unfold setDomain
  rw [nd_gets_bind, nd_bind_one (tcbSchedAction_eq _ hk)]
  unfold threadSetDomain
  rw [nd_bind_one (threadSet_eq _ hk1), nd_gets_bind]
  obtain ⟨σ3, h3, s3, n3⟩ := sched_out (σ := updK (rqMap σ x0.tcbDomain x0.tcbPriority (tcbSchedDequeue 1)) 1 (.tcb { x0 with tcbDomain := d }))
    (tptr := 1) (y := { x0 with tcbDomain := d }) (by simp [updK]) hn
  obtain ⟨σ4, h4, s4⟩ := reschedW_out n3 σ.curThread 1
  exact ⟨σ4, ⟨((), σ3), h3, h4⟩, s4.trans (s3.trans ⟨rfl, rfl, rfl, rfl⟩)⟩

def bD : State DetExt := { dS nIdle with curDomain := 0, archState := { (dS nIdle).archState with armCurrentFpuOwner := some 1 } }
/-- The thread `1` (domain `0`) owns the FPU; the runs differ in the notification `0`. -/
def wD (o : Notification) : State DetExt := updK bD 0 (.notification o)

theorem wD_kh (o : Notification) : (wD o).kheap = (dS o).kheap := by
  funext p
  by_cases h : p = 0
  · subst h; rw [dS_k0]; simp [wD, updK_kheap]
  · show Function.update (jS (fBase nIdle)).kheap 0 (some (.notification o)) p = (jS (fBase o)).kheap p
    rw [Function.update_of_ne h]
    show jK (fBase nIdle) p = jK (fBase o) p
    unfold jK fBase
    rw [if_neg h, if_neg h]

/-- `PasRefined` does not read `mayEditReadyQueues`. -/
theorem pr_flag (aag : PASA ExL) (P Q : Prop) {σ : State DetExt} (h : PasRefined { aag with mayEditReadyQueues := P } σ) : PasRefined { aag with mayEditReadyQueues := Q } σ :=
  { wf := h.wf, irqMap := h.irqMap, domMap := h.domMap, objs := h.objs, replyCapLabel := h.replyCapLabel, recvReplyLabel := h.recvReplyLabel, replyGrantLabel := h.replyGrantLabel
    asids := fun l a l' x => h.asids l a l' (by cases x with | asid p c s h1 h2 => exact .asid p c s h1 h2 | pool s p h1 h2 => exact .pool s p h1 h2 | lookup s p r h1 h2 => exact .lookup s p r h1 h2)
    irqs := fun l a l' x => h.irqs l a l' (by cases x with | controlled p c i h1 h2 => exact .controlled p c i h1 h2) }

theorem wD_run (o : Notification) (ho : o = nIdle ∨ o = nAct) : ∃ s' : State DetExt, ((), s') ∈ ((invokeSetDomain 1 1 : SMonad DetExt Unit) (wD o)).1 ∧ s'.kheap 0 = some (.notification o) ∧
    (∃ y, s'.kheap 1 = some (.tcb y) ∧ y.tcbDomain = 1) ∧ s'.archState.armCurrentFpuOwner = none ∧ PasRefined aagC s' := by
  have k1 : (wD o).kheap 1 = some (.tcb (tcbF .running none)) := by rw [wD_kh]; exact dS_k1 o
  have hd : (wD o).curDomain ≠ 1 := by show (0 : Domain) ≠ 1; decide
  obtain ⟨⟨u, s1⟩, h1⟩ := prepD_ex (σ := wD o) rfl rfl k1 rfl hd
  rcases prepareSetDomain_eval (σ := wD o) rfl h1 with ⟨-, mr, e⟩ | ⟨n, -⟩
  swap
  · exact absurd ⟨hd, rfl⟩ n
  have e1 : s1 = fpuOff (wD o) mr := (Prod.mk.inj e).2
  have k1' : (fpuOff (wD o) mr).kheap 1 = some (.tcb (fpuTcb (wD o).machineState.fpuState (tcbF .running none))) := by
    show fpuKh (wD o) 1 = _
    rw [fpuKh_owner (wD o) (x := 1) rfl]
    simp only [k1]
  obtain ⟨s', h2, ss⟩ := setDomain_new k1' (fun _ h => nomatch h) 1
  have hm : ((), s') ∈ ((invokeSetDomain 1 1 : SMonad DetExt Unit) (wD o)).1 := mem_bind_ndD (x := ((), s1)) h1 (by rw [e1]; exact h2)
  have own : ({ aagC with mayEditReadyQueues := True } : PASA ExL).objAbs 1 = ExL.lo := by simp [aagC, wAag]
  have p0 : PasRefined aagC (wD o) := (dS_refined ho).of_frame (wD_kh o) rfl rfl rfl
  have p1 := (invokeSetDomain_piv (aag := { aagC with mayEditReadyQueues := True }) (Z := DetExt) trivial own (d := 1) (by simp [aagC, wAag])
    (vcpuFlushIfCurrent_piv own) (wD o) (pr_flag aagC False True p0) _ hm).2
  refine ⟨s', hm, ?_, ⟨_, by rw [congrFun ss.1 1, updK_kheap, Function.update_self], rfl⟩, by rw [ss.2.2.2]; rfl, pr_flag aagC True False p1⟩
  rw [congrFun ss.1 0, updK_kheap, Function.update_of_ne (show (0 : ObjRef) ≠ 1 by decide)]
  show fpuKh (wD o) 0 = _
  rw [fpuKh_other _ (show some (1 : ObjRef) ≠ some 0 by decide), wD_kh]
  exact dS_k0 o

/-- **The witness**: a real domain change with an FPU release, in two different `PasRefined` states with different outcomes. -/
theorem domFpu_witness : PolicyWfNI aagC ∧ DomSetPre aagC 1 (wD nIdle) ∧ DomSetPre aagC 1 (wD nAct) ∧ PasRefined aagC (wD nIdle) ∧ PasRefined aagC (wD nAct) ∧ wD nIdle ≠ wD nAct ∧
    (wD nIdle).archState.armCurrentFpuOwner = some 1 ∧ (wD nIdle).kheap 1 = some (.tcb (tcbF .running none)) ∧ (tcbF .running none).tcbDomain = 0 ∧
    ∃ s' t' : State DetExt, ((), s') ∈ ((invokeSetDomain 1 1 : SMonad DetExt Unit) (wD nIdle)).1 ∧ ((), t') ∈ ((invokeSetDomain 1 1 : SMonad DetExt Unit) (wD nAct)).1 ∧
      ReadsEquiv aagC s' t' ∧ AffectsEquiv aagC ExL.lo s' t' ∧ PasRefined aagC s' ∧ PasRefined aagC t' ∧ s' ≠ t' ∧
      s'.archState.armCurrentFpuOwner = none ∧ ∃ y, s'.kheap 1 = some (.tcb y) ∧ y.tcbDomain = 1 := by
  have k : ∀ o, (wD o).kheap 0 = some (.notification o) ∧ (wD o).kheap 1 = some (.tcb (tcbF .running none)) := fun o => by rw [wD_kh]; exact ⟨dS_k0 o, dS_k1 o⟩
  have pre : ∀ o, DomSetPre aagC 1 (wD o) := fun o => ⟨canRead_of_owned (by simp [aagC, wAag]), ⟨_, (k o).2, fun sc h => by simp [tcbF, defaultTcb] at h⟩, (fun _ h => nomatch h), rfl⟩
  have ne : ∀ s t : State DetExt, s.kheap 0 = some (.notification nIdle) → t.kheap 0 = some (.notification nAct) → s ≠ t := fun s t a b h =>
    pair_ne (KernelObject.notification.inj (Option.some.inj (a.symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans b))))
  have hI : ReadsEquiv aagC (wD nIdle) (wD nAct) := (ReadsEquiv.refl aagC bD).write_unobs (NonArch.notification nIdle) (NonArch.notification nAct) gD_hidden
  have hJ : AffectsEquiv aagC ExL.lo (wD nIdle) (wD nAct) := (AffectsEquiv.refl aagC ExL.lo bD).write_unobs (NonArch.notification nIdle) (NonArch.notification nAct) (fun h => gD_hidden h.2)
  obtain ⟨s', hs, ks, ds, os, ps⟩ := wD_run nIdle (Or.inl rfl)
  obtain ⟨t', ht, kt, -, -, pt⟩ := wD_run nAct (Or.inr rfl)
  have rr := invokeSetDomain_rr aagC ExL.lo hI hJ (pre _) (pre _) hs ht
  exact ⟨gD_wfNI, pre _, pre _, (dS_refined (Or.inl rfl)).of_frame (wD_kh _) rfl rfl rfl, (dS_refined (Or.inr rfl)).of_frame (wD_kh _) rfl rfl rfl,
    ne _ _ (k _).1 (k _).1, rfl, (k _).2, rfl, s', t', hs, ht, rr.1, rr.2, ps, pt, ne _ _ ks kt, os, ds⟩

end

end Fl4ProofsA64.P4
