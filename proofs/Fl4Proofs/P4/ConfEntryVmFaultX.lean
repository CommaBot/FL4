/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 S3: the VM-fault entry at the root-thread pair** (`ConfEntryVmFaultX`, over `ConfEntryUserExcX` and `ConfEntryFaultPreX`; prefix `cewv_`).

`handleEvent (.vmFaultEvent ft)` is `updateTimeStamp; checkBudgetRestart; catch (handleVmFault root ft) (handleFault root)`. `handleVmFault` reads the fault address and the
current thread's `ErrorRegister` (the state is unchanged: `asUser` writes back the context it read) and throws; the handler `handleFault` at the root TCB (fault handler `Null`)
is `cewu_hf` (any fault), so the outcome is `cewu_post` as for the user exception.
* `cewv_asUser`: every outcome of `asUser p f` at a TCB `T` writes `T` with the context `f` left.
* `cewv_catch_out`: every outcome of the catch at the root is `((), cewu_post T s)`.
* `cewv_body2`, `cewv_pair_conf2`: the event stage and the call in two runs of *two events* (the handler step related pointwise); used here with one event.
* **`witPair_vmFault_closed_x`**: two different Rust stores, both runs of `handle_vm_fault` return `ok`, each ends at an `EvOut` outcome, and every pair of outputs is
  `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (as `witPair_userExc_closed_x`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryUserExcX
import Fl4Proofs.P4.ConfEntryFaultPreX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- **`asUser` at a TCB** (module docstring). -/
theorem cewv_asUser {s : State Z} {p : ObjRef} {T : Tcb} (hk : s.kheap p = some (.tcb T)) {α : Type} (f : UserMonad α) :
    ∀ x ∈ ((asUser p f : SMonad Z α) s).1, ∃ uc', (x.1, uc') ∈ (f (archTcbContextGet T.tcbArch)).1 ∧
      x.2 = {s with kheap := Function.update s.kheap p (some (.tcb { T with tcbArch := archTcbContextSet uc' T.tcbArch }))} := by
  intro x hx
  unfold asUser at hx
  have hg : getTcb (Z := Z) p s = some T := by simp [getTcb, readObject, hk]
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 ((cewf_getsThe hg y1).1 hy1)
  obtain ⟨y2, hy2, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨⟨⟨a, uc'⟩, s2⟩, hy3, hx⟩ := hx
  obtain ⟨hm, rfl⟩ := hy3
  obtain ⟨y4, hy4, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy4
  obtain ⟨y5, hy5, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 ((cewu_setObject (p := p) (o := .tcb { T with tcbArch := archTcbContextSet uc' T.tcbArch }) hk rfl) y5 |>.1 hy5)
  exact ⟨uc', hm, rfl⟩

/-- `handleVmFault` leaves the state alone and throws. -/
theorem cewv_vmf_run {s : State Z} {ct : ObjRef} {T : Tcb} (hk : s.kheap ct = some (.tcb T)) (ft : VMFaultType) :
    ∀ z ∈ (ExceptT.run (handleVmFault ct ft : FMonad Z Unit) s).1, ∃ e, z.1 = Except.error e ∧ z.2 = s := by
  intro z hz
  unfold handleVmFault at hz
  obtain ⟨y1, hy1, hz⟩ := hz
  obtain ⟨y1', hy1', hy1⟩ := hy1
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨ms', hm, e1⟩ := cewx2_dmo_mem hy1'
  have hm' : ms' = s.machineState := (Prod.mk.inj (Set.mem_singleton_iff.1 hm)).2
  have e2 : y1'.2 = s := by rw [e1, hm']
  obtain ⟨y2, hy2, hz⟩ := hz
  obtain ⟨y2', hy2', hy2⟩ := hy2
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨uc', hu, e3⟩ := cewv_asUser (by rw [e2]; exact hk) _ y2' hy2'
  have hu' : uc' = archTcbContextGet T.tcbArch := by
    have := Set.mem_singleton_iff.1 hu
    exact (Prod.mk.inj this).2
  have e4 : y2'.2 = s := by
    rw [e3, e2, hu']
    have h1 : ({ T with tcbArch := archTcbContextSet (archTcbContextGet T.tcbArch) T.tcbArch } : Tcb) = T := rfl
    have h2 : Function.update s.kheap ct (some (.tcb T)) = s.kheap := by
      rw [← hk]; exact Function.update_eq_self _ _
    rw [h1, h2]
  cases ft <;> (obtain rfl := Set.mem_singleton_iff.1 hz; exact ⟨_, rfl, e4⟩)

/-- Every outcome of the catch at the root is `cewu_post` (the handler is `Null`). -/
theorem cewv_catch_out {s : State Z} {T : Tcb} (hk : s.kheap s.curThread = some (.tcb T)) (hc3 : T.tcbFaultHandler = .nullCap)
    (hact : s.schedulerAction = .resumeCurThread) (ft : VMFaultType) :
    ∀ z ∈ ((NonDetE.catch (handleVmFault s.curThread ft : FMonad Z Unit) (handleFault s.curThread) : SMonad Z Unit) s).1,
      z = ((), cewu_post T s) := by
  intro z hz
  obtain ⟨y, hy, hz⟩ := hz
  obtain ⟨e, he1, he2⟩ := cewv_vmf_run hk ft y hy
  rcases y with ⟨r, s1⟩
  simp only at he1 he2
  subst he1
  subst he2
  exact Set.mem_singleton_iff.1 ((cewu_hf hk hc3 hact e z).1 hz)

/-- The event stage in two runs, the handler step related pointwise. -/
theorem cewv_body2 (hnd : numDomains = 1) {H H' : ObjRef → SMonad Z Unit}
    (hH : ∀ s t : State Z, cewx2_R s t → cewu_E s → ∀ x ∈ (H s.curThread s).1, ∀ y ∈ (H' t.curThread t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2)
    {s t : State Z} (hR : cewx2_R s t) (hP : cewu_P s) :
    ∀ x ∈ ((updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread => H thread) : SMonad Z Unit) s).1,
    ∀ y ∈ ((updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread => H' thread) : SMonad Z Unit) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨x1, hx1, hx⟩ := hx
  obtain ⟨y1, hy1, hy⟩ := hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hP x1 hx1 y1 hy1
  obtain ⟨x2, hx2, hx⟩ := hx
  obtain ⟨y2, hy2, hy⟩ := hy
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  have hr' : y2.1 = true := hxy ▸ hr
  simp only [NonDet.when, if_pos hr] at hx
  simp only [NonDet.when, if_pos hr'] at hy
  obtain ⟨x3, hx3, hx⟩ := hx
  obtain ⟨y3, hy3, hy⟩ := hy
  obtain rfl := Set.mem_singleton_iff.1 hx3
  obtain rfl := Set.mem_singleton_iff.1 hy3
  exact hH x2.2 y2.2 hR2 hE2 x hx y hy

theorem cewv_hH (ft : VMFaultType) (s t : State Z) (hR : cewx2_R s t) (hE : cewu_E s) :
    ∀ x ∈ ((NonDetE.catch (handleVmFault s.curThread ft : FMonad Z Unit) (handleFault s.curThread) : SMonad Z Unit) s).1,
    ∀ y ∈ ((NonDetE.catch (handleVmFault t.curThread ft : FMonad Z Unit) (handleFault t.curThread) : SMonad Z Unit) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  obtain ⟨T, hk, hc3⟩ := hE.root
  have hk' : s.kheap s.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have hR0 := hR
  obtain ⟨a, r, rfl⟩ := hR0
  have hkt : (cewx2_Ψ a r s).kheap (cewx2_Ψ a r s).curThread = some (.tcb T) := by
    have := cewu_kh_ne hR hne
    exact this.trans hk'
  have hx' := cewv_catch_out hk' hc3 hE.K.1 ft x hx
  have hy' := cewv_catch_out hkt hc3 hE.K.1 ft y hy
  rw [hx', hy']
  exact ⟨cewu_post_R hR hne T, cewu_B_post hE hk'⟩

theorem cewv_event_pair (hnd : numDomains = 1) (ft : VMFaultType) (s t : State Z) (hR : cewx2_R s t) (hP : cewu_P s) :
    ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true (.vmFaultEvent ft)) (fun _ => withoutPreemption preemptionPath)) s).1,
    ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true (.vmFaultEvent ft)) (fun _ => withoutPreemption preemptionPath)) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := cewx4_run_mem (m := (updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread =>
          NonDetE.catch (handleVmFault thread ft : FMonad Z Unit) (handleFault thread)) : SMonad Z Unit)) hx
  obtain ⟨z', hz', rfl⟩ := cewx4_run_mem (m := (updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread =>
          NonDetE.catch (handleVmFault thread ft : FMonad Z Unit) (handleFault thread)) : SMonad Z Unit)) hy
  exact cewv_body2 hnd (H := fun thread => NonDetE.catch (handleVmFault thread ft : FMonad Z Unit) (handleFault thread))
    (H' := fun thread => NonDetE.catch (handleVmFault thread ft : FMonad Z Unit) (handleFault thread)) (cewv_hH ft) hR hP z hz z' hz'

end

/-- **The call in two runs of two events** (the event stage related pointwise, then the shared finish). -/
theorem cewv_pair_conf2 (hnd : numDomains = 1) {ev ev' : Event} {P : State Unit → Prop}
    (hE : ∀ s t : State Unit, cewx2_R s t → P s →
      ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true ev) (fun _ => withoutPreemption preemptionPath)) s).1,
      ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true ev') (fun _ => withoutPreemption preemptionPath)) t).1,
        cewx2_R x.2 y.2 ∧ cewf_B x.2)
    {s t : State Unit} (hR : cewx2_R s t) (hP : P s) (x : DetExt) :
    ∀ a ∈ ((fl4CallKernel true ev : SMonad Unit Unit) s).1, ∀ b ∈ ((fl4CallKernel true ev' : SMonad Unit Unit) t).1,
      ReadsEquivX aagWX (liftX a.2 x) (liftX b.2 x) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 x) (liftX b.2 x) := by
  intro a ha b hb
  unfold fl4CallKernel at ha hb
  obtain ⟨x1, hx1, ha⟩ := ha
  obtain ⟨y1, hy1, hb⟩ := hb
  obtain ⟨hR', hB⟩ := hE s t hR hP x1 hx1 y1 hy1
  obtain ⟨-, hR'', hC⟩ := cewr_finish hnd x1.2 y1.2 hR' hB a ha b hb
  exact ⟨cewxc_reads hR'' x hC.D.fpu, cewxc_affects hR'' x hC.D.fpu⟩

/-- **FL4's third closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for x86_64** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_vm_fault` on the fault address the spec reads and the error code 0; both return `ok`, each ends at a spec outcome of
`fl4CallKernel true (.vmFaultEvent .x64DataFault)` (`EvOut`), and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_vmFault_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ x ∈ (updateTimeStamp JBootQ.σ1).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_vm_fault wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState
        (UScalar.mk (getFaultAddressVal (gctState JBootQ.σ1.machineState))) 0#u64 = ok r₁ ∧
      syscall.handle_vm_fault wst JBoot.warI1 w1h σ1h.machineState
        (UScalar.mk (getFaultAddressVal (gctState σ1h.machineState))) 0#u64 = ok r₂ ∧
      EvOut false (.vmFaultEvent .x64DataFault) JBootQ.σ1 σ₁' ∧ EvOut false (.vmFaultEvent .x64DataFault) σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨⟨r₁, σ₁', hr₁, ho₁, hj₁⟩, ⟨r₂, σ₂', hr₂, ho₂, hj₂⟩, hne, -⟩ := w1_two_runs_vmf O hFpu hFW hCfg
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨hR, hA⟩ := cewv_pair_conf2 hnd (cewv_event_pair hnd .x64DataFault) cewu_R ⟨cewu_E_σ1, hSuf⟩ xExt ((), σ₁') ho₁ ((), σ₂') ho₂
  exact ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, hR, hA, hne⟩

end

end Fl4Proofs.P4
