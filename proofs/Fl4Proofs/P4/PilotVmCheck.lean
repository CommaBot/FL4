/-
PILOT (not for merge). x86_64 P4: **`vmCheckF` on a guest with a pending exit breaks `Integrity` when that guest's VCPU
is outside the subjects.** `vmReportF` clears the VCPU's `exit.pending`, and `IntegrityHyp` requires a VCPU outside the
subjects to be unchanged.
-/
import Fl4Proofs.P4.AcIntegrity
import Fl4Spec.Ext.VirtReport
import Fl4Proofs.P3.MdbInsert

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

noncomputable section

variable {Z L : Type} [HasIoAbs L]

/-- Every outcome of `m` keeps the VCPU object at `v` equal to `w`. -/
def Keeps (v : ObjRef) (w : VcpuState) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ : State Z, vcpuAt σ v = some w → ∀ x ∈ (m σ).1, vcpuAt x.2 v = some w

variable {v : ObjRef} {w : VcpuState}

theorem Keeps.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (hm : Keeps v w m) (hf : ∀ a, Keeps v w (f a)) :
    Keeps v w (m >>= f) := by
  intro σ h x hx
  obtain ⟨y, hy, hx⟩ := hx
  exact hf y.1 y.2 (hm σ h y hy) x hx

/-- A computation that does not change the state. -/
theorem Keeps.ro {α : Type} {m : SMonad Z α} (h : ∀ σ : State Z, ∀ x ∈ (m σ).1, x.2 = σ) : Keeps v w m :=
  fun σ hv x hx => by rw [h σ x hx]; exact hv

theorem Keeps.pure {α : Type} (a : α) : Keeps v w (Pure.pure a : SMonad Z α) :=
  Keeps.ro fun σ x hx => by
    change x ∈ ({(a, σ)} : Set _) at hx
    rw [Set.mem_singleton_iff.1 hx]

theorem Keeps.getsThe {α : Type} (f : State Z → Option α) : Keeps v w (NonDet.getsThe f) :=
  Keeps.ro fun σ x hx => by
    unfold NonDet.getsThe at hx
    cases h : f σ with
    | none => rw [h] at hx; exact absurd hx (Set.notMem_empty _)
    | some a => rw [h] at hx; rw [Set.mem_singleton_iff.1 hx]

theorem Keeps.assert (P : Prop) : Keeps v w (NonDet.assert P : SMonad Z Unit) :=
  Keeps.ro fun σ x hx => by rw [hx.2]

theorem Keeps.assertOpt {α : Type} (o : Option α) : Keeps v w (NonDet.assertOpt o : SMonad Z α) :=
  Keeps.ro fun σ x hx => by
    cases o with
    | none => exact absurd hx (Set.notMem_empty _)
    | some a => rw [Set.mem_singleton_iff.1 hx]

theorem Keeps.fail {α : Type} : Keeps v w (NonDet.fail : SMonad Z α) :=
  Keeps.ro fun σ x hx => absurd hx (Set.notMem_empty _)

theorem Keeps.selectF {α : Type} (S : Set α × Prop) : Keeps v w (NonDet.selectF S : SMonad Z α) :=
  Keeps.ro fun σ x hx => hx.2

theorem Keeps.gets {α : Type} (f : State Z → α) : Keeps v w (NonDet.gets f) :=
  Keeps.ro fun σ x hx => by rw [Set.mem_singleton_iff.1 hx]

/-- Writing a TCB cannot change a VCPU object: `setObject` asserts the object type. -/
theorem keeps_setTcb (p : ObjRef) (t : Tcb) : Keeps v w (setObject (Z := Z) p (.tcb t)) := by
  intro σ hv x hx
  unfold setObject getObject at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨z, hz, hx⟩ := hx
  obtain ⟨g, hg, hx⟩ := hx
  have ey : y.2 = σ ∧ σ.kheap p = some y.1 := by
    unfold NonDet.getsThe readObject at hy
    cases h : σ.kheap p with
    | none => rw [h] at hy; exact absurd hy (Set.notMem_empty _)
    | some a => rw [h] at hy; rw [Set.mem_singleton_iff.1 hy]; exact ⟨rfl, rfl⟩
  have hne : p ≠ v := by
    intro e
    subst e
    unfold vcpuAt at hv
    rw [ey.2] at hv
    have hty := hz.1
    revert hv hty
    cases y.1 with
    | archObj ao => intro _ hty; simp [aType] at hty
    | _ => intro hv _; simp at hv
  have ez : z.2 = σ := by rw [hz.2]; exact ey.1
  change g ∈ ({(z.2, z.2)} : Set _) at hg
  rw [Set.mem_singleton_iff.1 hg] at hx
  change x ∈ ({((), _)} : Set _) at hx
  rw [Set.mem_singleton_iff.1 hx]
  show vcpuAt { z.2 with kheap := Function.update z.2.kheap p (some (.tcb t)) } v = some w
  rw [ez]
  unfold vcpuAt at hv ⊢
  simp only [Function.update_of_ne (Ne.symm hne)]
  exact hv

theorem keeps_asUser {α : Type} (p : ObjRef) (f : UserMonad α) : Keeps v w (asUser (Z := Z) p f) := by
  unfold asUser
  exact (Keeps.getsThe _).bind fun _ => (Keeps.pure _).bind fun _ => (Keeps.selectF _).bind fun _ =>
    (Keeps.pure _).bind fun _ => (keeps_setTcb _ _).bind fun _ => Keeps.pure _

theorem keeps_setThreadState (p : ObjRef) (ts : ThreadState) : Keeps v w (setThreadState (Z := Z) p ts) := by
  unfold setThreadState threadSet setThreadStateAct
  refine ((Keeps.getsThe _).bind fun _ => keeps_setTcb _ _).bind fun _ => ?_
  refine (Keeps.gets _).bind fun _ => (Keeps.gets _).bind fun _ => (Keeps.gets _).bind fun _ => ?_
  unfold NonDet.when
  split
  · intro σ h x hx
    change x ∈ ({((), _)} : Set _) at hx
    rw [Set.mem_singleton_iff.1 hx]
    exact h
  · exact Keeps.pure ()

theorem keeps_storeWordOffs (p : ObjRef) (o : Nat) (x : Word) : Keeps v w (storeWordOffs (Z := Z) p o x) := by
  unfold storeWordOffs doMachineOp
  refine (Keeps.ro fun σ y hy => ?_).bind fun _ => (Keeps.assert _).bind fun _ =>
    (Keeps.gets _).bind fun _ => (Keeps.selectF _).bind fun _ => Keeps.bind ?_ fun _ => Keeps.pure _
  · change y ∈ ({(σ, σ)} : Set _) at hy
    rw [Set.mem_singleton_iff.1 hy]
  · intro σ h y hy
    change y ∈ ({((), _)} : Set _) at hy
    rw [Set.mem_singleton_iff.1 hy]
    exact h

theorem keeps_zipStore (p : ObjRef) : ∀ (os : List Nat) (ms : List Word),
    Keeps v w (NonDet.zipWithMx (fun o m => storeWordOffs (Z := Z) p o m) os ms)
  | [], _ => by unfold NonDet.zipWithMx; exact Keeps.pure ()
  | _ :: _, [] => by unfold NonDet.zipWithMx; exact Keeps.pure ()
  | _ :: os, _ :: ms => by
    unfold NonDet.zipWithMx
    exact Keeps.bind (keeps_storeWordOffs _ _ _) fun _ => keeps_zipStore p os ms

theorem keeps_getCap (c : CslotPtr) : Keeps v w (getCap (Z := Z) c) := by
  obtain ⟨o, i⟩ := c
  unfold getCap getObject
  refine (Keeps.getsThe _).bind fun obj => ?_
  cases obj <;> dsimp only <;> repeat' first
    | exact Keeps.pure _
    | exact Keeps.fail
    | exact Keeps.assert _
    | exact Keeps.assertOpt _
    | refine Keeps.bind ?_ fun _ => ?_

theorem keeps_lookupIpcBuffer (b : Bool) (t : ObjRef) : Keeps v w (lookupIpcBuffer (Z := Z) b t) := by
  unfold lookupIpcBuffer threadGet
  refine Keeps.bind ((Keeps.getsThe _).bind fun _ => Keeps.pure _) fun _ => (Keeps.pure _).bind fun _ =>
    (keeps_getCap _).bind fun cap => ?_
  split
  · split <;> exact Keeps.pure _
  · exact Keeps.pure _

theorem keeps_setMrs (t : ObjRef) (buf : Option ObjRef) (ms : List Message) : Keeps v w (setMrs (Z := Z) t buf ms) := by
  unfold setMrs
  refine (Keeps.getsThe _).bind fun _ => (Keeps.pure _).bind fun _ => (Keeps.pure _).bind fun _ =>
    (keeps_setTcb _ _).bind fun _ => (Keeps.pure _).bind fun _ => ?_
  cases buf with
  | none => exact Keeps.pure _
  | some p => exact (keeps_zipStore _ _ _).bind fun _ => Keeps.pure _

theorem getVcpu_mem {σ : State Z} {x : VcpuState × State Z} (hv : vcpuAt σ v = some w)
    (hx : x ∈ (getVcpu (Z := Z) v σ).1) : x = (w, σ) := by
  have hk : σ.kheap v = some (.archObj (.vcpu w)) := by
    unfold vcpuAt at hv
    split at hv <;> simp_all
  unfold getVcpu getObject at hx
  obtain ⟨d, hd, hx⟩ := hx
  unfold NonDet.getsThe readObject at hd
  rw [hk] at hd
  change d ∈ ({(KernelObject.archObj (.vcpu w), σ)} : Set _) at hd
  rw [Set.mem_singleton_iff.1 hd] at hx
  change x ∈ ({(w, σ)} : Set _) at hx
  exact Set.mem_singleton_iff.1 hx

/-- **Every outcome of `vmReportF` on a guest with a pending exit has changed its VCPU.** -/
theorem vmReportF_reported (t : ObjRef) (badge : Word) (σ : State Z) (hb : tcbVcpuOf σ t = some v)
    (hv : vcpuAt σ v = some w) (hp : w.exit.pending = true) :
    ∀ x ∈ (vmReportF (Z := Z) t badge σ).1, vcpuAt x.2 v = some w.reported := by
  intro x hx
  unfold vmReportF getTcbVcpu at hx
  obtain ⟨a, ha, hx⟩ := hx
  change a ∈ ({(tcbVcpuOf σ t, σ)} : Set _) at ha
  rw [Set.mem_singleton_iff.1 ha, hb] at hx
  simp only at hx
  obtain ⟨b, hb', hx⟩ := hx
  rw [getVcpu_mem hv hb'] at hx
  obtain ⟨p0, hp0, hx⟩ := hx
  change p0 ∈ ({(some w, σ)} : Set _) at hp0
  rw [Set.mem_singleton_iff.1 hp0] at hx
  -- the reads before the VCPU write
  obtain ⟨f, hf, hx⟩ := hx
  have kf : vcpuAt f.2 v = some w :=
    (show Keeps v w (vmFullReply (Z := Z) t) from by
      unfold vmFullReply; exact (keeps_asUser _ _).bind fun _ => Keeps.pure _) σ hv f hf
  obtain ⟨r, hr, hx⟩ := hx
  change r ∈ ({(vmenterReportF virtKind (some w) f.1 badge, f.2)} : Set _) at hr
  rw [Set.mem_singleton_iff.1 hr] at hx
  have hcp : (vmenterReportF virtKind (some w) f.1 badge).clearPending = true := by
    unfold vmenterReportF; simp [hp]
  obtain ⟨g, hg, hx⟩ := hx
  have kg := keeps_lookupIpcBuffer (v := v) (w := w) _ _ _ kf g hg
  obtain ⟨h, hh, hx⟩ := hx
  have kh := keeps_setMrs (v := v) (w := w) _ _ _ _ kg h hh
  simp only [hcp] at hx
  obtain ⟨u, hu, hx⟩ := hx
  have ku : vcpuAt u.2 v = some w.reported := by
    unfold vcpuUpdate getVcpu getObject setVcpu setObject getObject at hu
    have hk : h.2.kheap v = some (.archObj (.vcpu w)) := by
      unfold vcpuAt at kh
      split at kh <;> simp_all
    obtain ⟨c, hc, hu⟩ := hu
    obtain ⟨d, hd, hc⟩ := hc
    unfold NonDet.getsThe readObject at hd
    rw [hk] at hd
    change d ∈ ({(KernelObject.archObj (.vcpu w), h.2)} : Set _) at hd
    rw [Set.mem_singleton_iff.1 hd] at hc
    change c ∈ ({(w, h.2)} : Set _) at hc
    rw [Set.mem_singleton_iff.1 hc] at hu
    obtain ⟨d', hd', hu⟩ := hu
    unfold NonDet.getsThe readObject at hd'
    rw [hk] at hd'
    change d' ∈ ({(KernelObject.archObj (.vcpu w), h.2)} : Set _) at hd'
    rw [Set.mem_singleton_iff.1 hd'] at hu
    obtain ⟨z, hz, hu⟩ := hu
    obtain ⟨q, hq, hu⟩ := hu
    have ez : z.2 = h.2 := by rw [hz.2]
    change q ∈ ({(z.2, z.2)} : Set _) at hq
    rw [Set.mem_singleton_iff.1 hq] at hu
    change u ∈ ({((), _)} : Set _) at hu
    rw [Set.mem_singleton_iff.1 hu]
    show vcpuAt { z.2 with kheap := Function.update z.2.kheap v (some (.archObj (.vcpu w.reported))) } v = _
    unfold vcpuAt
    simp
  have rest : Keeps v w.reported (do
      asUser (Z := Z) t (setRegister msg_info_register (vmenterReportF virtKind (some w) f.1 badge).msgInfo)
      asUser t (setRegister badge_register (vmenterReportF virtKind (some w) f.1 badge).badge)
      setThreadState t .running
      vmFaultIpNext t) :=
    (keeps_asUser _ _).bind fun _ => (keeps_asUser _ _).bind fun _ => (keeps_setThreadState _ _).bind fun _ => by
      unfold vmFaultIpNext; exact keeps_asUser _ _
  exact rest _ ku x hx

/-- **The violation**: from a state where thread `t` runs a guest whose VCPU `v` has a pending exit and `v` is not the
subject's, no outcome of `vmCheckF t` is `Integrity`-related to the start, whatever the policy and the activate flag. -/
theorem vmCheckF_pending_not_integrity (aag : PASX L) (t : ObjRef) (x0 : Tcb) (σ : State Z)
    (ht : σ.kheap t = some (.tcb x0)) (hs : x0.tcbState = .runningVM) (hb : tcbVcpuOf σ t = some v)
    (hv : vcpuAt σ v = some w) (hp : w.exit.pending = true) (hl : aag.objAbs v ≠ aag.subject) :
    ∀ y ∈ (vmCheckF (Z := Z) t σ).1, ¬ Integrity aag σ y.2 := by
  intro y hy hI
  have hrep : vcpuAt y.2 v = some w.reported := by
    unfold vmCheckF at hy
    obtain ⟨a, ha, hy⟩ := hy
    have ea : a = (ThreadState.runningVM, σ) := by
      unfold getThreadState threadGet at ha
      obtain ⟨c, hc, ha⟩ := ha
      have : NonDet.getsThe (getTcb t) σ = ({(x0, σ)}, False) := by
        unfold NonDet.getsThe getTcb readObject; rw [ht]; rfl
      rw [this] at hc
      rw [Set.mem_singleton_iff.1 hc] at ha
      change a ∈ ({(x0.tcbState, σ)} : Set _) at ha
      rw [← hs]; exact Set.mem_singleton_iff.1 ha
    rw [ea] at hy
    simp only [NonDet.when, if_true] at hy
    obtain ⟨b, hb', hy⟩ := hy
    change b ∈ ({(tcbVcpuOf σ t, σ)} : Set _) at hb'
    rw [Set.mem_singleton_iff.1 hb', hb] at hy
    simp only at hy
    obtain ⟨c, hc, hy⟩ := hy
    rw [getVcpu_mem hv hc] at hy
    obtain ⟨p0, hp0, hy⟩ := hy
    change p0 ∈ ({(w.exit.pending, σ)} : Set _) at hp0
    rw [Set.mem_singleton_iff.1 hp0] at hy
    simp only [hp, ite_true] at hy
    exact vmReportF_reported t 0 σ hb hv hp y hy
  have hkeep := hI.hyp v (by simpa using hl) w hv
  rw [hrep] at hkeep
  have e := congrArg (fun s : VcpuState => s.exit.pending) (Option.some.inj hkeep)
  simp [VcpuState.reported, hp] at e

/-! ## The violating run exists -/

/-- The two objects the run touches: the guest thread (with no IPC buffer) and its VCPU. -/
def Live (t v : ObjRef) (σ : State Z) : Prop :=
  (∃ x : Tcb, σ.kheap t = some (.tcb x) ∧ x.tcbIpcframe = .nullCap) ∧ ∃ w, σ.kheap v = some (.archObj (.vcpu w))

/-- `m` has an outcome from every `Live` state, and it is `Live`. -/
def Runs (t v : ObjRef) {α : Type} (m : SMonad Z α) : Prop := ∀ σ, Live t v σ → ∃ x ∈ (m σ).1, Live t v x.2

variable {t : ObjRef}

theorem Runs.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (hm : Runs t v m) (hf : ∀ a, Runs t v (f a)) :
    Runs t v (m >>= f) := by
  intro σ h
  obtain ⟨y, hy, ly⟩ := hm σ h
  obtain ⟨x, hx, lx⟩ := hf y.1 y.2 ly
  exact ⟨x, ⟨y, hy, hx⟩, lx⟩

theorem Runs.pure {α : Type} (a : α) : Runs t v (Pure.pure a : SMonad Z α) := fun σ h => ⟨(a, σ), rfl, h⟩

theorem Live.ne {σ : State Z} (h : Live t v σ) : t ≠ v := by
  obtain ⟨⟨x, hx, -⟩, w, hw⟩ := h
  rintro rfl
  rw [hx] at hw
  cases hw

theorem Live.setTcb {σ : State Z} (h : Live t v σ) {x' : Tcb} (hx' : x'.tcbIpcframe = .nullCap) :
    Live t v ({ σ with kheap := Function.update σ.kheap t (some (.tcb x')) } : State Z) := by
  obtain ⟨-, w, hw⟩ := id h
  refine ⟨⟨x', by simp, hx'⟩, w, ?_⟩
  simp only [Function.update_of_ne h.ne.symm]; exact hw

theorem getsThe_some {α : Type} {f : State Z → Option α} {σ : State Z} {a : α} (h : f σ = some a) :
    (a, σ) ∈ (NonDet.getsThe f σ).1 := by
  unfold NonDet.getsThe; rw [h]; rfl

theorem setObject_runs {σ : State Z} {p : ObjRef} {old new : KernelObject} (h : σ.kheap p = some old)
    (hty : aType old = aType new) :
    ((), ({ σ with kheap := Function.update σ.kheap p (some new) } : State Z)) ∈ (setObject (Z := Z) p new σ).1 := by
  unfold setObject getObject
  refine ⟨(old, σ), getsThe_some (by simpa [readObject] using h), ?_⟩
  refine ⟨((), σ), ⟨hty, rfl⟩, ?_⟩
  exact ⟨(σ, σ), rfl, rfl⟩

theorem getTcb_some {σ : State Z} {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) : getTcb p σ = some x := by
  unfold getTcb readObject; rw [h]

theorem runs_asUser {α : Type} (f : UserMonad α) (hf : ∀ uc, ∃ y, y ∈ (f uc).1) : Runs t v (asUser (Z := Z) t f) := by
  intro σ h
  obtain ⟨⟨x, hx, hb⟩, -⟩ := id h
  obtain ⟨y, hy⟩ := hf (archTcbContextGet x.tcbArch)
  refine ⟨(y.1, _), ?_, h.setTcb (x' := { x with tcbArch := archTcbContextSet y.2 x.tcbArch }) hb⟩
  unfold asUser
  refine ⟨(x, σ), getsThe_some (getTcb_some hx), ?_⟩
  refine ⟨(_, σ), rfl, ?_⟩
  refine ⟨(y, σ), ⟨hy, rfl⟩, ?_⟩
  refine ⟨(_, σ), rfl, ?_⟩
  exact ⟨((), _), setObject_runs hx rfl, rfl⟩

theorem runs_getRegister (r : Register) : Runs t v (asUser (Z := Z) t (getRegister r)) :=
  runs_asUser _ fun uc => ⟨(uc.userRegs r, uc), rfl⟩

theorem runs_setRegister (r : Register) (x : Word) : Runs t v (asUser (Z := Z) t (setRegister r x)) :=
  runs_asUser _ fun _ => ⟨((), _), rfl⟩

theorem runs_faultIpNext : Runs t v (vmFaultIpNext (Z := Z) t) :=
  runs_asUser _ fun uc => ⟨((), _), ⟨(uc.userRegs nextInstructionRegister, uc), rfl, rfl⟩⟩

theorem runs_setThreadState (ts : ThreadState) : Runs t v (setThreadState (Z := Z) t ts) := by
  intro σ h
  obtain ⟨⟨x, hx, hb⟩, -⟩ := id h
  have l1 := h.setTcb (x' := { x with tcbState := ts }) hb
  have act : Runs t v (setThreadStateAct (Z := Z) t) := by
    unfold setThreadStateAct
    refine Runs.bind (fun σ h => ⟨(_, σ), rfl, h⟩) fun _ => Runs.bind (fun σ h => ⟨(_, σ), rfl, h⟩) fun _ =>
      Runs.bind (fun σ h => ⟨(_, σ), rfl, h⟩) fun _ => ?_
    unfold NonDet.when
    split
    · exact fun σ h => ⟨((), _), rfl, h⟩
    · exact Runs.pure ()
  obtain ⟨z, hz, lz⟩ := act _ l1
  refine ⟨z, ?_, lz⟩
  unfold setThreadState threadSet
  exact ⟨((), _), ⟨(x, σ), getsThe_some (getTcb_some hx), setObject_runs hx rfl⟩, hz⟩

theorem runs_setMrs (ms : List Message) : Runs t v (setMrs (Z := Z) t none ms) := by
  intro σ h
  obtain ⟨⟨x, hx, hb⟩, -⟩ := id h
  unfold setMrs
  refine ⟨(_, _), ⟨(x, σ), getsThe_some (getTcb_some hx), (_, σ), rfl, (_, σ), rfl, ((), _), setObject_runs hx rfl,
    (_, _), rfl, rfl⟩, ?_⟩
  exact h.setTcb hb

theorem lookupIpcBuffer_none {σ : State Z} (h : Live t v σ) (b : Bool) :
    (none, σ) ∈ (lookupIpcBuffer (Z := Z) b t σ).1 := by
  obtain ⟨⟨x, hx, hb⟩, -⟩ := id h
  have hc : tcbCnodeMap x (tcbCnodeIndex 2) = some .nullCap := by
    have e : ∀ i j : Nat, i < 6 → j < 6 → tcbCnodeIndex i = tcbCnodeIndex j → i = j := fun i j hi hj =>
      Fl4Proofs.P3.tcbCnodeIndex_inj (by simp [Fl4Proofs.P3.tcbSlots]; omega) (by simp [Fl4Proofs.P3.tcbSlots]; omega)
    unfold tcbCnodeMap
    rw [Function.update_of_ne (fun q => by have := e 2 5 (by omega) (by omega) q; omega),
      Function.update_of_ne (fun q => by have := e 2 4 (by omega) (by omega) q; omega),
      Function.update_of_ne (fun q => by have := e 2 3 (by omega) (by omega) q; omega),
      Function.update_self, hb]
  unfold lookupIpcBuffer threadGet
  refine ⟨(x.tcbIpcBuffer, σ), ⟨(x, σ), getsThe_some (getTcb_some hx), rfl⟩, (_, σ), rfl, (Cap.nullCap, σ), ?_, rfl⟩
  unfold getCap getObject
  refine ⟨(.tcb x, σ), getsThe_some (by simpa [readObject] using hx), (_, σ), rfl, ?_⟩
  dsimp only
  rw [hc]
  rfl

theorem getVcpu_runs {σ : State Z} (h : σ.kheap v = some (.archObj (.vcpu w))) : (w, σ) ∈ (getVcpu (Z := Z) v σ).1 := by
  unfold getVcpu getObject
  exact ⟨(KernelObject.archObj (.vcpu w), σ), getsThe_some (by simpa [readObject] using h), rfl⟩

theorem kheap_of_vcpuAt {σ : State Z} (h : vcpuAt σ v = some w) : σ.kheap v = some (.archObj (.vcpu w)) := by
  unfold vcpuAt at h
  split at h <;> simp_all

/-- `vmReportF` on a `Live` state whose guest `t` is bound to `v` with a pending exit has an outcome. -/
theorem vmReportF_runs {σ : State Z} (h : Live t v σ) (hb : tcbVcpuOf σ t = some v) (hv : vcpuAt σ v = some w)
    (hp : w.exit.pending = true) (badge : Word) : ∃ x, x ∈ (vmReportF (Z := Z) t badge σ).1 := by
  have hk := kheap_of_vcpuAt hv
  obtain ⟨f, hf, lf⟩ := (show Runs t v (vmFullReply (Z := Z) t) from by
    unfold vmFullReply; exact (runs_getRegister _).bind fun _ => Runs.pure _) σ h
  have kf : vcpuAt f.2 v = some w :=
    (show Keeps v w (vmFullReply (Z := Z) t) from by
      unfold vmFullReply; exact (keeps_asUser _ _).bind fun _ => Keeps.pure _) σ hv f hf
  have hcp : (vmenterReportF virtKind (some w) f.1 badge).clearPending = true := by
    unfold vmenterReportF; simp [hp]
  obtain ⟨m, hm, lm⟩ := runs_setMrs (v := v) (t := t) (vmenterReportF virtKind (some w) f.1 badge).mrs f.2 lf
  have km := kheap_of_vcpuAt (keeps_setMrs (v := v) (w := w) _ _ _ _ kf m hm)
  have lu : Live t v ({ m.2 with kheap := Function.update m.2.kheap v (some (.archObj (.vcpu w.reported))) } : State Z) := by
    obtain ⟨⟨x, hx, hxb⟩, -⟩ := id lm
    refine ⟨⟨x, ?_, hxb⟩, w.reported, by simp⟩
    simp only [Function.update_of_ne lm.ne]; exact hx
  have rest : Runs t v (do
      asUser (Z := Z) t (setRegister msg_info_register (vmenterReportF virtKind (some w) f.1 badge).msgInfo)
      asUser t (setRegister badge_register (vmenterReportF virtKind (some w) f.1 badge).badge)
      setThreadState t .running
      vmFaultIpNext t) :=
    (runs_setRegister _ _).bind fun _ => (runs_setRegister _ _).bind fun _ => (runs_setThreadState _).bind fun _ =>
      runs_faultIpNext
  obtain ⟨z, hz, -⟩ := rest _ lu
  refine ⟨z, ?_⟩
  unfold vmReportF getTcbVcpu
  refine ⟨(some v, σ), by show _ ∈ ({(tcbVcpuOf σ t, σ)} : Set _); rw [hb]; rfl, ?_⟩
  dsimp only
  refine ⟨(w, σ), getVcpu_runs hk, (some w, σ), rfl, f, hf, (_, f.2), rfl, (none, f.2), lookupIpcBuffer_none lf _,
    m, hm, ?_⟩
  simp only [hcp]
  refine ⟨((), _), ?_, hz⟩
  unfold vcpuUpdate setVcpu
  exact ⟨(w, m.2), getVcpu_runs km, setObject_runs km rfl⟩

theorem vmCheckF_runs {σ : State Z} {x0 : Tcb} (h : Live t v σ) (ht : σ.kheap t = some (.tcb x0))
    (hs : x0.tcbState = .runningVM) (hb : tcbVcpuOf σ t = some v) (hv : vcpuAt σ v = some w)
    (hp : w.exit.pending = true) : ∃ y, y ∈ (vmCheckF (Z := Z) t σ).1 := by
  obtain ⟨z, hz⟩ := vmReportF_runs h hb hv hp 0
  refine ⟨z, ?_⟩
  unfold vmCheckF getThreadState threadGet
  refine ⟨(x0.tcbState, σ), ⟨(x0, σ), getsThe_some (getTcb_some ht), rfl⟩, ?_⟩
  simp only [hs, NonDet.when, if_true]
  refine ⟨(some v, σ), by show _ ∈ ({(tcbVcpuOf σ t, σ)} : Set _); rw [hb]; rfl, ?_⟩
  dsimp only
  refine ⟨(w, σ), getVcpu_runs (kheap_of_vcpuAt hv), (w.exit.pending, σ), rfl, ?_⟩
  simp only [hp, ite_true]
  exact hz

end

end Fl4Proofs.P4
