/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage V5-2: the scheduler's arch steps with VCPUs** (`archSwitchToThread`, `archSwitchToIdleThread`,
`archPrepareNextDomain`). In a readable current domain the two runs go in lock-step; in a silent one each run is equivalent to its own start.
Premises: single-state `SchedV` (with [S] `v5s_SilVMasked` and the masked virtual timer of a silent current domain), two-state `VRel`
(every domain, with [S] the shared virtual-timer IRQ state). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpuSil
import Fl4ProofsA64.P4.ConfSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L}

/-- A VCPU has the label of the TCB bound to it (`control` edges stay inside one label). -/
theorem v5_vcpuLab (wf : PolicyWfNI aag) {σ : State DetExt} (hP : PasRefined aag σ) {t v : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hv : x.tcbArch.tcbVcpu = some v) : aag.objAbs v = aag.objAbs t :=
  (wf.control_same (Or.inl ⟨t, rfl⟩) (hP.objs t .control v (.hrefTcb t v ⟨x, by simp [tcbOf, hk], hv⟩))).symm

/-- The single-state VCPU facts of the scheduler. -/
structure SchedV (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  link : VcpuLink σ
  vdom : VcpuDom σ
  lab : ∀ t x v, σ.kheap t = some (.tcb x) → x.tcbArch.tcbVcpu = some v → aag.objAbs v = aag.objAbs t
  idleT : VTimerIdle σ
  sil : v5s_SilVMasked aag l σ
  smask : DomSil aag l σ.curDomain → VtM σ

/-- What the two runs share about the VCPU hardware, in every domain ([S]: boot configuration; `nextDomain` can leave a silent domain). -/
def VRel (_aag : PASA L) (s t : State DetExt) : Prop :=
  ∃ st n, n ≤ 2 ^ 64 ∧ VTimerSt st s ∧ VTimerSt st t ∧
    s.archState.armGicvcpuNumlistregs = n ∧ t.archState.armGicvcpuNumlistregs = n

/-- The current VCPU is bound to a TCB of the current domain, and has its label. -/
theorem v5_cur {σ : State DetExt} (h : SchedV aag l σ) {vr : ObjRef} {en : Bool} (hc : σ.archState.armCurrentVcpu = some (vr, en)) :
    ∃ t x g, σ.kheap t = some (.tcb x) ∧ x.tcbDomain = σ.curDomain ∧ aag.objAbs vr = aag.objAbs t ∧ vcpuAt σ vr = some g := by
  obtain ⟨g, t, x, h1, h2, h3, h4⟩ := h.vdom vr en hc
  obtain ⟨x', k, hv⟩ := h.link.2 vr g t h1 h2
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj (h3.symm.trans k))
  exact ⟨t, x, g, h3, h4, h.lab t x vr h3 hv, h1⟩

theorem v5_curSil {σ : State DetExt} (h : SchedV aag l σ) (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hd : DomSil aag l σ.curDomain) : ∀ vr en, σ.archState.armCurrentVcpu = some (vr, en) → Silent aag l vr := fun vr en hc => by
  obtain ⟨t, x, _, hk, hx, e, _⟩ := v5_cur h hc
  have s := silent_of_dom hm hd hk hx
  unfold Silent PAS.canRead PAS.canAffect at s ⊢
  rw [e]; exact s

/-- In a readable domain with one label, every thread of the domain is readable. -/
theorem v5_domRead {σ : State DetExt} (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    {d : Domain} (hr : aag.canReadDomain d) {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (hx : x.tcbDomain = d) : aag.canRead p := by
  obtain ⟨l0, e⟩ := hd d
  obtain ⟨l1, h1, r⟩ := hr
  have m := hm p x hk
  rw [hx, e] at m; rw [e] at h1
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [show aag.objAbs p = l1 from (show aag.objAbs p = l0 from m).trans (show l1 = l0 from h1).symm]; exact r

/-- In a readable current domain the two runs have the same current VCPU, and it is readable. -/
theorem v5_curEq {s t : State DetExt} (hI : SchedEq aag s t) (hs : SchedV aag l s) (ht : SchedV aag l t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hr : aag.canReadDomain s.curDomain) :
    s.archState.armCurrentVcpu = t.archState.armCurrentVcpu ∧ ∀ vr en, s.archState.armCurrentVcpu = some (vr, en) → aag.canRead vr := by
  have hI0 := hI 0 .resumeCurThread
  have hdt : s.curDomain = t.curDomain := hI0.curDomain
  have rd : ∀ (σ : State DetExt), SchedV aag l σ → (∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) →
      aag.canReadDomain σ.curDomain → ∀ vr en, σ.archState.armCurrentVcpu = some (vr, en) → aag.canRead vr := fun σ h hm hr vr en hc => by
    obtain ⟨t, x, _, hk, hx, e, _⟩ := v5_cur h hc
    have := v5_domRead hm hd hr hk hx
    unfold PAS.canRead at this ⊢; rw [e]; exact this
  have same : ∀ vr, aag.canRead vr → curVcpuOf s.archState.armCurrentVcpu vr = curVcpuOf t.archState.armCurrentVcpu vr :=
    fun vr h => ((hI0.states _ h).hyp vr rfl).2.1
  have full : ∀ (c : Option (ObjRef × Bool)) vr en, curVcpuOf c vr = some en → c = some (vr, en) := fun c vr en h => by
    rcases c with _ | ⟨p, b⟩
    · cases h
    · unfold curVcpuOf at h; dsimp only at h; split at h
      · next e => subst e; cases h; rfl
      · cases h
  refine ⟨?_, rd s hs hms hr⟩
  rcases hc : s.archState.armCurrentVcpu with _ | ⟨vr, en⟩
  · rcases hc' : t.archState.armCurrentVcpu with _ | ⟨vr, en⟩
    · rfl
    · have q := same vr (rd t ht hmt (hdt ▸ hr) vr en hc')
      rw [hc, hc'] at q; simp [curVcpuOf] at q
  · have q := same vr (rd s hs hms hr vr en hc)
    rw [hc] at q
    exact (full _ vr en (q.symm.trans (by simp [curVcpuOf]))).symm

/-! ### `vcpuSwitch` and `vcpuFlush` commute with writing the current thread and scheduler action (so their two-run lemmas hold at `SchedEq`) -/

def v5_Cm (c : ObjRef) (a : SchedulerAction) {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ σ, ∀ y ∈ (m σ).1, (y.1, setCA y.2 c a) ∈ (m (setCA σ c a)).1

section
variable {c : ObjRef} {a : SchedulerAction} {α β : Type}
theorem v5_Cm.bind {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : v5_Cm c a m) (hf : ∀ x, v5_Cm c a (f x)) : v5_Cm c a (m >>= f) :=
  fun σ y hy => by obtain ⟨z, hz, h⟩ := bind_mem hy; exact ⟨(z.1, setCA z.2 c a), hm σ z hz, hf z.1 z.2 y h⟩
theorem v5_Cm.pure (x : α) : v5_Cm c a (Pure.pure x : SMonad DetExt α) := fun σ y hy => by obtain rfl : y = (x, σ) := hy; exact rfl
theorem v5_Cm.gets (f : State DetExt → α) (h : ∀ σ, f (setCA σ c a) = f σ) : v5_Cm c a (NonDet.gets f : SMonad DetExt α) :=
  fun σ y hy => by obtain rfl : y = (f σ, σ) := hy; show _ = (f (setCA σ c a), setCA σ c a); rw [h]
theorem v5_Cm.modify (f : State DetExt → State DetExt) (h : ∀ σ, f (setCA σ c a) = setCA (f σ) c a) : v5_Cm c a (NonDet.modify f) :=
  fun σ y hy => by obtain rfl : y = ((), f σ) := hy; show _ = ((), f (setCA σ c a)); rw [h]
theorem v5_Cm.mop (m : MachineMonad α) : v5_Cm c a (doMachineOp m : SMonad DetExt α) :=
  v5_Cm.bind (v5_Cm.gets _ fun _ => rfl) fun _ => v5_Cm.bind (fun σ y hy => ⟨hy.1, by rw [hy.2]⟩) fun _ =>
    v5_Cm.bind (v5_Cm.modify _ fun _ => rfl) fun _ => v5_Cm.pure _
theorem v5_Cm.assertO (o : Option α) : v5_Cm c a (NonDet.assertOpt o : SMonad DetExt α) := by
  cases o with
  | none => exact fun σ y hy => absurd hy (by simp [NonDet.assertOpt, NonDet.fail])
  | some x => exact v5_Cm.pure x
theorem v5_Cm.getV (vr : ObjRef) : v5_Cm c a (getVcpu vr : SMonad DetExt Vcpu) :=
  v5_Cm.bind (v5_Cm.gets _ fun _ => rfl) fun _ => v5_Cm.assertO _
theorem v5_Cm.upd (vr : ObjRef) (f : Vcpu → Vcpu) : v5_Cm c a (vcpuUpdate vr f : SMonad DetExt Unit) := by
  have go : v5_Cm c a (getObject vr : SMonad DetExt KernelObject) := fun σ y hy => v5_Cm.assertO (c := c) (a := a) (σ.kheap vr) σ y hy
  have gp : ∀ o : KernelObject, v5_Cm c a (NonDet.get >>= fun s : State DetExt => NonDet.put { s with kheap := Function.update s.kheap vr (some o) }) :=
    fun o σ y hy => by
      obtain ⟨z, hz, h⟩ := bind_mem hy
      obtain rfl : z = (σ, σ) := hz
      obtain rfl : y = ((), { σ with kheap := Function.update σ.kheap vr (some o) }) := h
      exact ⟨(setCA σ c a, setCA σ c a), rfl, rfl⟩
  have asr : ∀ Q : Prop, v5_Cm c a (NonDet.assert Q : SMonad DetExt Unit) := fun Q σ y hy => by
    obtain ⟨h, rfl⟩ := hy; exact ⟨h, rfl⟩
  unfold vcpuUpdate setVcpu setObject
  exact v5_Cm.bind (v5_Cm.getV vr) fun _ => v5_Cm.bind go fun _ => v5_Cm.bind (asr _) fun _ => gp _
end

section
variable {c : ObjRef} {a : SchedulerAction} {α β : Type}
theorem v5_Cm.when {Q : Prop} [Decidable Q] {m : SMonad DetExt Unit} (h : v5_Cm c a m) : v5_Cm c a (NonDet.when Q m : SMonad DetExt Unit) := by
  unfold NonDet.when; split
  · exact h
  · exact v5_Cm.pure ()
theorem v5_Cm.mapM {f : α → SMonad DetExt β} (h : ∀ x, v5_Cm c a (f x)) : ∀ us : List α, v5_Cm c a (NonDet.mapM f us : SMonad DetExt (List β))
  | [] => v5_Cm.pure []
  | x :: r => v5_Cm.bind (h x) fun _ => v5_Cm.bind (v5_Cm.mapM h r) fun _ => v5_Cm.pure _
theorem v5_Cm.mapMx {f : α → SMonad DetExt Unit} (h : ∀ x, v5_Cm c a (f x)) : ∀ us : List α, v5_Cm c a (NonDet.mapMx f us : SMonad DetExt Unit)
  | [] => v5_Cm.pure ()
  | x :: r => v5_Cm.bind (h x) fun _ => v5_Cm.mapMx h r

macro "v5_cm" : tactic => `(tactic| repeat' first
  | with_reducible apply v5_Cm.bind | with_reducible apply v5_Cm.when | with_reducible apply v5_Cm.mapM | with_reducible apply v5_Cm.mapMx
  | with_reducible exact v5_Cm.pure _ | with_reducible exact v5_Cm.mop _ | with_reducible exact v5_Cm.getV _ | with_reducible exact v5_Cm.upd _ _
  | with_reducible exact v5_Cm.gets _ (fun _ => rfl) | with_reducible exact v5_Cm.modify _ (fun _ => rfl) | split | with_reducible intro _)

theorem v5_cmOps : (∀ o, v5_Cm c a (vcpuSave o : SMonad DetExt Unit)) ∧ (∀ o, v5_Cm c a (vcpuDisable o : SMonad DetExt Unit)) ∧
    (∀ vr, v5_Cm c a (vcpuEnable vr : SMonad DetExt Unit)) ∧ ∀ vr, v5_Cm c a (vcpuRestore vr : SMonad DetExt Unit) := by
  have en : ∀ vr, v5_Cm c a (vcpuEnable vr : SMonad DetExt Unit) := fun vr => by
    unfold vcpuEnable restoreVirtTimer vcpuRestoreReg isIrqActive getIrqState NonDet.liftM
    v5_cm
    all_goals
      exact (v5_Cm.bind (v5_Cm.gets (fun s : State DetExt => s.interruptStates irqVTimerEvent) fun _ => rfl)
        (fun x => v5_Cm.pure (decide (x ≠ IrqState.irqInactive))))
  refine ⟨fun o => ?_, fun o => ?_, en, fun vr => ?_⟩
  · unfold vcpuSave disableVirtTimer vcpuSaveRegRange vcpuSaveReg vgicUpdateLr vgicUpdate
    v5_cm
    all_goals exact fun _ _ h => h.elim
  · unfold vcpuDisable disableVirtTimer vcpuSaveReg vgicUpdate
    v5_cm
  · unfold vcpuRestore vcpuRestoreRegRange vcpuRestoreReg
    v5_cm
    all_goals exact en _

theorem v5_cmSwitch (v : Option ObjRef) : v5_Cm c a (vcpuSwitch v : SMonad DetExt Unit) := by
  obtain ⟨sv, ds, en, rs⟩ := v5_cmOps (c := c) (a := a)
  unfold vcpuSwitch
  repeat' first
    | with_reducible exact sv _ | with_reducible exact ds _ | with_reducible exact en _ | with_reducible exact rs _
    | with_reducible apply v5_Cm.bind | with_reducible apply v5_Cm.when | with_reducible exact v5_Cm.pure _ | with_reducible exact v5_Cm.mop _
    | with_reducible exact v5_Cm.gets _ (fun _ => rfl) | with_reducible exact v5_Cm.modify _ (fun _ => rfl) | split | with_reducible intro _
end

/-- `vcpuSwitch` in lock-step at the scheduler's relation. -/
theorem v5_switch_sched {v : Option ObjRef} {c : Option (ObjRef × Bool)} {st : IrqState} {n : Nat} (h64 : n ≤ 2 ^ 64)
    (hr : ∀ vr en, c = some (vr, en) → aag.canRead vr) (hn : ∀ new, v = some new → aag.canRead new) {s t : State DetExt}
    (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hs : SwP st n v c s) (ht : SwP st n v c t) {x y : Unit × State DetExt}
    (hx : x ∈ ((vcpuSwitch v : SMonad DetExt Unit) s).1) (hy : y ∈ ((vcpuSwitch v : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have go : ∀ k b, ReadsEquiv aag (setCA x.2 k b) (setCA y.2 k b) ∧ AffectsEquiv aag l (setCA x.2 k b) (setCA y.2 k b) := fun k b =>
    vcpuSwitch_rr aag l v c st n h64 hr hn (hS k b) (hA.setCA k b) hs ht (v5_cmSwitch v s x hx) (v5_cmSwitch v t y hy)
  refine ⟨fun k b => (go k b).1, fun hc => ?_⟩
  have q := (go 0 .resumeCurThread).2 hc
  exact { kheap := q.kheap, machine := q.machine, cdt := q.cdt, cdtList := q.cdtList, isOriginal := q.isOriginal, irqStates := q.irqStates,
          irqNode := q.irqNode, readyQueues := q.readyQueues, asids := q.asids, hyp := q.hyp, fpu := q.fpu, releaseQueue := q.releaseQueue }

/-- `vcpuSwitch` keeps every `Stab` invariant that does not depend on which VCPU is current. -/
theorem v5_kpSwitch {P : State DetExt → Prop} (hS : Stab P)
    (hC : ∀ (σ : State DetExt) c, P σ → P { σ with archState := { σ.archState with armCurrentVcpu := c } }) (v : Option ObjRef) :
    Kp P (vcpuSwitch v : SMonad DetExt Unit) := by
  obtain ⟨sv, rs, en, ds⟩ := Stab.ops hS
  have md : ∀ c, Kp P (NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := c } }) :=
    fun c σ h y hy => by
      obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := c } }) := hy
      exact hC σ c h
  unfold vcpuSwitch
  repeat' first
    | with_reducible exact sv _ | with_reducible exact rs _ | with_reducible exact en _ | with_reducible exact ds _
    | with_reducible apply Kp.bind | with_reducible apply Kp.when | with_reducible exact Kp.pure _ | with_reducible exact Kp.gets _
    | with_reducible exact md _ | exact Kp.mop hS.1 | split | with_reducible intro _

end

end Fl4ProofsA64.P4
