/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage V5-1: a silent `vcpuSwitch` is equivalent to its own start** (one run).
Both VCPUs involved are unobserved (`Silent`). The channel: `ReadsEquiv.irqMasks` compares all interrupt masks, and `restore_virt_timer` writes
`irqMasks[irqVTimerEvent]` from the new VCPU's `vcpuVppiMasked`. Premises (single state): [S] `v5s_SilVMasked` (every silent VCPU has its virtual-timer
event masked; this restricts the virtual timer of unobserved guests, not of the subject's) and `VtM` (the virtual-timer interrupt is masked at the start).
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuTimer
import Fl4ProofsA64.P4.ConfSchedChk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L} {σ0 : State DetExt}

/-- [S] Every silent VCPU object has the virtual-timer event masked. -/
def v5s_SilVMasked (aag : PASA L) (l : L) (σ : State DetExt) : Prop :=
  ∀ v g, Silent aag l v → vcpuAt σ v = some g → g.vcpuVppiMasked (the (irqVppiEventIndex irqVTimerEvent)) = true

/-- `σ0` with the heap, the hardware VCPU state, the opaque machine rest and the current VCPU replaced. -/
abbrev v5s_S (σ0 : State DetExt) (K : KHeap) (v : VcpuState) (mr : MachineStateRest) (c : Option (ObjRef × Bool)) : State DetExt :=
  { σ0 with kheap := K, machineState := { σ0.machineState with vcpuState := v, machineStateRest := mr },
            archState := { σ0.archState with armCurrentVcpu := c } }

/-- `σ` differs from `σ0` only in silent VCPU objects (masks kept), the hardware VCPU state, the opaque machine rest and the current VCPU (silent). -/
def v5s_F (aag : PASA L) (l : L) (σ0 σ : State DetExt) : Prop :=
  (∀ p, σ.kheap p = σ0.kheap p ∨ (Silent aag l p ∧ ∃ g g', σ0.kheap p = some (.archObj (.vcpu g)) ∧ σ.kheap p = some (.archObj (.vcpu g')) ∧
    g'.vcpuVppiMasked = g.vcpuVppiMasked)) ∧
  (∃ K v mr c, σ = v5s_S σ0 K v mr c) ∧
  ∀ w en, σ.archState.armCurrentVcpu = some (w, en) → Silent aag l w

theorem v5s_F.refl (hc : ∀ w en, σ0.archState.armCurrentVcpu = some (w, en) → Silent aag l w) : v5s_F aag l σ0 σ0 :=
  ⟨fun _ => Or.inl rfl, ⟨_, _, _, _, rfl⟩, hc⟩

/-- A `v5s_F` step is invisible to the subject and to `l`. -/
theorem v5s_F.equiv {σ : State DetExt} (h : v5s_F aag l σ0 σ) (hc0 : ∀ w en, σ0.archState.armCurrentVcpu = some (w, en) → Silent aag l w) :
    ReadsEquiv aag σ0 σ ∧ AffectsEquiv aag l σ0 σ := by
  obtain ⟨hk, ⟨K, v, mr, c, rfl⟩, hc⟩ := h
  have obs : ∀ x, aag.canRead x ∨ aag.canAffect l x → ¬ Silent aag l x := fun x hx s => hx.elim s.1 s.2
  have hkx : ∀ x, aag.canRead x ∨ aag.canAffect l x → K x = σ0.kheap x := fun x hx => (hk x).resolve_right fun r => obs x hx r.1
  have hp : ∀ p σ', σ'.kheap = K → asidPoolOf σ' p = asidPoolOf σ0 p := fun p (σ' : State DetExt) e => by
    unfold asidPoolOf; rw [e]
    rcases hk p with h | ⟨_, g, g', h1, h2, _⟩
    · rw [show K p = σ0.kheap p from h]
    · rw [show K p = some (.archObj (.vcpu g')) from h2, h1]
  have cur : ∀ (d : Option (ObjRef × Bool)), (∀ w en, d = some (w, en) → Silent aag l w) → ∀ x, ¬ Silent aag l x → curVcpuOf d x = none := by
    intro d hd x hx
    rcases d with _ | ⟨w, en⟩
    · rfl
    · exact if_neg fun (e : x = w) => hx (e ▸ hd w en rfl)
  have core : ∀ (P : ObjRef → Prop) (Q : Irq → Prop) (R : Asid → Prop) (S : Domain → Prop), (∀ x, P x → aag.canRead x ∨ aag.canAffect l x) →
      StatesEquivFor P Q R S σ0 (v5s_S σ0 K v mr c) := fun P Q R S hP =>
    { kheap := fun x hx => (hkx x (hP x hx)).symm
      machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      cdt := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun _ _ _ => ⟨rfl, fun p _ => by
        have e := hp p (v5s_S σ0 K v mr c) rfl
        exact ⟨by rw [e], fun q q' h1 h2 => by rw [e, h1] at h2; cases h2; rfl⟩⟩
      hyp := fun x hx => by
        have n0 := cur _ hc0 x (obs x (hP x hx))
        have n1 := cur c hc x (obs x (hP x hx))
        refine ⟨rfl, n0.trans n1.symm, ?_⟩
        have ev : vcpuAt { σ0 with kheap := K } x = vcpuAt σ0 x := by simp only [vcpuAt, hkx x (hP x hx)]
        unfold hwVcpuOf
        dsimp only
        rw [n0, n1]
        exact (vcpuOfState_none _ v _ _).trans (congrArg _ ev.symm)
      fpu := fun _ _ => rfl
      releaseQueue := rfl }
  have lab : ∀ {d x}, SubjectReads aag.policy aag.subject d → aag.objAbs x = d → aag.canRead x := fun hd e => by
    show SubjectReads aag.policy aag.subject (aag.objAbs _)
    rw [e]; exact hd
  exact ⟨{ ReadsEquiv.refl aag σ0 with
      states := fun d hd => core _ _ _ _ fun x e => Or.inl (lab hd e)
      irqState := rfl
      timeState := rfl
      lastMachineTime := rfl
      irqMasks := rfl },
    fun hc' => core _ _ _ _ fun x hx => Or.inr ⟨hc', hx⟩⟩

/-- A machine operation that touches only the hardware VCPU state and the opaque rest. -/
def v5s_M {α : Type} (m : MachineMonad α) : Prop :=
  ∀ ms, ∀ w ∈ (m ms).1, ∃ v mr, w.2 = { ms with vcpuState := v, machineStateRest := mr }

theorem v5s_M.pure {α : Type} (a : α) : v5s_M (Pure.pure a : MachineMonad α) := fun ms w h => by
  obtain rfl : w = (a, ms) := h; exact ⟨_, _, rfl⟩
theorem v5s_M.gets {α : Type} (f : MachineState → α) : v5s_M (NonDet.gets f) := fun ms w h => by
  obtain rfl : w = (f ms, ms) := h; exact ⟨_, _, rfl⟩
theorem v5s_M.lift (f : MachineRestMonad Unit) : v5s_M (machineOpLift f) := fun ms w h => by
  obtain ⟨mr, e⟩ := HwF.lift f ms w h; exact ⟨_, mr, e⟩
theorem v5s_M.bind {α β : Type} {a : MachineMonad α} {b : α → MachineMonad β} (ha : v5s_M a) (hb : ∀ x, v5s_M (b x)) :
    v5s_M (a >>= b) := fun ms w h => by
  obtain ⟨z, h1, h2⟩ := nbind_mem h
  obtain ⟨v1, m1, e1⟩ := ha ms z h1
  obtain ⟨v2, m2, e2⟩ := hb z.1 z.2 w h2
  exact ⟨v2, m2, by rw [e2, e1]⟩
theorem v5s_M.set (G : MachineState → VcpuState) (f : MachineRestMonad Unit) :
    v5s_M (NonDet.modify (fun ms : MachineState => { ms with vcpuState := G ms }) >>= fun _ => machineOpLift f) := fun ms w h => by
  obtain ⟨z, h1, h2⟩ := nbind_mem h
  have e1 : z = ((), { ms with vcpuState := G ms }) := h1
  obtain ⟨mr, e⟩ := machineOpLift_rest f (show (w.1, w.2) ∈ (machineOpLift f z.2).1 from h2)
  exact ⟨_, mr, by rw [e, e1]⟩
theorem v5s_M.mapM {α β : Type} {f : α → MachineMonad β} (h : ∀ a, v5s_M (f a)) : ∀ us : List α, v5s_M (NonDet.mapM f us)
  | [] => v5s_M.pure []
  | a :: r => v5s_M.bind (h a) fun _ => v5s_M.bind (v5s_M.mapM h r) fun _ => v5s_M.pure _

theorem v5s_mop {α : Type} {m : MachineMonad α} (hm : v5s_M m) : Kp (v5s_F aag l σ0) (doMachineOp m : SMonad DetExt α) :=
  fun σ h y hy => by
    obtain ⟨ms, e, hx⟩ := doMachineOp_mem hy
    obtain ⟨v', mr', e2⟩ := hm _ _ hx
    obtain ⟨hk, ⟨K, v, mr, c, hσ⟩, hc⟩ := h
    dsimp only at e2
    subst hσ
    rw [e, e2]
    exact ⟨hk, ⟨K, v', mr', c, rfl⟩, hc⟩

/-- Writing a silent VCPU, keeping its virtual-timer mask. -/
theorem v5s_upd {vr : ObjRef} {f : Vcpu → Vcpu} (hs : Silent aag l vr) (hf : ∀ g, (f g).vcpuVppiMasked = g.vcpuVppiMasked) :
    Kp (v5s_F aag l σ0) (vcpuUpdate vr f : SMonad DetExt Unit) := fun σ h y hy => by
  unfold vcpuUpdate setVcpu at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  obtain ⟨ka, ea⟩ := getVcpu_mem ha
  rw [ea] at h1
  obtain ⟨_, _, e2⟩ := setObject_memC h1
  obtain ⟨hk, ⟨K, v, mr, c, hσ⟩, hc⟩ := h
  rw [e2]
  refine ⟨fun p => ?_, ⟨Function.update K vr (some (.archObj (.vcpu (f a.1)))), v, mr, c, by subst hσ; rfl⟩, hc⟩
  by_cases e : p = vr
  · subst e
    refine Or.inr ⟨hs, ?_⟩
    rcases hk p with r | ⟨_, g, g', h0, h2, h3⟩
    · exact ⟨a.1, f a.1, r ▸ ka, by simp [updHeap], hf _⟩
    · obtain rfl : g' = a.1 := by rw [ka] at h2; injection h2 with h2; injection h2 with h2; injection h2 with h2; exact h2.symm
      exact ⟨g, f a.1, h0, by simp [updHeap], (hf _).trans h3⟩
  · simpa [updHeap, Function.update_apply, e] using hk p

/-- A silent VCPU read in a `v5s_F` state has the virtual-timer event masked. -/
theorem v5s_getV_bind {α : Type} {vr : ObjRef} {f : Vcpu → SMonad DetExt α} (hs : Silent aag l vr) (hM : v5s_SilVMasked aag l σ0)
    (hf : ∀ g : Vcpu, g.vcpuVppiMasked (the (irqVppiEventIndex irqVTimerEvent)) = true → Kp (v5s_F aag l σ0) (f g)) :
    Kp (v5s_F aag l σ0) (getVcpu vr >>= f) := fun σ h y hy => by
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  obtain ⟨ka, ea⟩ := getVcpu_mem ha
  rw [ea] at h1
  refine hf a.1 ?_ σ h y h1
  rcases h.1 vr with r | ⟨_, g, g', h0, h2, h3⟩
  · exact hM vr a.1 hs (by simp [vcpuAt, ← r, ka])
  · obtain rfl : g' = a.1 := by rw [ka] at h2; injection h2 with h2; injection h2 with h2; injection h2 with h2; exact h2.symm
    rw [h3]; exact hM vr g hs (by simp [vcpuAt, h0])

/-- Masking the (already masked) virtual-timer interrupt changes nothing. -/
theorem v5s_mask (ht : VtM σ0) : Kp (v5s_F aag l σ0) (doMachineOp (maskInterrupt true irqVTimerEvent) : SMonad DetExt Unit) :=
  fun σ h y hy => by
    obtain ⟨ms, e, hx⟩ := doMachineOp_mem hy
    obtain ⟨_, e2⟩ := Prod.mk.inj (show (y.1, ms) = ((), _) from hx)
    have m : σ.machineState.irqMasks irqVTimerEvent = true := by
      obtain ⟨K, v, mr, c, hσ⟩ := h.2.1
      rw [hσ]; exact ht
    have : ms = σ.machineState := by rw [e2, ← m]; dsimp only; rw [Function.update_eq_self]
    rw [e, this]; exact h

theorem v5s_saveReg {vr : ObjRef} (hs : Silent aag l vr) (reg : VCPUReg) : Kp (v5s_F aag l σ0) (vcpuSaveReg vr reg : SMonad DetExt Unit) :=
  Kp.bind (v5s_mop (v5s_M.gets (fun ms => ms.vcpuState.vcpuRegs reg))) fun _ => v5s_upd hs fun _ => rfl
theorem v5s_restoreReg {vr : ObjRef} (reg : VCPUReg) : Kp (v5s_F aag l σ0) (vcpuRestoreReg vr reg : SMonad DetExt Unit) :=
  Kp.bind Kp.getV fun _ => v5s_mop (v5s_M.set _ _)

macro "v5s_mm" : tactic => `(tactic| repeat' first
  | with_reducible apply v5s_M.bind | with_reducible apply v5s_M.mapM | exact v5s_M.set _ _ | exact v5s_M.lift _
  | exact v5s_M.gets _ | exact v5s_M.pure _ | apply v5s_M.bind | intro _)

/-- `vcpuSave` of a silent VCPU. -/
theorem v5s_save {vr : ObjRef} {en : Bool} (hs : Silent aag l vr) : Kp (v5s_F aag l σ0) (vcpuSave (some (vr, en)) : SMonad DetExt Unit) := by
  unfold vcpuSave disableVirtTimer vcpuSaveRegRange vgicUpdateLr vgicUpdate
  dsimp only
  repeat' first
    | with_reducible apply Kp.bind | with_reducible apply Kp.when | with_reducible apply Kp.mapMx | with_reducible apply Kp.mapM
    | with_reducible exact Kp.pure _ | with_reducible exact Kp.gets _ | with_reducible exact v5s_saveReg hs _
    | (with_reducible apply v5s_mop); v5s_mm | with_reducible exact v5s_upd hs fun _ => rfl | intro _

/-- `vcpuDisable` of a silent VCPU: the only mask write is `true`. -/
theorem v5s_disable {o : Option ObjRef} (hs : ∀ vr, o = some vr → Silent aag l vr) (ht : VtM σ0) :
    Kp (v5s_F aag l σ0) (vcpuDisable o : SMonad DetExt Unit) := by
  unfold vcpuDisable disableVirtTimer vgicUpdate
  rcases o with _ | vr <;> dsimp only
  all_goals
    repeat' first
      | with_reducible apply Kp.bind | with_reducible exact Kp.pure _ | with_reducible exact v5s_mask ht
      | with_reducible exact v5s_saveReg (hs _ rfl) _ | (with_reducible apply v5s_mop); v5s_mm
      | with_reducible exact v5s_upd (hs _ rfl) fun _ => rfl | intro _

theorem v5s_virtTimer {vr : ObjRef} (hs : Silent aag l vr) (hM : v5s_SilVMasked aag l σ0) (ht : VtM σ0) :
    Kp (v5s_F aag l σ0) (restoreVirtTimer vr : SMonad DetExt Unit) := by
  unfold restoreVirtTimer
  refine Kp.bind (v5s_restoreReg _) fun _ => Kp.bind (v5s_restoreReg _) fun _ => Kp.bind (v5s_restoreReg _) fun _ =>
    v5s_getV_bind hs hM fun g hg => ?_
  intro σ h y hy
  obtain ⟨z, hz, h1⟩ := bind_mem hy
  obtain rfl : z = (g.vcpuVppiMasked (the (irqVppiEventIndex irqVTimerEvent)), σ) := hz
  dsimp only at h1
  rw [hg] at h1
  have act : Kp (v5s_F aag l σ0) (isIrqActive irqVTimerEvent : SMonad DetExt Bool) := Kp.bind (Kp.gets _) fun _ => Kp.pure _
  exact Kp.bind act (fun _ => Kp.bind (Kp.when (v5s_mask ht)) fun _ => v5s_restoreReg _) σ h y h1

theorem v5s_enable {vr : ObjRef} (hs : Silent aag l vr) (hM : v5s_SilVMasked aag l σ0) (ht : VtM σ0) :
    Kp (v5s_F aag l σ0) (vcpuEnable vr : SMonad DetExt Unit) := by
  unfold vcpuEnable
  exact Kp.bind (v5s_restoreReg _) fun _ => Kp.bind (v5s_restoreReg _) fun _ => Kp.bind Kp.getV fun _ =>
    Kp.bind (v5s_mop (by v5s_mm)) fun _ => Kp.bind (v5s_restoreReg _) fun _ => v5s_virtTimer hs hM ht

theorem v5s_restore {vr : ObjRef} (hs : Silent aag l vr) (hM : v5s_SilVMasked aag l σ0) (ht : VtM σ0) :
    Kp (v5s_F aag l σ0) (vcpuRestore vr : SMonad DetExt Unit) := by
  unfold vcpuRestore
  exact Kp.bind (v5s_mop (by v5s_mm)) fun _ => Kp.bind (v5s_mop (by v5s_mm)) fun _ => Kp.bind Kp.getV fun _ =>
    Kp.bind (Kp.pure _) fun _ => Kp.bind (Kp.gets _) fun _ => Kp.bind (Kp.pure _) fun _ => Kp.bind (v5s_mop (by v5s_mm)) fun _ =>
    Kp.bind (Kp.mapMx _ fun _ _ => v5s_restoreReg _) fun _ => v5s_enable hs hM ht

theorem v5s_setCur {c : Option (ObjRef × Bool)} (hc : ∀ w en, c = some (w, en) → Silent aag l w) :
    Kp (v5s_F aag l σ0) (NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := c } }) :=
  fun σ h y hy => by
    obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := c } }) := hy
    obtain ⟨hk, ⟨K, v, mr, c', hσ⟩, _⟩ := h
    subst hσ
    exact ⟨hk, ⟨K, v, mr, c, rfl⟩, hc⟩

/-- `vcpuSwitch` between silent VCPUs stays inside the silent frame. -/
theorem v5s_switchF {v : Option ObjRef} (hv : ∀ new, v = some new → Silent aag l new) (hM : v5s_SilVMasked aag l σ0) (ht : VtM σ0) :
    Kp (v5s_F aag l σ0) (vcpuSwitch v : SMonad DetExt Unit) := by
  intro σ h x hx
  have one : ∀ (w : ObjRef) (b : Bool), Silent aag l w → ∀ (w' : ObjRef) (en : Bool), some (w, b) = some (w', en) → Silent aag l w' :=
    fun w b hw w' en e => by cases e; exact hw
  unfold vcpuSwitch at hx
  rcases v with _ | new <;> dsimp only at hx <;> obtain ⟨a, ha, h1⟩ := bind_mem hx <;>
    obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha <;> dsimp only at h1 <;>
    obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩ <;> rw [hc] at h1 <;>
    rcases c with _ | ⟨vr, en⟩ <;> dsimp only at h1
  · exact Kp.pure _ σ h x h1
  · have hs := h.2.2 vr en hc
    exact Kp.bind (Kp.when (Kp.bind (v5s_disable (fun _ e => by cases e; exact hs) ht) fun _ => v5s_setCur (one vr false hs)))
      (fun _ => Kp.pure _) σ h x h1
  · have hn := hv new rfl
    exact Kp.bind (v5s_restore hn hM ht) (fun _ => v5s_setCur (one new true hn)) σ h x h1
  · have hn := hv new rfl
    have hs := h.2.2 vr en hc
    by_cases e : vr ≠ new
    · rw [if_pos e] at h1
      exact Kp.bind (v5s_save hs) (fun _ => Kp.bind (v5s_restore hn hM ht) fun _ => v5s_setCur (one new true hn)) σ h x h1
    · rw [if_neg e] at h1
      exact Kp.when (Kp.bind (v5s_mop (by v5s_mm)) fun _ => Kp.bind (v5s_enable hn hM ht) fun _ => v5s_setCur (one new true hn)) σ h x h1

/-- **A silent `vcpuSwitch`** is invisible to the subject and to `l`, and keeps the silent-domain facts. -/
theorem v5s_vcpuSwitch_silent {σ : State DetExt} {v : Option ObjRef} (hv : ∀ new, v = some new → Silent aag l new)
    (hc : ∀ w en, σ.archState.armCurrentVcpu = some (w, en) → Silent aag l w) (hM : v5s_SilVMasked aag l σ) (ht : VtM σ)
    {x : Unit × State DetExt} (hx : x ∈ ((vcpuSwitch v : SMonad DetExt Unit) σ).1) :
    (ReadsEquiv aag σ x.2 ∧ AffectsEquiv aag l σ x.2) ∧ VtM x.2 ∧ v5s_SilVMasked aag l x.2 ∧
      ∀ w en, x.2.archState.armCurrentVcpu = some (w, en) → Silent aag l w := by
  have h := v5s_switchF hv hM ht σ (v5s_F.refl hc) x hx
  refine ⟨h.equiv hc, ?_, fun w g hw hg => ?_, h.2.2⟩
  · obtain ⟨K, vs, mr, c, e⟩ := h.2.1
    rw [e]; exact ht
  · rcases h.1 w with r | ⟨_, g0, g', h0, h2, h3⟩
    · exact hM w g hw (by simpa only [vcpuAt, r] using hg)
    · obtain rfl : g' = g := by simpa [vcpuAt, h2] using hg
      rw [h3]; exact hM w g0 hw (by simp [vcpuAt, h0])

end

end Fl4ProofsA64.P4
