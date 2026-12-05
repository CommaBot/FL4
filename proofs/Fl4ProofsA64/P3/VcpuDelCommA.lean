/-
P3 (aarch64, A64-P3 S4 VCPU delete-hooks): **Spec commutation (`fl4Dissociate_comm_tcbFinA`)
and `dissociateVcpuTcb` / `vcpuDisable none` machine-state characterization**.

Handles all branches of `σ.archState.armCurrentVcpu` (including `some (v, true)` via
`VsUnmapA.machineOpLift_okA`, with no `armCurrentVcpu = none` premise):
- `vcpuDisableNoneMopA_comm`: `vcpuDisable none` is total (`NdOkA`), preserves
  `underlyingMemory`, `timeState`, and `lastMachineTime`, and commutes with
  `underlyingMemory` updates.
- `dissociateVcpuTcb_mem_iffA`: exact forward existence & inverse characterization of
  `((), σ1) ∈ (dissociateVcpuTcb (Z := Unit) v t σ).1`.
- `fl4Dissociate_comm_tcbFinA`: moves `dissociateVcpuTcb v t` from before
  `unbindNotification t >> unbindFromSc t >> suspend t` to after it (matching
  `fl4FinaliseCap (.threadCap t) true`'s `prepareThreadDelete t` position).
-/
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.VcpuSpecA
import Fl4ProofsA64.P3.VcpuPremisesA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3

noncomputable section

/-! ## Section 1: `vcpuDisable none` and `dissociateVcpuTcb` -/

private theorem nd_bind_oneV {σ α β : Type} {m : NonDet σ α} {s s' : σ} {a : α}
    (h : m s = ({(a, s')}, False)) (f : α → NonDet σ β) :
    (NonDet.bind m f) s = f a s' := by
  simp [NonDet.bind, h]

private theorem nd_bind_mem_iffA {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β}
    {s s' : σ} {b : β} :
    (b, s') ∈ ((m >>= f) s).1 ↔ ∃ a sm, (a, sm) ∈ (m s).1 ∧ (b, s') ∈ (f a sm).1 := by
  change (b, s') ∈ {r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1} ↔ _
  simp only [Set.mem_setOf_eq, Prod.exists]

private theorem nd_pure_mem_iffA {σ α : Type} {a b : α} {s s' : σ} :
    (b, s') ∈ ((pure a : NonDet σ α) s).1 ↔ b = a ∧ s' = s := by
  simp [Pure.pure, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq]

private theorem nd_gets_mem_iffA {σ α : Type} {f : σ → α} {a : α} {s s' : σ} :
    (a, s') ∈ (NonDet.gets f s).1 ↔ a = f s ∧ s' = s := by
  simp [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq]

private theorem nd_bind_getsV {σ α β : Type} (f : σ → α) (k : α → NonDet σ β) (s : σ) :
    (NonDet.gets f >>= k) s = k (f s) s := by
  simp [Bind.bind, NonDet.bind, NonDet.gets]

private theorem nd_get_mem_iffA {σ : Type} {a s s' : σ} :
    (a, s') ∈ (NonDet.get s).1 ↔ a = s ∧ s' = s := by
  simp [NonDet.get, Set.mem_singleton_iff, Prod.mk.injEq]

private theorem nd_put_mem_iffA {σ : Type} {s0 s s' : σ} {u : Unit} :
    (u, s') ∈ (NonDet.put s0 s).1 ↔ s' = s0 := by
  cases u; simp [NonDet.put, Set.mem_singleton_iff, Prod.mk.injEq]

private theorem nd_modify_mem_iffA {σ : Type} {f : σ → σ} {u : Unit} {s s' : σ} :
    (u, s') ∈ (NonDet.modify f s).1 ↔ s' = f s := by
  cases u; simp [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq]

private theorem nd_selectF_mem_iffA {σ α : Type} {r : Set α × Prop} {a : α} {s s' : σ} :
    (a, s') ∈ (NonDet.selectF r s).1 ↔ a ∈ r.1 ∧ s' = s := by
  simp [NonDet.selectF]

private theorem nd_assert_mem_iffA {σ : Type} {p : Prop} {u : Unit} {s s' : σ} :
    (u, s') ∈ (NonDet.assert p s).1 ↔ p ∧ s' = s := by
  cases u; simp [NonDet.assert, Prod.mk.injEq]

private theorem asUser_det_eqV {α : Type} {σ : State Unit} {t : ObjRef} {x : Tcb}
    {f : UserMonad α} {a : α} {uc' : UserContext}
    (hkt : σ.kheap t = some (.tcb x))
    (hf : f (archTcbContextGet x.tcbArch) = ({(a, uc')}, False)) :
    asUser (Z := Unit) t f σ =
      ({(a, { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch })) })}, False) := by
  unfold asUser
  have hgt : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    unfold NonDet.getsThe getTcb readObject; rw [hkt]; rfl
  change (NonDet.bind (NonDet.getsThe (getTcb t)) _) σ = _
  rw [nd_bind_oneV hgt]
  have hp1 : ∀ {γ : Type} (y : γ) (k : γ → SMonad Unit α), ((pure y : SMonad Unit γ) >>= k) σ = k y σ :=
    fun y k => by simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]
  rw [hp1]
  have hsf : NonDet.selectF (f (archTcbContextGet x.tcbArch)) σ = ({((a, uc'), σ)}, False) := by
    unfold NonDet.selectF; rw [hf]; ext ⟨p1, p2⟩
    · simp [Prod.mk.injEq]
    · rfl
  change (NonDet.bind (NonDet.selectF _) _) σ = _
  rw [nd_bind_oneV hsf]
  dsimp only
  rw [hp1]
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) σ =
      ({((), { σ with kheap := Function.update σ.kheap t (some (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch })) })}, False) := by
    unfold setObject getObject readObject
    have hgo : NonDet.getsThe (fun s : State Unit => s.kheap t) σ = ({(.tcb x, σ)}, False) := by
      unfold NonDet.getsThe; dsimp only; rw [hkt]; rfl
    change (NonDet.bind (NonDet.getsThe _) _) σ = _
    rw [nd_bind_oneV hgo]
    have hass : (NonDet.assert (aType (.tcb x) = aType (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch })) : SMonad Unit Unit) σ = ({((), σ)}, False) := by
      simp [NonDet.assert, aType]
    change (NonDet.bind (NonDet.assert _) _) σ = _
    rw [nd_bind_oneV hass]
    change (NonDet.bind NonDet.get _) σ = _
    rw [nd_bind_oneV (m := NonDet.get) rfl]; rfl
  change (NonDet.bind (setObject _ _) _) σ = _
  rw [nd_bind_oneV hso]; rfl

/-- Machine-state relation kept by `vcpuDisable none`: `underlyingMemory`, `timeState`,
and `lastMachineTime` are unchanged. -/
def MsKeepUmTimeA (ms ms' : MachineState) : Prop :=
  ms'.underlyingMemory = ms.underlyingMemory ∧
  ms'.timeState = ms.timeState ∧
  ms'.lastMachineTime = ms.lastMachineTime

theorem msKeepUmTimeA_refl (ms : MachineState) : MsKeepUmTimeA ms ms := ⟨rfl, rfl, rfl⟩

theorem msKeepUmTimeA_trans (a b c : MachineState)
    (h1 : MsKeepUmTimeA a b) (h2 : MsKeepUmTimeA b c) : MsKeepUmTimeA a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- A machine operation that is total, preserves `underlyingMemory`/`timeState`/`lastMachineTime`,
and commutes with arbitrary `underlyingMemory` updates. -/
structure MopCommUmA (mop : MachineMonad Unit) : Prop where
  ok : NdOkA MsKeepUmTimeA mop
  comm : ∀ ms ms' um, ((), ms') ∈ (mop ms).1 →
    ((), { ms' with underlyingMemory := um }) ∈ (mop { ms with underlyingMemory := um }).1

private theorem mopCommUmA_pure : MopCommUmA (pure ()) where
  ok := NdOkA.pure msKeepUmTimeA_refl ()
  comm := fun _ _ _ h => by
    have heq := (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
    subst heq; exact Set.mem_singleton _

private theorem mopCommUmA_bind {m1 m2 : MachineMonad Unit}
    (h1 : MopCommUmA m1) (h2 : MopCommUmA m2) : MopCommUmA (do m1; m2) where
  ok := NdOkA.bind msKeepUmTimeA_trans h1.ok (fun _ => h2.ok)
  comm := fun ms ms' um h => by
    simp only [Bind.bind, NonDet.bind, Set.mem_iUnion] at h ⊢
    rcases h with ⟨⟨⟨⟩, ms1⟩, hm1, hm2⟩
    exact ⟨((), { ms1 with underlyingMemory := um }), h1.comm ms ms1 um hm1, h2.comm ms1 ms' um hm2⟩

private theorem mopCommUmA_lift (g : MachineRestMonad Unit) : MopCommUmA (machineOpLift g) where
  ok := by
    unfold machineOpLift machineRestLift
    refine NdOkA.bind msKeepUmTimeA_trans (NdOkA.gets msKeepUmTimeA_refl _) fun mr =>
      NdOkA.bind msKeepUmTimeA_trans (NdOkA.selectF msKeepUmTimeA_refl ((ignoreFailure_okA g) mr).1
        ((ignoreFailure_okA g) mr).2.1) fun x => ?_
    rcases x with ⟨r, mr'⟩
    exact NdOkA.bind msKeepUmTimeA_trans (NdOkA.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
      NdOkA.pure msKeepUmTimeA_refl r
  comm := fun ms ms' um h => by
    unfold machineOpLift machineRestLift at h ⊢
    simp only [nd_bind_mem_iffA, nd_gets_mem_iffA, nd_selectF_mem_iffA, nd_modify_mem_iffA,
      nd_pure_mem_iffA] at h ⊢
    rcases h with ⟨mr, s1, ⟨rfl, rfl⟩, ⟨⟨⟩, mr'⟩, s2, ⟨hmem, rfl⟩, ⟨⟩, s3, rfl, _, rfl⟩
    exact ⟨s2.machineStateRest, { s2 with underlyingMemory := um }, ⟨rfl, rfl⟩,
      ((), mr'), { s2 with underlyingMemory := um }, ⟨hmem, rfl⟩,
      (), { s2 with underlyingMemory := um, machineStateRest := mr' }, rfl, trivial, rfl⟩

private theorem mopCommUmA_modify_keep (f : MachineState → MachineState)
    (hok : ∀ ms, MsKeepUmTimeA ms (f ms))
    (hcomm : ∀ ms um, { f ms with underlyingMemory := um } = f { ms with underlyingMemory := um }) :
    MopCommUmA (NonDet.modify f) where
  ok := NdOkA.modify hok
  comm := fun ms _ um h => by
    simp only [NonDet.modify, Set.mem_singleton_iff] at h ⊢
    rcases Prod.mk.inj h with ⟨_, rfl⟩
    exact Prod.ext rfl (hcomm ms um)

private theorem mopCommUmA_mask (m : Bool) (irq : Irq) : MopCommUmA (maskInterrupt m irq) :=
  mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)

/-- Combined machine operation executed by `vcpuDisable none`. -/
def vcpuDisableNoneMopA : MachineMonad Unit := do
  dsb
  setGicVcpuCtrlHcr 0
  dsb
  setSCTLR sctlrDefault
  writeTCR tcrEL1Native
  setHCR hcrNative
  isb
  enableFpuEL01
  writeVCPUHardwareReg .vcpuRegCNTV_CTL 0
  checkExportArchTimer
  maskInterrupt true irqVTimerEvent

theorem vcpuDisableNoneMopA_comm : MopCommUmA vcpuDisableNoneMopA := by
  unfold vcpuDisableNoneMopA dsb setGicVcpuCtrlHcr setSCTLR writeTCR setHCR isb
    enableFpuEL01 writeVCPUHardwareReg checkExportArchTimer
  refine mopCommUmA_bind (mopCommUmA_lift _) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  refine mopCommUmA_bind (mopCommUmA_lift _) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  refine mopCommUmA_bind (mopCommUmA_lift _) ?_
  refine mopCommUmA_bind (mopCommUmA_lift _) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  refine mopCommUmA_bind (mopCommUmA_bind (mopCommUmA_modify_keep _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl)) (mopCommUmA_lift _)) ?_
  exact mopCommUmA_mask true irqVTimerEvent

theorem doMachineOp_mem_iffA {mop : MachineMonad Unit} {σ τ : State Unit} :
    ((), τ) ∈ (doMachineOp (Z := Unit) mop σ).1 ↔
      ∃ ms', ((), ms') ∈ (mop σ.machineState).1 ∧ τ = { σ with machineState := ms' } := by
  unfold doMachineOp
  simp only [nd_bind_mem_iffA, nd_gets_mem_iffA, nd_selectF_mem_iffA, nd_modify_mem_iffA,
    nd_pure_mem_iffA]
  constructor
  · rintro ⟨ms0, s0, ⟨rfl, rfl⟩, ⟨⟨⟩, ms'⟩, s1, ⟨hm, rfl⟩, ⟨⟩, s2, rfl, _, rfl⟩
    exact ⟨ms', hm, rfl⟩
  · rintro ⟨ms', hm, rfl⟩
    exact ⟨σ.machineState, σ, ⟨rfl, rfl⟩, ((), ms'), σ, ⟨hm, rfl⟩,
      (), { σ with machineState := ms' }, rfl, trivial, rfl⟩

theorem doMachineOp_fail_iffA {mop : MachineMonad Unit} {σ : State Unit} :
    (doMachineOp (Z := Unit) mop σ).2 ↔ (mop σ.machineState).2 := by
  unfold doMachineOp
  simp only [Bind.bind, NonDet.bind, NonDet.gets, NonDet.selectF, NonDet.modify, NonDet.pure,
    Pure.pure, Set.mem_singleton_iff, Prod.mk.injEq, exists_eq_left, false_or, or_false]
  constructor
  · rintro (h | ⟨⟨_, _⟩, _, h⟩)
    · exact h
    · exact False.elim h
  · intro h; exact Or.inl h

private theorem doMachineOp_bindA {m1 m2 : MachineMonad Unit} (σ : State Unit) :
    (do doMachineOp (Z := Unit) m1; doMachineOp (Z := Unit) m2) σ =
      doMachineOp (Z := Unit) (do m1; m2) σ := by
  ext x
  · rcases x with ⟨⟨⟩, τ⟩
    rw [doMachineOp_mem_iffA]
    simp only [Bind.bind, NonDet.bind, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨⟨⟩, s1⟩, h1, h2⟩
      obtain ⟨ms1, hm1, rfl⟩ := doMachineOp_mem_iffA.1 h1
      obtain ⟨ms2, hm2, rfl⟩ := doMachineOp_mem_iffA.1 h2
      exact ⟨ms2, ⟨((), ms1), hm1, hm2⟩, rfl⟩
    · rintro ⟨ms2, ⟨⟨⟨⟩, ms1⟩, hm1, hm2⟩, rfl⟩
      exact ⟨((), { σ with machineState := ms1 }),
        doMachineOp_mem_iffA.2 ⟨ms1, hm1, rfl⟩,
        doMachineOp_mem_iffA.2 ⟨ms2, hm2, rfl⟩⟩
  · rw [doMachineOp_fail_iffA]
    simp only [Bind.bind, NonDet.bind]
    rw [doMachineOp_fail_iffA]
    constructor
    · rintro (h | ⟨⟨⟨⟩, s1⟩, h1, h2⟩)
      · exact Or.inl h
      · obtain ⟨ms1, hm1, rfl⟩ := doMachineOp_mem_iffA.1 h1
        exact Or.inr ⟨((), ms1), hm1, doMachineOp_fail_iffA.1 h2⟩
    · rintro (h | ⟨⟨⟨⟩, ms1⟩, hm1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨((), { σ with machineState := ms1 }),
          doMachineOp_mem_iffA.2 ⟨ms1, hm1, rfl⟩, doMachineOp_fail_iffA.2 h2⟩

private theorem nd_bind_pure_leftA {σ α β : Type} (x : α) (f : α → NonDet σ β) (s : σ) :
    ((pure x : NonDet σ α) >>= f) s = f x s := by
  simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]

private theorem nd_bind_assocA {σ α β γ : Type} (m : NonDet σ α) (f : α → NonDet σ β)
    (g : β → NonDet σ γ) (s : σ) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  ext
  · simp only [Bind.bind, NonDet.bind, Set.mem_iUnion]; constructor
    · rintro ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, hm, hf⟩, hg⟩; exact ⟨(a, s1), hm, ⟨(b, s2), hf, hg⟩⟩
    · rintro ⟨⟨a, s1⟩, hm, ⟨⟨b, s2⟩, hf, hg⟩⟩; exact ⟨(b, s2), ⟨(a, s1), hm, hf⟩, hg⟩
  · simp only [Bind.bind, NonDet.bind, Set.mem_iUnion]; constructor
    · rintro ((h | ⟨⟨a, s1⟩, hm, hf⟩) | ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, hm, hf⟩, hg⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(a, s1), hm, Or.inl hf⟩
      · exact Or.inr ⟨(a, s1), hm, Or.inr ⟨(b, s2), hf, hg⟩⟩
    · rintro (h | ⟨⟨a, s1⟩, hm, (hf | ⟨⟨b, s2⟩, hf, hg⟩)⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨(a, s1), hm, hf⟩)
      · exact Or.inr ⟨(b, s2), ⟨(a, s1), hm, hf⟩, hg⟩

private theorem nd_bind_assoc_funA {σ α β γ : Type} (m : NonDet σ α) (f : α → NonDet σ β)
    (g : β → NonDet σ γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) :=
  funext (nd_bind_assocA m f g)

private theorem nd_bind_congr_rightA {σ α β : Type} (m : NonDet σ α) (f g : α → NonDet σ β)
    (h : ∀ a s, f a s = g a s) (s : σ) : (m >>= f) s = (m >>= g) s := by
  have hfg : f = g := funext fun a => funext fun s' => h a s'
  rw [hfg]

private theorem doMachineOp_bind_contA {m1 m2 : MachineMonad Unit} (k : Unit → SMonad Unit Unit)
    (s : State Unit) :
    (doMachineOp (Z := Unit) m1 >>= fun _ => doMachineOp (Z := Unit) m2 >>= k) s =
      (doMachineOp (Z := Unit) (m1 >>= fun _ => m2) >>= k) s := by
  rw [← nd_bind_assocA]
  have h : (doMachineOp (Z := Unit) m1 >>= fun _ => doMachineOp (Z := Unit) m2) s =
      doMachineOp (Z := Unit) (m1 >>= fun _ => m2) s := doMachineOp_bindA s
  change NonDet.bind (doMachineOp (Z := Unit) m1 >>= fun _ => doMachineOp (Z := Unit) m2) k s =
    NonDet.bind (doMachineOp (Z := Unit) (m1 >>= fun _ => m2)) k s
  dsimp only [NonDet.bind]
  rw [h]

theorem vcpuDisable_none_eqA (σ : State Unit) :
    vcpuDisable (Z := Unit) none σ = doMachineOp (Z := Unit) vcpuDisableNoneMopA σ := by
  unfold vcpuDisable disableVirtTimer vcpuDisableNoneMopA
  dsimp only
  have hpure : ∀ (k : Unit → SMonad Unit Unit) (s : State Unit),
      (NonDet.pure () >>= k) s = k () s := fun k s => by simp [Bind.bind, NonDet.bind, NonDet.pure]
  rw [nd_bind_congr_rightA _ _ (fun _ =>
    doMachineOp (Z := Unit) (do setGicVcpuCtrlHcr 0; dsb; setSCTLR sctlrDefault; writeTCR tcrEL1Native; setHCR hcrNative; isb; enableFpuEL01) >>= fun _ =>
    doMachineOp (Z := Unit) (do writeVCPUHardwareReg .vcpuRegCNTV_CTL 0; checkExportArchTimer) >>= fun _ =>
    doMachineOp (Z := Unit) (maskInterrupt true irqVTimerEvent))]
  · rw [doMachineOp_bind_contA, doMachineOp_bind_contA, doMachineOp_bindA]
    congr 1; simp only [nd_bind_assoc_funA]
  · intro _ s
    refine nd_bind_congr_rightA _ _ _ (fun _ s1 => ?_) s
    rw [nd_bind_assocA, doMachineOp_bind_contA]

/-- TCB after `dissociateVcpuTcb` (clears `tcbVcpu` and sanitises `.spsrEl1`). -/
def dissocTcbObjA (x : Tcb) : Tcb :=
  { x with tcbArch := { x.tcbArch with
      tcbVcpu := none,
      tcbContext := { x.tcbArch.tcbContext with
        userRegs := Function.update x.tcbArch.tcbContext.userRegs .spsrEl1
          (sanitiseRegister false .spsrEl1 (x.tcbArch.tcbContext.userRegs .spsrEl1)) } } }

/-- Exact state after `dissociateVcpuTcb v t` given post-disable machine state `ms'`. -/
def dissocStateA (v t : ObjRef) (x : Tcb) (xv : Vcpu) (σ : State Unit) (ms' : MachineState) : State Unit :=
  { σ with
    kheap := Function.update (Function.update σ.kheap t (some (.tcb (dissocTcbObjA x))))
      v (some (.archObj (.vcpu { xv with vcpuTcb := none })))
    archState := if ∃ a, σ.archState.armCurrentVcpu = some (v, a)
      then { σ.archState with armCurrentVcpu := none } else σ.archState
    machineState := ms' }

/-- Exact machine-state step of `dissociateVcpuTcb v t`: `vcpuDisableNoneMopA` iff
`σ.archState.armCurrentVcpu = some (v, true)`, otherwise identity. -/
def dissocMopA (v : ObjRef) (σ : State Unit) : MachineMonad Unit :=
  if σ.archState.armCurrentVcpu = some (v, true) then vcpuDisableNoneMopA else pure ()

theorem dissocMopA_comm (v : ObjRef) (σ : State Unit) : MopCommUmA (dissocMopA v σ) := by
  unfold dissocMopA
  split
  · exact vcpuDisableNoneMopA_comm
  · exact mopCommUmA_pure

/-- Exact membership characterization of `dissociateVcpuTcb v t` (all `armCurrentVcpu` branches). -/
theorem dissociateVcpuTcb_mem_iffA {σ σ1 : State Unit} {v t : ObjRef} {xt : Tcb} {xv : Vcpu}
    (hkt : σ.kheap t = some (.tcb xt)) (hkv : σ.kheap v = some (.archObj (.vcpu xv)))
    (htv : xt.tcbArch.tcbVcpu = some v) (hvt : xv.vcpuTcb = some t) :
    ((), σ1) ∈ (dissociateVcpuTcb (Z := Unit) v t σ).1 ↔
      ∃ ms', ((), ms') ∈ (dissocMopA v σ σ.machineState).1 ∧
        σ1 = dissocStateA v t xt xv σ ms' := by
  have hne : v ≠ t := fun e => by rw [e, hkt] at hkv; cases hkv
  have hatg : archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(some v, σ)}, False) := by
    rw [archThreadGet_eqA _ hkt, htv]
  have hgv : getVcpu (Z := Unit) v σ = ({(xv, σ)}, False) := getVcpu_eqA hkv
  have hpref : ∀ (k : Vcpu → Option (ObjRef × Bool) → SMonad Unit Unit),
      (do let tVcpu ← archThreadGet ArchTcb.tcbVcpu t
          let v0 ← getVcpu v
          NonDet.assert (tVcpu = some v ∧ v0.vcpuTcb = some t)
          let curV ← NonDet.gets fun s : State Unit => s.archState.armCurrentVcpu
          k v0 curV) σ = k xv σ.archState.armCurrentVcpu σ := by
    intro k
    change (NonDet.bind (archThreadGet ArchTcb.tcbVcpu t) _) σ = _
    rw [nd_bind_oneV hatg]
    change (NonDet.bind (getVcpu v) _) σ = _
    rw [nd_bind_oneV hgv]
    have hass : (NonDet.assert (some v = some v ∧ xv.vcpuTcb = some t) : SMonad Unit Unit) σ = ({((), σ)}, False) := by
      simp [NonDet.assert, hvt]
    change (NonDet.bind (NonDet.assert _) _) σ = _
    rw [nd_bind_oneV hass]
    exact nd_bind_getsV _ _ σ
  let khFinal : KHeap := Function.update (Function.update σ.kheap t (some (.tcb (dissocTcbObjA xt))))
    v (some (.archObj (.vcpu { xv with vcpuTcb := none })))
  have hsuff : ∀ (τ : State Unit),
      τ.kheap = σ.kheap →
      (do archThreadSet (Z := Unit) (fun x => { x with tcbVcpu := none }) t
          setVcpu v { xv with vcpuTcb := none }
          asUser t do
            let sr ← getRegister .spsrEl1
            setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr)) τ =
      ({((), { τ with kheap := khFinal })}, False) := by
    intro τ hkh
    have hkt' : τ.kheap t = some (.tcb xt) := hkh.symm ▸ hkt
    let xt1 : Tcb := { xt with tcbArch := { xt.tcbArch with tcbVcpu := none } }
    let τ1 : State Unit := { τ with kheap := Function.update τ.kheap t (some (.tcb xt1)) }
    have h1 : archThreadSet (Z := Unit) (fun x => { x with tcbVcpu := none }) t τ = ({((), τ1)}, False) :=
      archThreadSet_eqA _ hkt'
    have hkv1 : τ1.kheap v = some (.archObj (.vcpu xv)) := by
      dsimp only [τ1]; rw [Function.update_of_ne hne, hkh]; exact hkv
    let τ2 : State Unit := { τ1 with kheap := Function.update τ1.kheap v (some (.archObj (.vcpu { xv with vcpuTcb := none }))) }
    have h2 : setVcpu (Z := Unit) v { xv with vcpuTcb := none } τ1 = ({((), τ2)}, False) :=
      setVcpu_eqA hkv1
    have hkt2 : τ2.kheap t = some (.tcb xt1) := by
      dsimp only [τ2, τ1]; rw [Function.update_of_ne hne.symm, Function.update_self]
    have h3 : asUser (Z := Unit) t (do
        let sr ← getRegister .spsrEl1
        setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr)) τ2 =
        ({((), ({ τ2 with kheap := Function.update τ2.kheap t (some (.tcb (dissocTcbObjA xt))) } : State Unit))}, False) := by
      have hf : (do let sr ← getRegister .spsrEl1; setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr))
          (archTcbContextGet xt1.tcbArch) =
          ({((), ⟨(archTcbContextGet xt1.tcbArch).userFpuState,
            Function.update (archTcbContextGet xt1.tcbArch).userRegs .spsrEl1
              (sanitiseRegister false .spsrEl1 ((archTcbContextGet xt1.tcbArch).userRegs .spsrEl1))⟩)}, False) := by
        unfold getRegister setRegister
        rw [nd_bind_getsV]; rfl
      rw [asUser_det_eqV hkt2 hf]; rfl
    change (NonDet.bind (archThreadSet _ t) _) τ = _
    rw [nd_bind_oneV h1]
    change (NonDet.bind (setVcpu v _) _) τ1 = _
    rw [nd_bind_oneV h2, h3]
    have hst : ({ τ2 with kheap := Function.update τ2.kheap t (some (.tcb (dissocTcbObjA xt))) } : State Unit) =
        { τ with kheap := khFinal } := by
      have hkh2 : Function.update τ2.kheap t (some (.tcb (dissocTcbObjA xt))) = khFinal := by
        funext p
        dsimp only [τ2, τ1, khFinal]
        by_cases hpv : p = v
        · subst hpv; simp [Function.update, hne]
        · by_cases hpt : p = t
          · subst hpt; simp [Function.update, hne.symm]
          · simp [Function.update, hpv, hpt, hkh]
      cases τ with | mk abs e =>
      cases abs
      dsimp only [τ2, τ1] at hkh2 ⊢
      congr 1; congr 1
    rw [hst]
  unfold dissociateVcpuTcb
  have hmain := hpref (fun v0 curV => do
    NonDet.when (∃ a, curV = some (v, a)) vcpuInvalidateActive
    archThreadSet (fun x => { x with tcbVcpu := none }) t
    setVcpu v { v0 with vcpuTcb := none }
    asUser t do
      let sr ← getRegister .spsrEl1
      setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr))
  rw [hmain]
  unfold dissocMopA dissocStateA
  by_cases hcur : ∃ a, σ.archState.armCurrentVcpu = some (v, a)
  · rcases hcur with ⟨act, hact⟩
    have hex : ∃ a, σ.archState.armCurrentVcpu = some (v, a) := ⟨act, hact⟩
    rw [NonDet.when, if_pos hex, if_pos hex]
    cases act with
    | false =>
      have hntrue : ¬ (σ.archState.armCurrentVcpu = some (v, true)) := by rw [hact]; intro h; cases h
      rw [ite_eq_right hntrue]
      have hinv : vcpuInvalidateActive (Z := Unit) σ =
          ({((), ({ σ with archState := { σ.archState with armCurrentVcpu := none } } : State Unit))}, False) := by
        unfold vcpuInvalidateActive
        rw [nd_bind_getsV, hact]; rfl
      change ((), σ1) ∈ (NonDet.bind _ _ σ).1 ↔ _
      rw [nd_bind_oneV hinv, hsuff { σ with archState := { σ.archState with armCurrentVcpu := none } } rfl]
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and, Pure.pure, NonDet.pure, khFinal]
      constructor
      · intro h; exact ⟨σ.machineState, rfl, h⟩
      · rintro ⟨ms', rfl, rfl⟩; rfl
    | true =>
      rw [if_pos hact]
      have hinv_mem : ∀ τ, ((), τ) ∈ (vcpuInvalidateActive (Z := Unit) σ).1 ↔
          ∃ ms', ((), ms') ∈ (vcpuDisableNoneMopA σ.machineState).1 ∧
            τ = { σ with archState := { σ.archState with armCurrentVcpu := none }, machineState := ms' } := by
        intro τ
        unfold vcpuInvalidateActive
        rw [nd_bind_getsV, hact]; dsimp only
        rw [nd_bind_mem_iffA]
        constructor
        · rintro ⟨⟨⟩, s1, h1, h2⟩
          rw [vcpuDisable_none_eqA, doMachineOp_mem_iffA] at h1
          obtain ⟨ms', hm, rfl⟩ := h1
          rw [nd_modify_mem_iffA] at h2
          exact ⟨ms', hm, h2⟩
        · rintro ⟨ms', hm, rfl⟩
          refine ⟨(), { σ with machineState := ms' }, ?_, nd_modify_mem_iffA.2 rfl⟩
          rw [vcpuDisable_none_eqA, doMachineOp_mem_iffA]
          exact ⟨ms', hm, rfl⟩
      rw [nd_bind_mem_iffA]
      constructor
      · rintro ⟨⟨⟩, τ, hτ, h2⟩
        obtain ⟨ms', hm, rfl⟩ := (hinv_mem τ).1 hτ
        rw [hsuff { σ with archState := { σ.archState with armCurrentVcpu := none }, machineState := ms' } rfl] at h2
        exact ⟨ms', hm, (Prod.mk.inj (Set.mem_singleton_iff.1 h2)).2⟩
      · rintro ⟨ms', hm, rfl⟩
        refine ⟨(), { σ with archState := { σ.archState with armCurrentVcpu := none }, machineState := ms' },
          (hinv_mem _).2 ⟨ms', hm, rfl⟩, ?_⟩
        rw [hsuff { σ with archState := { σ.archState with armCurrentVcpu := none }, machineState := ms' } rfl]
        exact Set.mem_singleton _
  · rw [NonDet.when, if_neg hcur, if_neg hcur, if_neg (fun h => hcur ⟨true, h⟩)]
    change ((), σ1) ∈ (NonDet.bind (NonDet.pure ()) _ σ).1 ↔ _
    rw [nd_bind_oneV (m := NonDet.pure ()) rfl, hsuff _ rfl]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and, Pure.pure, NonDet.pure, khFinal]
    constructor
    · intro h; exact ⟨σ.machineState, rfl, h⟩
    · rintro ⟨ms', rfl, rfl⟩; rfl

/-! ## Section 2: `DissocRelA`, `DissocCommA`, and `fl4Dissociate_comm_tcbFinA` -/

/-- Exact state relation established by `dissociateVcpuTcb v t` and preserved across
every step of `unbindNotification t >> unbindFromSc t >> suspend t`. -/
structure DissocRelA (v t : ObjRef) (σ0 σ1 : State Unit) : Prop where
  ne_vt : v ≠ t
  kheap_ne : ∀ p, p ≠ v → p ≠ t → σ1.kheap p = σ0.kheap p
  kheap_t : ∃ xt, σ0.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v ∧
    σ1.kheap t = some (.tcb (dissocTcbObjA xt))
  kheap_v : ∃ xv, σ0.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t ∧
    σ1.kheap v = some (.archObj (.vcpu { xv with vcpuTcb := none }))
  cdt : σ1.cdt = σ0.cdt
  isOriginalCap : σ1.isOriginalCap = σ0.isOriginalCap
  curThread : σ1.curThread = σ0.curThread
  idleThread : σ1.idleThread = σ0.idleThread
  consumedTime : σ1.consumedTime = σ0.consumedTime
  curTime : σ1.curTime = σ0.curTime
  curSc : σ1.curSc = σ0.curSc
  reprogramTimer : σ1.reprogramTimer = σ0.reprogramTimer
  schedulerAction : σ1.schedulerAction = σ0.schedulerAction
  domainList : σ1.domainList = σ0.domainList
  domainIndex : σ1.domainIndex = σ0.domainIndex
  domainStartIndex : σ1.domainStartIndex = σ0.domainStartIndex
  curDomain : σ1.curDomain = σ0.curDomain
  domainTime : σ1.domainTime = σ0.domainTime
  readyQueues : σ1.readyQueues = σ0.readyQueues
  releaseQueue : σ1.releaseQueue = σ0.releaseQueue
  interruptIrqNode : σ1.interruptIrqNode = σ0.interruptIrqNode
  interruptStates : σ1.interruptStates = σ0.interruptStates
  arch_eq : σ1.archState =
    if ∃ a, σ0.archState.armCurrentVcpu = some (v, a)
    then { σ0.archState with armCurrentVcpu := none } else σ0.archState
  machine_mop : ((), σ1.machineState) ∈ (dissocMopA v σ0 σ0.machineState).1
  exst : σ1.exst = σ0.exst

private theorem dissocRelA_msKeep {v t : ObjRef} {σ0 σ1 : State Unit} (h : DissocRelA v t σ0 σ1) :
    MsKeepUmTimeA σ0.machineState σ1.machineState :=
  ((dissocMopA_comm v σ0).ok σ0.machineState).2.2 ((), σ1.machineState) h.machine_mop

private theorem dissocRelA_of_mem {v t : ObjRef} {σ0 σ1 : State Unit} {xt : Tcb} {xv : Vcpu}
    (hkt : σ0.kheap t = some (.tcb xt)) (hkv : σ0.kheap v = some (.archObj (.vcpu xv)))
    (htv : xt.tcbArch.tcbVcpu = some v) (hvt : xv.vcpuTcb = some t)
    (hm : ((), σ1) ∈ (dissociateVcpuTcb (Z := Unit) v t σ0).1) :
    DissocRelA v t σ0 σ1 := by
  have hne : v ≠ t := fun e => by rw [e, hkt] at hkv; cases hkv
  obtain ⟨ms', hmop, rfl⟩ := (dissociateVcpuTcb_mem_iffA hkt hkv htv hvt).1 hm
  refine ⟨hne, ?_, ⟨xt, hkt, htv, ?_⟩, ⟨xv, hkv, hvt, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmop, rfl⟩
  · intro p hpv hpt; simp [dissocStateA, Function.update, hpv, hpt]
  · simp [dissocStateA, Function.update, hne.symm]
  · simp [dissocStateA, Function.update]

private theorem dissocRelA_to_mem {v t : ObjRef} {σ0 σ1 : State Unit} (h : DissocRelA v t σ0 σ1) :
    ((), σ1) ∈ (dissociateVcpuTcb (Z := Unit) v t σ0).1 := by
  obtain ⟨xt, hkt, htv, hkt1⟩ := h.kheap_t
  obtain ⟨xv, hkv, hvt, hkv1⟩ := h.kheap_v
  rw [dissociateVcpuTcb_mem_iffA hkt hkv htv hvt]
  refine ⟨σ1.machineState, h.machine_mop, ?_⟩
  have hkh : σ1.kheap = (dissocStateA v t xt xv σ0 σ1.machineState).kheap := by
    funext p
    by_cases hpv : p = v
    · subst hpv; simp [dissocStateA, Function.update, hkv1]
    · by_cases hpt : p = t
      · subst hpt; simp [dissocStateA, Function.update, h.ne_vt.symm, hkt1]
      · simp [dissocStateA, Function.update, hpv, hpt, h.kheap_ne p hpv hpt]
  cases σ0 with | mk abs0 e0 =>
  cases abs0
  cases σ1 with | mk abs1 e1 =>
  cases abs1
  simp only [dissocStateA] at hkh ⊢
  rcases h with ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, _, h20⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  subst hkh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  rfl

/-- Commutation predicate: any step of `m` from a dissociated state `σ1` can be matched
from the pre-dissociation state `σ0`, preserving `DissocRelA v t`. -/
def DissocCommA (v t : ObjRef) {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ0 σ1 a σ1', DissocRelA v t σ0 σ1 → (a, σ1') ∈ (m σ1).1 →
    ∃ σ0', (a, σ0') ∈ (m σ0).1 ∧ DissocRelA v t σ0' σ1'

private theorem dissocCommA_pure {v t : ObjRef} {α : Type} (x : α) :
    DissocCommA v t (pure x : SMonad Unit α) := by
  intro σ0 σ1 a σ1' hrel hm
  rcases Prod.mk.inj (Set.mem_singleton_iff.1 hm) with ⟨rfl, rfl⟩
  exact ⟨σ0, Set.mem_singleton _, hrel⟩

private theorem dissocCommA_bind {v t : ObjRef} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : DissocCommA v t m) (hf : ∀ a, DissocCommA v t (f a)) :
    DissocCommA v t (m >>= f) := by
  intro σ0 σ1 b σ1' hrel h
  simp only [Bind.bind, NonDet.bind, Set.mem_iUnion] at h ⊢
  rcases h with ⟨⟨a, σ1m⟩, h1, h2⟩
  obtain ⟨σ0m, h01, hrelm⟩ := hm σ0 σ1 a σ1m hrel h1
  obtain ⟨σ0', h02, hrel'⟩ := hf a σ0m σ1m b σ1' hrelm h2
  exact ⟨σ0', ⟨(a, σ0m), h01, h02⟩, hrel'⟩

private theorem dissocCommA_when {v t : ObjRef} (c : Prop) [Decidable c] {m : SMonad Unit Unit}
    (hm : DissocCommA v t m) : DissocCommA v t (NonDet.when c m) := by
  unfold NonDet.when; split
  · exact hm
  · exact dissocCommA_pure ()

private theorem dissocCommA_maybeM {v t : ObjRef} {α : Type} {f : α → SMonad Unit Unit}
    (hf : ∀ a, DissocCommA v t (f a)) (o : Option α) :
    DissocCommA v t (NonDet.maybeM f o) := by
  cases o with
  | none => exact dissocCommA_pure ()
  | some a => exact hf a

private theorem dissocCommA_assert {v t : ObjRef} (p : Prop) :
    DissocCommA v t (NonDet.assert p : SMonad Unit Unit) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold NonDet.assert at hm ⊢
  rcases hm with ⟨hp, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact ⟨σ0, ⟨hp, rfl⟩, hrel⟩

private theorem dissocCommA_assertOpt {v t : ObjRef} {α : Type} (o : Option α) :
    DissocCommA v t (NonDet.assertOpt o : SMonad Unit α) := by
  cases o with
  | none => intro _ _ _ _ _ hm; exact False.elim hm
  | some a => exact dissocCommA_pure a

private theorem getsThe_mem_iffA {σ α : Type} (f : σ → Option α) (s s' : σ) (a : α) :
    (a, s') ∈ (NonDet.getsThe f s).1 ↔ f s = some a ∧ s' = s := by
  unfold NonDet.getsThe NonDet.assertOpt
  cases h : f s with
  | none => simp [NonDet.fail]
  | some x => simp [NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq, eq_comm]

private theorem getObject_mem_iffA (p : ObjRef) (σ σ' : State Unit) (o : KernelObject) :
    (o, σ') ∈ (getObject (Z := Unit) p σ).1 ↔ σ.kheap p = some o ∧ σ' = σ := by
  unfold getObject readObject
  exact getsThe_mem_iffA _ _ _ _

private theorem dissocCommA_gets {v t : ObjRef} {α : Type} (f : State Unit → α)
    (hf : ∀ σ0 σ1, DissocRelA v t σ0 σ1 → f σ1 = f σ0) :
    DissocCommA v t (NonDet.gets f) := by
  intro σ0 σ1 a σ1' hrel hm
  rcases Prod.mk.inj (Set.mem_singleton_iff.1 hm) with ⟨rfl, rfl⟩
  rw [hf σ0 σ1' hrel]
  exact ⟨σ0, Set.mem_singleton _, hrel⟩

private theorem dissocCommA_getsThe {v t : ObjRef} {α : Type} (f : State Unit → Option α)
    (hf : ∀ σ0 σ1, DissocRelA v t σ0 σ1 → f σ1 = f σ0) :
    DissocCommA v t (NonDet.getsThe f) := by
  intro σ0 σ1 a σ1' hrel hm
  obtain ⟨hfa, rfl⟩ := (getsThe_mem_iffA f σ1 σ1' a).1 hm
  rw [hf σ0 σ1' hrel] at hfa
  exact ⟨σ0, (getsThe_mem_iffA f σ0 σ0 a).2 ⟨hfa, rfl⟩, hrel⟩

private theorem dissocCommA_liftM {v t : ObjRef} {α β : Type} (f : α → β) {m : SMonad Unit α}
    (hm : DissocCommA v t m) : DissocCommA v t (NonDet.liftM f m) :=
  dissocCommA_bind hm fun a => dissocCommA_pure (f a)

private theorem dissocCommA_modify_sched {v t : ObjRef} (f : State Unit → State Unit)
    (hpres : ∀ σ0 σ1, DissocRelA v t σ0 σ1 → DissocRelA v t (f σ0) (f σ1)) :
    DissocCommA v t (NonDet.modify f) := by
  intro σ0 σ1 a σ1' hrel hm
  rcases Prod.mk.inj (Set.mem_singleton_iff.1 hm) with ⟨rfl, rfl⟩
  exact ⟨f σ0, Set.mem_singleton _, hpres σ0 σ1 hrel⟩

private theorem dissocCommA_threadGet {v t : ObjRef} {α : Type} (f : Tcb → α)
    (hf : ∀ x, f (dissocTcbObjA x) = f x) (p : ObjRef) :
    DissocCommA v t (threadGet (Z := Unit) f p) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold threadGet at hm ⊢
  simp only [nd_bind_mem_iffA, getsThe_mem_iffA, nd_pure_mem_iffA] at hm ⊢
  rcases hm with ⟨xt1, s1, ⟨hgt1, rfl⟩, rfl, rfl⟩
  have hkt1 : σ1'.kheap p = some (.tcb xt1) := by
    unfold getTcb readObject at hgt1; cases hk : σ1'.kheap p with
    | none => rw [hk] at hgt1; cases hgt1
    | some obj => rw [hk] at hgt1; cases obj <;> cases hgt1; rfl
  by_cases hpv : p = v
  · subst hpv; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hkt1; cases hkt1
  · by_cases hpt : p = t
    · subst hpt; obtain ⟨xt0, hkt0, _, hkt1'⟩ := hrel.kheap_t; rw [hkt1'] at hkt1; cases hkt1
      exact ⟨σ0, ⟨xt0, σ0, ⟨by unfold getTcb readObject; rw [hkt0], rfl⟩, hf xt0, rfl⟩, hrel⟩
    · have hkt0 : σ0.kheap p = some (.tcb xt1) := by rw [← hrel.kheap_ne p hpv hpt, hkt1]
      exact ⟨σ0, ⟨xt1, σ0, ⟨by unfold getTcb readObject; rw [hkt0], rfl⟩, rfl, rfl⟩, hrel⟩

private theorem dissocCommA_threadSet {v t : ObjRef} (f : Tcb → Tcb)
    (hcomm : ∀ x, f (dissocTcbObjA x) = dissocTcbObjA (f x))
    (hvcpu : ∀ x, (f x).tcbArch.tcbVcpu = x.tcbArch.tcbVcpu) (p : ObjRef) :
    DissocCommA v t (threadSet (Z := Unit) f p) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold threadSet setObject at hm ⊢
  simp only [nd_bind_mem_iffA, getsThe_mem_iffA, getObject_mem_iffA, nd_assert_mem_iffA,
    nd_get_mem_iffA, nd_put_mem_iffA] at hm ⊢
  rcases hm with ⟨xt1, s1, ⟨hgt1, rfl⟩, obj1, s2, ⟨hko1, rfl⟩, ⟨⟩, s3, ⟨hbits, rfl⟩, s4, s5, ⟨rfl, rfl⟩, rfl⟩
  have hkt1 : s5.kheap p = some (.tcb xt1) := by
    unfold getTcb readObject at hgt1; cases hk : s5.kheap p with
    | none => rw [hk] at hgt1; cases hgt1
    | some obj => rw [hk] at hgt1; cases obj <;> cases hgt1; rfl
  rw [hkt1] at hko1; cases hko1
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hkt1; cases hkt1
  by_cases hpt : p = t
  · subst hpt
    obtain ⟨xt0, hkt0, htv0, hkt1'⟩ := hrel.kheap_t
    rw [hkt1'] at hkt1; cases hkt1
    have hbits0 : aType (.tcb xt0) = aType (.tcb (f xt0)) := rfl
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb (f xt0))) }, ?_, ?_⟩
    · exact ⟨xt0, σ0, ⟨by unfold getTcb readObject; rw [hkt0], rfl⟩,
        .tcb xt0, σ0, ⟨hkt0, rfl⟩, (), σ0, ⟨hbits0, rfl⟩, σ0, σ0, ⟨rfl, rfl⟩, rfl⟩
    · refine { hrel with
        kheap_ne := fun q hqv hqt => by
          dsimp only; simp only [Function.update_of_ne hqt]; exact hrel.kheap_ne q hqv hqt
        kheap_t := ⟨f xt0, by dsimp only; exact Function.update_self _ _ _, (hvcpu xt0).trans htv0, by
          dsimp only; rw [Function.update_self, hcomm]⟩
        kheap_v := by
          obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
          exact ⟨xv, by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv0, hvt0,
            by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv1⟩ }
  · have hkt0 : σ0.kheap p = some (.tcb xt1) := by rw [← hrel.kheap_ne p hpv hpt, hkt1]
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb (f xt1))) }, ?_, ?_⟩
    · exact ⟨xt1, σ0, ⟨by unfold getTcb readObject; rw [hkt0], rfl⟩,
        .tcb xt1, σ0, ⟨hkt0, rfl⟩, (), σ0, ⟨hbits, rfl⟩, σ0, σ0, ⟨rfl, rfl⟩, rfl⟩
    · refine { hrel with
        kheap_ne := fun q hqv hqt => by
          dsimp only
          by_cases hqp : q = p
          · subst hqp; simp [Function.update]
          · simp only [Function.update_of_ne hqp]; exact hrel.kheap_ne q hqv hqt
        kheap_t := by
          obtain ⟨xt0, hkt0', htv0, hkt1'⟩ := hrel.kheap_t
          exact ⟨xt0, by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt0', htv0,
            by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt1'⟩
        kheap_v := by
          obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
          exact ⟨xv, by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv0, hvt0,
            by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv1⟩ }

private theorem dissocCommA_setObject_ne {v t : ObjRef} {p : ObjRef} (hpv : p ≠ v) (hpt : p ≠ t)
    (obj : KernelObject) :
    DissocCommA v t (setObject (Z := Unit) p obj) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold setObject at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA, nd_assert_mem_iffA,
    nd_get_mem_iffA, nd_put_mem_iffA] at hm ⊢
  rcases hm with ⟨oldObj, s1, ⟨hk1, rfl⟩, ⟨⟩, s2, ⟨hbits, rfl⟩, s3, s4, ⟨rfl, rfl⟩, rfl⟩
  have hk0 : σ0.kheap p = some oldObj := by rw [← hrel.kheap_ne p hpv hpt, hk1]
  refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some obj) }, ?_, ?_⟩
  · exact ⟨oldObj, σ0, ⟨hk0, rfl⟩, (), σ0, ⟨hbits, rfl⟩, σ0, σ0, ⟨rfl, rfl⟩, rfl⟩
  · refine { hrel with
      kheap_ne := fun q hqv hqt => by
        dsimp only
        by_cases hqp : q = p
        · subst hqp; simp [Function.update]
        · simp only [Function.update_of_ne hqp]; exact hrel.kheap_ne q hqv hqt
      kheap_t := by
        obtain ⟨xt0, hkt0, htv0, hkt1⟩ := hrel.kheap_t
        exact ⟨xt0, by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt0, htv0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt1⟩
      kheap_v := by
        obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
        exact ⟨xv, by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv0, hvt0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv1⟩ }

/-- Generic helper for `getEndpoint` / `getNotification` / `getSchedContext` / `getReply`:
any `getObject p` followed by matching a non-TCB, non-VCPU constructor satisfies `DissocCommA`. -/
private theorem dissocCommA_getObjMatch {v t : ObjRef} {α : Type} (p : ObjRef)
    (ext : KernelObject → Option α)
    (hnt : ∀ x, ext (.tcb x) = none) (hnv : ∀ xv, ext (.archObj (.vcpu xv)) = none) :
    DissocCommA v t (do let o ← getObject (Z := Unit) p; NonDet.assertOpt (ext o)) := by
  intro σ0 σ1 a σ1' hrel hm
  simp only [nd_bind_mem_iffA, getObject_mem_iffA] at hm ⊢
  rcases hm with ⟨obj, s1, ⟨hk1, rfl⟩, h2⟩
  cases hext : ext obj with
  | none => rw [hext] at h2; exact False.elim h2
  | some val =>
    rw [hext] at h2
    rcases Prod.mk.inj (Set.mem_singleton_iff.1 h2) with ⟨rfl, rfl⟩
    have hpv : p ≠ v := fun e => by
      subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
      rw [hnv] at hext; cases hext
    have hpt : p ≠ t := fun e => by
      subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
      rw [hnt] at hext; cases hext
    have hk0 : σ0.kheap p = some obj := by rw [← hrel.kheap_ne p hpv hpt, hk1]
    exact ⟨σ0, ⟨obj, σ0, ⟨hk0, rfl⟩, by rw [hext]; exact Set.mem_singleton _⟩, hrel⟩

private theorem dissocCommA_setObjChecked {v t : ObjRef} (p : ObjRef) (obj : KernelObject)
    (check : KernelObject → Prop)
    (hnt : ∀ x, ¬ check (.tcb x)) (hnv : ∀ xv, ¬ check (.archObj (.vcpu xv)))
    (m : SMonad Unit Unit)
    (hm_eq : ∀ σ, m σ = (do let o ← getObject (Z := Unit) p; NonDet.assert (check o); setObject p obj) σ) :
    DissocCommA v t m := by
  intro σ0 σ1 a σ1' hrel hm
  rw [hm_eq] at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA, nd_assert_mem_iffA] at hm ⊢
  rcases hm with ⟨o, s1, ⟨hk1, rfl⟩, ⟨⟩, s2, ⟨hc, rfl⟩, hset⟩
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1; exact hnv _ hc
  have hpt : p ≠ t := fun e => by
    subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1; exact hnt _ hc
  obtain ⟨σ0', hset0, hrel'⟩ := dissocCommA_setObject_ne hpv hpt obj σ0 s2 a σ1' hrel hset
  have hk0 : σ0.kheap p = some o := by rw [← hrel.kheap_ne p hpv hpt, hk1]
  exact ⟨σ0', ⟨o, σ0, ⟨hk0, rfl⟩, (), σ0, ⟨hc, rfl⟩, hset0⟩, hrel'⟩

private theorem dissocCommA_asUser_setReg {v t : ObjRef} (p : ObjRef) (r : Register) (hr : r ≠ .spsrEl1) (w : Word) :
    DissocCommA v t (asUser (Z := Unit) p (setRegister r w)) := by
  intro σ0 σ1 a σ1' hrel hm
  have hkt1 : ∃ x1, σ1.kheap p = some (.tcb x1) := by
    unfold asUser at hm
    simp only [nd_bind_mem_iffA, getsThe_mem_iffA] at hm
    rcases hm with ⟨x1, _, ⟨hgt1, _⟩, _⟩
    unfold getTcb readObject at hgt1; cases hk : σ1.kheap p with
    | none => rw [hk] at hgt1; cases hgt1
    | some obj => rw [hk] at hgt1; cases obj <;> cases hgt1; exact ⟨_, rfl⟩
  rcases hkt1 with ⟨x1, hk1⟩
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
  have hset : ∀ (σ : State Unit) (x : Tcb), σ.kheap p = some (.tcb x) →
      asUser (Z := Unit) p (setRegister r w) σ =
        ({((), { σ with kheap := Function.update σ.kheap p (some (.tcb { x with tcbArch :=
          { x.tcbArch with tcbContext := { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs r w } } })) })}, False) :=
    fun σ x hkx => asUser_det_eqV hkx rfl
  rw [hset σ1 x1 hk1] at hm
  rcases Prod.mk.inj (Set.mem_singleton_iff.1 hm) with ⟨rfl, rfl⟩
  by_cases hpt : p = t
  · subst hpt; obtain ⟨xt, hkt0, htv0, hkt1'⟩ := hrel.kheap_t
    rw [hkt1'] at hk1; cases hk1
    rw [hset σ0 xt hkt0]
    let xt' : Tcb := { xt with tcbArch := { xt.tcbArch with tcbContext :=
      { xt.tcbArch.tcbContext with userRegs := Function.update xt.tcbArch.tcbContext.userRegs r w } } }
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb xt')) }, Set.mem_singleton _, ?_⟩
    refine { hrel with
      kheap_ne := fun q hqv hqt => by
        dsimp only; simp only [Function.update_of_ne hqt]; exact hrel.kheap_ne q hqv hqt
      kheap_t := ⟨xt', by dsimp only; exact Function.update_self _ _ _, htv0, by
        have hreg_eq : Function.update (dissocTcbObjA xt).tcbArch.tcbContext.userRegs r w =
            (dissocTcbObjA xt').tcbArch.tcbContext.userRegs := by
          funext reg
          by_cases hrr : reg = r
          · subst hrr; simp [dissocTcbObjA, xt', Function.update, hr]
          · by_cases hrs : reg = .spsrEl1
            · subst hrs; simp [dissocTcbObjA, xt', Function.update, hr.symm]
            · simp [dissocTcbObjA, xt', Function.update, hrr, hrs]
        dsimp only; rw [Function.update_self]
        dsimp only [dissocTcbObjA, xt'] at hreg_eq ⊢
        rw [hreg_eq]⟩
      kheap_v := by
        obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
        exact ⟨xv, by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv0, hvt0,
          by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv1⟩ }
  · have hk0 : σ0.kheap p = some (.tcb x1) := by rw [← hrel.kheap_ne p hpv hpt, hk1]
    rw [hset σ0 x1 hk0]
    let x' : Tcb := { x1 with tcbArch := { x1.tcbArch with tcbContext :=
      { x1.tcbArch.tcbContext with userRegs := Function.update x1.tcbArch.tcbContext.userRegs r w } } }
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb x')) }, Set.mem_singleton _, ?_⟩
    refine { hrel with
      kheap_ne := fun q hqv hqt => by
        dsimp only
        by_cases hqp : q = p
        · subst hqp; simp [Function.update, x']
        · simp only [Function.update_of_ne hqp]; exact hrel.kheap_ne q hqv hqt
      kheap_t := by
        obtain ⟨xt0, hkt0, htv0, hkt1'⟩ := hrel.kheap_t
        exact ⟨xt0, by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt0, htv0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt1'⟩
      kheap_v := by
        obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
        exact ⟨xv, by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv0, hvt0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv1⟩ }

private theorem dissocCommA_updateRestartPc {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (updateRestartPc (Z := Unit) p) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold updateRestartPc at hm ⊢
  have hkt1 : ∃ x1, σ1.kheap p = some (.tcb x1) := by
    unfold asUser at hm
    simp only [nd_bind_mem_iffA, getsThe_mem_iffA] at hm
    rcases hm with ⟨x1, _, ⟨hgt1, _⟩, _⟩
    unfold getTcb readObject at hgt1; cases hk : σ1.kheap p with
    | none => rw [hk] at hgt1; cases hgt1
    | some obj => rw [hk] at hgt1; cases obj <;> cases hgt1; exact ⟨_, rfl⟩
  rcases hkt1 with ⟨x1, hk1⟩
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
  have hupd : ∀ (σ : State Unit) (x : Tcb), σ.kheap p = some (.tcb x) →
      asUser (Z := Unit) p (NonDet.bind (getRegister nextInstructionRegister) (setRegister faultRegister)) σ =
        ({((), { σ with kheap := Function.update σ.kheap p (some (.tcb { x with tcbArch :=
          { x.tcbArch with tcbContext := { x.tcbArch.tcbContext with
            userRegs := Function.update x.tcbArch.tcbContext.userRegs faultRegister
              (x.tcbArch.tcbContext.userRegs nextInstructionRegister) } } })) })}, False) := fun σ x hkx => by
    refine asUser_det_eqV hkx ?_
    unfold getRegister setRegister
    change (NonDet.gets _ >>= _) _ = _
    rw [nd_bind_getsV]; rfl
  rw [hupd σ1 x1 hk1] at hm
  rcases Prod.mk.inj (Set.mem_singleton_iff.1 hm) with ⟨rfl, rfl⟩
  by_cases hpt : p = t
  · subst hpt; obtain ⟨xt, hkt0, htv0, hkt1'⟩ := hrel.kheap_t
    rw [hkt1'] at hk1; cases hk1
    rw [hupd σ0 xt hkt0]
    have hnr : nextInstructionRegister ≠ .spsrEl1 := by decide
    have hfr : faultRegister ≠ .spsrEl1 := by decide
    let ur' := Function.update xt.tcbArch.tcbContext.userRegs faultRegister
      (xt.tcbArch.tcbContext.userRegs nextInstructionRegister)
    let xt' : Tcb := { xt with tcbArch := { xt.tcbArch with tcbContext := { xt.tcbArch.tcbContext with userRegs := ur' } } }
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb xt')) }, Set.mem_singleton _, ?_⟩
    refine { hrel with
      kheap_ne := fun q hqv hqt => by
        dsimp only; simp only [Function.update_of_ne hqt]; exact hrel.kheap_ne q hqv hqt
      kheap_t := ⟨xt', by dsimp only; exact Function.update_self _ _ _, htv0, by
        have hreg_eq : Function.update (dissocTcbObjA xt).tcbArch.tcbContext.userRegs faultRegister
            ((dissocTcbObjA xt).tcbArch.tcbContext.userRegs nextInstructionRegister) =
            (dissocTcbObjA xt').tcbArch.tcbContext.userRegs := by
          funext reg
          by_cases hrr : reg = faultRegister
          · subst hrr; simp [dissocTcbObjA, xt', ur', Function.update, hnr, hfr]
          · by_cases hrs : reg = .spsrEl1
            · subst hrs; simp [dissocTcbObjA, xt', ur', Function.update, hfr.symm]
            · simp [dissocTcbObjA, xt', ur', Function.update, hrr, hrs]
        dsimp only; rw [Function.update_self]
        dsimp only [dissocTcbObjA, xt', ur'] at hreg_eq ⊢
        rw [hreg_eq]⟩
      kheap_v := by
        obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
        exact ⟨xv, by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv0, hvt0,
          by dsimp only; rw [Function.update_of_ne hrel.ne_vt]; exact hkv1⟩ }
  · have hk0 : σ0.kheap p = some (.tcb x1) := by rw [← hrel.kheap_ne p hpv hpt, hk1]
    rw [hupd σ0 x1 hk0]
    let ur' := Function.update x1.tcbArch.tcbContext.userRegs faultRegister
      (x1.tcbArch.tcbContext.userRegs nextInstructionRegister)
    let x' : Tcb := { x1 with tcbArch := { x1.tcbArch with tcbContext := { x1.tcbArch.tcbContext with userRegs := ur' } } }
    refine ⟨{ σ0 with kheap := Function.update σ0.kheap p (some (.tcb x')) }, Set.mem_singleton _, ?_⟩
    refine { hrel with
      kheap_ne := fun q hqv hqt => by
        dsimp only
        by_cases hqp : q = p
        · subst hqp; simp [Function.update, x', ur']
        · simp only [Function.update_of_ne hqp]; exact hrel.kheap_ne q hqv hqt
      kheap_t := by
        obtain ⟨xt0, hkt0, htv0, hkt1'⟩ := hrel.kheap_t
        exact ⟨xt0, by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt0, htv0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpt)]; exact hkt1'⟩
      kheap_v := by
        obtain ⟨xv, hkv0, hvt0, hkv1⟩ := hrel.kheap_v
        exact ⟨xv, by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv0, hvt0,
          by dsimp only; rw [Function.update_of_ne (Ne.symm hpv)]; exact hkv1⟩ }

private theorem dissocCommA_storeWord {v t : ObjRef} (ptr w : Word) :
    DissocCommA v t (doMachineOp (Z := Unit) (storeWord ptr w)) := by
  intro σ0 σ1 a σ1' hrel hm
  obtain ⟨ms1', hsw, rfl⟩ := doMachineOp_mem_iffA.1 hm
  unfold storeWord at hsw
  simp only [nd_bind_mem_iffA, nd_assert_mem_iffA, nd_modify_mem_iffA] at hsw
  rcases hsw with ⟨⟨⟩, s0, ⟨hal, rfl⟩, rfl⟩
  let um1 := (intUpto 0 7).foldl
    (fun m i => Function.update m (ptr + BitVec.ofInt 64 i)
      ((wordRsplit w : List Word8).getD (7 - i.toNat) 0))
    σ1.machineState.underlyingMemory
  have hum_eq : um1 = (intUpto 0 7).foldl
      (fun m i => Function.update m (ptr + BitVec.ofInt 64 i)
        ((wordRsplit w : List Word8).getD (7 - i.toNat) 0))
      σ0.machineState.underlyingMemory := by
    simp only [um1, (dissocRelA_msKeep hrel).1]
  refine ⟨{ σ0 with machineState := { σ0.machineState with underlyingMemory := um1 } }, ?_, ?_⟩
  · rw [doMachineOp_mem_iffA]
    refine ⟨{ σ0.machineState with underlyingMemory := um1 }, ?_, rfl⟩
    unfold storeWord
    simp only [nd_bind_mem_iffA, nd_assert_mem_iffA, nd_modify_mem_iffA]
    exact ⟨(), σ0.machineState, ⟨hal, rfl⟩, by simp [hum_eq]⟩
  · refine { hrel with machine_mop := ?_ }
    exact (dissocMopA_comm v σ0).comm σ0.machineState σ1.machineState um1 hrel.machine_mop

private theorem dissocCommA_storeWordOffs {v t : ObjRef} (ptr : ObjRef) (offs : Nat) (w : Word) :
    DissocCommA v t (storeWordOffs (Z := Unit) ptr offs w) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold storeWordOffs at hm ⊢
  simp only [nd_bind_mem_iffA, nd_get_mem_iffA, nd_assert_mem_iffA] at hm ⊢
  rcases hm with ⟨s0, s1, ⟨rfl, rfl⟩, ⟨⟩, s2, ⟨hiuf, rfl⟩, hsw⟩
  have hiuf0 : inUserFrame (ptr + BitVec.ofNat 64 (offs * wordSize)) σ0 := by
    unfold inUserFrame at hiuf ⊢
    rcases hiuf with ⟨sz, hk⟩; refine ⟨sz, ?_⟩
    have hpv : (ptr + BitVec.ofNat 64 (offs * wordSize)) &&& ~~~mask (pageBitsForSize sz) ≠ v := by
      intro e; rw [e] at hk; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v
      rw [hkv1] at hk; cases hk
    have hpt : (ptr + BitVec.ofNat 64 (offs * wordSize)) &&& ~~~mask (pageBitsForSize sz) ≠ t := by
      intro e; rw [e] at hk; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t
      rw [hkt1] at hk; cases hk
    rw [← hrel.kheap_ne _ hpv hpt]; exact hk
  obtain ⟨σ0', hsw0, hrel'⟩ := dissocCommA_storeWord (ptr + BitVec.ofNat 64 (offs * wordSize)) w σ0 s2 a σ1' hrel hsw
  exact ⟨σ0', ⟨σ0, σ0, ⟨rfl, rfl⟩, (), σ0, ⟨hiuf0, rfl⟩, hsw0⟩, hrel'⟩

private theorem nd_assertOpt_mem_iffA {σ α : Type} {o : Option α} {a : α} {s s' : σ} :
    (a, s') ∈ (NonDet.assertOpt o s).1 ↔ o = some a ∧ s' = s := by
  cases o with
  | none => simp [NonDet.assertOpt, NonDet.fail]
  | some x => simp [NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq, eq_comm]

private theorem dissocCommA_getCap {v t : ObjRef} (slot : CslotPtr) :
    DissocCommA v t (getCap (Z := Unit) slot) := by
  rcases slot with ⟨oref, cref⟩
  intro σ0 σ1 a σ1' hrel hm
  unfold getCap at hm ⊢
  dsimp only at hm ⊢
  rw [nd_bind_mem_iffA] at hm
  rcases hm with ⟨o, s1, hgo, hrest⟩
  obtain ⟨hk1, rfl⟩ := (getObject_mem_iffA oref σ1 s1 o).1 hgo
  by_cases hpv : oref = v
  · subst hpv; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
    rw [nd_bind_mem_iffA] at hrest; rcases hrest with ⟨_, _, hf, _⟩; exact False.elim hf
  · by_cases hpt : oref = t
    · subst hpt; obtain ⟨xt, hkt0, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
      rw [nd_bind_mem_iffA] at hrest
      rcases hrest with ⟨caps, s2, hcaps, hopt⟩
      obtain ⟨rfl, rfl⟩ := nd_pure_mem_iffA.1 hcaps
      obtain ⟨hcap_eq, rfl⟩ := nd_assertOpt_mem_iffA.1 hopt
      have hcm : tcbCnodeMap (dissocTcbObjA xt) = tcbCnodeMap xt := rfl
      rw [hcm] at hcap_eq
      refine ⟨σ0, nd_bind_mem_iffA.2 ⟨.tcb xt, σ0, (getObject_mem_iffA oref σ0 σ0 _).2 ⟨hkt0, rfl⟩, ?_⟩, hrel⟩
      rw [nd_bind_mem_iffA]
      exact ⟨tcbCnodeMap xt, σ0, nd_pure_mem_iffA.2 ⟨rfl, rfl⟩, nd_assertOpt_mem_iffA.2 ⟨hcap_eq, rfl⟩⟩
    · have hk0 : σ0.kheap oref = some o := by rw [← hrel.kheap_ne oref hpv hpt, hk1]
      cases o with
      | cnode sz cn =>
        simp only [nd_bind_mem_iffA, nd_assert_mem_iffA, nd_pure_mem_iffA, nd_assertOpt_mem_iffA] at hrest
        rcases hrest with ⟨⟨⟩, s1', ⟨hwf', rfl⟩, caps, s2, ⟨rfl, rfl⟩, hcap_eq, rfl⟩
        refine ⟨σ0, nd_bind_mem_iffA.2 ⟨.cnode sz caps, σ0, (getObject_mem_iffA oref σ0 σ0 _).2 ⟨hk0, rfl⟩, ?_⟩, hrel⟩
        simp only [nd_bind_mem_iffA, nd_assert_mem_iffA, nd_pure_mem_iffA, nd_assertOpt_mem_iffA]
        exact ⟨(), σ0, ⟨hwf', rfl⟩, caps, σ0, ⟨rfl, rfl⟩, hcap_eq, rfl⟩
      | tcb x =>
        rw [nd_bind_mem_iffA] at hrest
        rcases hrest with ⟨caps, s2, hcaps, hopt⟩
        obtain ⟨rfl, rfl⟩ := nd_pure_mem_iffA.1 hcaps
        obtain ⟨hcap_eq, rfl⟩ := nd_assertOpt_mem_iffA.1 hopt
        refine ⟨σ0, nd_bind_mem_iffA.2 ⟨.tcb x, σ0, (getObject_mem_iffA oref σ0 σ0 _).2 ⟨hk0, rfl⟩, ?_⟩, hrel⟩
        rw [nd_bind_mem_iffA]
        exact ⟨tcbCnodeMap x, σ0, nd_pure_mem_iffA.2 ⟨rfl, rfl⟩, nd_assertOpt_mem_iffA.2 ⟨hcap_eq, rfl⟩⟩
      | _ =>
        rw [nd_bind_mem_iffA] at hrest; rcases hrest with ⟨_, _, hf, _⟩; exact False.elim hf

-- Helpers for specific kernel operations used in `unbindNotification`, `unbindFromSc`, `suspend`

private theorem dissocCommA_getSimpleKo {v t : ObjRef} {α : Type} [Nonempty α]
    (f : α → KernelObject) (p : ObjRef) :
    DissocCommA v t (getSimpleKo (Z := Unit) f p) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold getSimpleKo at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA, nd_assert_mem_iffA] at hm ⊢
  rcases hm with ⟨o, s1, ⟨hk1, rfl⟩, ⟨⟩, s2, ⟨hsimp, rfl⟩, hpi⟩
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
    simp [isSimpleType, aType] at hsimp
  have hpt : p ≠ t := fun e => by
    subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
    simp [isSimpleType, aType] at hsimp
  have hk0 : σ0.kheap p = some o := by rw [← hrel.kheap_ne p hpv hpt, hk1]
  cases hpf : partialInv f o with
  | none => rw [hpf] at hpi; exact False.elim hpi
  | some val =>
    rw [hpf] at hpi
    obtain ⟨rfl, rfl⟩ := nd_pure_mem_iffA.1 hpi
    exact ⟨σ0, ⟨o, σ0, ⟨hk0, rfl⟩, (), σ0, ⟨hsimp, rfl⟩, by rw [hpf]; exact nd_pure_mem_iffA.2 ⟨rfl, rfl⟩⟩, hrel⟩

private theorem dissocCommA_setSimpleKo {v t : ObjRef} {α : Type} [Nonempty α]
    (f : α → KernelObject) (p : ObjRef) (x : α) :
    DissocCommA v t (setSimpleKo (Z := Unit) f p x) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold setSimpleKo at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA, nd_assert_mem_iffA] at hm ⊢
  rcases hm with ⟨o, s1, ⟨hk1, rfl⟩, ⟨⟩, s2, ⟨hsimp, rfl⟩, ⟨⟩, s3, ⟨hpi, rfl⟩, hset⟩
  have hpv : p ≠ v := fun e => by
    subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
    simp [isSimpleType, aType] at hsimp
  have hpt : p ≠ t := fun e => by
    subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
    simp [isSimpleType, aType] at hsimp
  have hk0 : σ0.kheap p = some o := by rw [← hrel.kheap_ne p hpv hpt, hk1]
  obtain ⟨σ0', hset0, hrel'⟩ := dissocCommA_setObject_ne hpv hpt (f x) σ0 s3 a σ1' hrel hset
  exact ⟨σ0', ⟨o, σ0, ⟨hk0, rfl⟩, (), σ0, ⟨hsimp, rfl⟩, (), σ0, ⟨hpi, rfl⟩, hset0⟩, hrel'⟩

private theorem dissocCommA_getNotification {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (getNotification (Z := Unit) p) :=
  dissocCommA_getSimpleKo KernelObject.notification p

private theorem dissocCommA_getEndpoint {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (getEndpoint (Z := Unit) p) :=
  dissocCommA_getSimpleKo KernelObject.endpoint p

private theorem dissocCommA_getReply {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (getReply (Z := Unit) p) :=
  dissocCommA_getSimpleKo KernelObject.reply p

private theorem dissocCommA_setNotification {v t : ObjRef} (p : ObjRef) (n : Notification) :
    DissocCommA v t (setNotification (Z := Unit) p n) :=
  dissocCommA_setSimpleKo KernelObject.notification p n

private theorem dissocCommA_setEndpoint {v t : ObjRef} (p : ObjRef) (e : Endpoint) :
    DissocCommA v t (setEndpoint (Z := Unit) p e) :=
  dissocCommA_setSimpleKo KernelObject.endpoint p e

private theorem dissocCommA_setReply {v t : ObjRef} (p : ObjRef) (r : Reply) :
    DissocCommA v t (setReply (Z := Unit) p r) :=
  dissocCommA_setSimpleKo KernelObject.reply p r

private theorem dissocCommA_getSchedContext {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (getSchedContext (Z := Unit) p) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold getSchedContext at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA] at hm ⊢
  rcases hm with ⟨o, s1, ⟨hk1, rfl⟩, h2⟩
  cases o with
  | schedContext sc sz =>
    obtain ⟨rfl, rfl⟩ := nd_pure_mem_iffA.1 h2
    have hpv : p ≠ v := fun e => by subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
    have hpt : p ≠ t := fun e => by subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
    have hk0 : σ0.kheap p = some (.schedContext a sz) := by rw [← hrel.kheap_ne p hpv hpt, hk1]
    exact ⟨σ0, ⟨.schedContext a sz, σ0, ⟨hk0, rfl⟩, nd_pure_mem_iffA.2 ⟨rfl, rfl⟩⟩, hrel⟩
  | _ => exact False.elim h2

private theorem dissocCommA_updateSchedContext {v t : ObjRef} (p : ObjRef) (f : SchedContext → SchedContext) :
    DissocCommA v t (updateSchedContext (Z := Unit) p f) := by
  intro σ0 σ1 a σ1' hrel hm
  unfold updateSchedContext setSchedContext at hm ⊢
  simp only [nd_bind_mem_iffA, getObject_mem_iffA] at hm ⊢
  rcases hm with ⟨o, s1, ⟨hk1, rfl⟩, hset⟩
  cases o with
  | schedContext oldSc sz =>
    have hpv : p ≠ v := fun e => by subst e; obtain ⟨xv, _, _, hkv1⟩ := hrel.kheap_v; rw [hkv1] at hk1; cases hk1
    have hpt : p ≠ t := fun e => by subst e; obtain ⟨xt, _, _, hkt1⟩ := hrel.kheap_t; rw [hkt1] at hk1; cases hk1
    obtain ⟨σ0', hset0, hrel'⟩ := dissocCommA_setObject_ne hpv hpt (.schedContext (f oldSc) sz) σ0 s1 a σ1' hrel hset
    have hk0 : σ0.kheap p = some (.schedContext oldSc sz) := by rw [← hrel.kheap_ne p hpv hpt, hk1]
    exact ⟨σ0', ⟨.schedContext oldSc sz, σ0, ⟨hk0, rfl⟩, hset0⟩, hrel'⟩
  | _ => exact False.elim hset

private theorem dissocCommA_tcbSchedAction {v t : ObjRef} (act : ObjRef → List ObjRef → List ObjRef) (p : ObjRef) :
    DissocCommA v t (tcbSchedAction (Z := Unit) act p) := by
  unfold tcbSchedAction getTcbQueue setTcbQueue
  refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbDomain (fun _ => rfl) p) fun d =>
    dissocCommA_bind (dissocCommA_threadGet Tcb.tcbPriority (fun _ => rfl) p) fun prio =>
    dissocCommA_bind (dissocCommA_bind (dissocCommA_gets (v := v) (t := t) (fun s => s.readyQueues) fun _ _ h => h.readyQueues)
      fun queues => dissocCommA_pure (queues d prio)) fun q =>
    dissocCommA_bind (dissocCommA_pure (act p q)) fun q' =>
    dissocCommA_modify_sched (fun es => { es with readyQueues := fun d' p' => if d' = d ∧ p' = prio then q' else es.readyQueues d' p' })
      fun σ0 σ1 h => { h with readyQueues := by dsimp only; rw [h.readyQueues] }

private theorem dissocCommA_tcbReleaseRemove {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (tcbReleaseRemove (Z := Unit) p) := by
  unfold tcbReleaseRemove setReleaseQueue
  refine dissocCommA_bind (dissocCommA_gets (fun s => s.releaseQueue) fun _ _ h => h.releaseQueue) fun qs =>
    dissocCommA_bind (dissocCommA_when _ (dissocCommA_modify_sched _ fun _ _ h => { h with reprogramTimer := rfl })) fun _ =>
    dissocCommA_bind (dissocCommA_pure _) fun qs' =>
    dissocCommA_modify_sched _ fun _ _ h => { h with releaseQueue := rfl }

private theorem dissocCommA_schedulable_eq {v t : ObjRef} {σ0 σ1 : State Unit}
    (h : DissocRelA v t σ0 σ1) (p : ObjRef) : schedulable p σ1 = schedulable p σ0 := by
  have hsc : scsOf σ1 = scsOf σ0 := by
    funext q; unfold scsOf scsOfKh optMap scOf
    by_cases hqv : q = v
    · subst hqv; obtain ⟨xv, hkv0, _, hkv1⟩ := h.kheap_v; simp [hkv0, hkv1]
    · by_cases hqt : q = t
      · subst hqt; obtain ⟨xt, hkt0, _, hkt1⟩ := h.kheap_t; simp [hkt0, hkt1]
      · simp [h.kheap_ne q hqv hqt]
  unfold schedulable
  apply decide_eq_decide.2
  rw [h.releaseQueue, hsc]
  unfold optPred optMapSome tcbsOf tcbsOfKh optMap tcbOf
  by_cases hpv : p = v
  · subst hpv; obtain ⟨xv, hkv0, _, hkv1⟩ := h.kheap_v; simp [hkv0, hkv1]
  · by_cases hpt : p = t
    · subst hpt; obtain ⟨xt, hkt0, _, hkt1⟩ := h.kheap_t
      simp only [hkt0, hkt1, dissocTcbObjA]
    · rw [h.kheap_ne p hpv hpt]

private theorem dissocCommA_rescheduleRequired {v t : ObjRef} :
    DissocCommA v t (rescheduleRequired (Z := Unit)) := by
  have hset : DissocCommA v t (setSchedulerAction (Z := Unit) .chooseNewThread) := by
    unfold setSchedulerAction
    exact dissocCommA_modify_sched _ fun _ _ h => { h with schedulerAction := rfl }
  unfold rescheduleRequired
  refine dissocCommA_bind (dissocCommA_gets (fun s => s.schedulerAction) fun _ _ h => h.schedulerAction) fun act => ?_
  cases act with
  | switchThread p =>
    refine dissocCommA_bind (dissocCommA_gets (schedulable p) fun _ _ h => dissocCommA_schedulable_eq h p) fun sc =>
      dissocCommA_bind (dissocCommA_when _ <|
        dissocCommA_bind (dissocCommA_threadGet Tcb.tcbSchedContext (fun _ => rfl) p) fun scOpt =>
        dissocCommA_bind (dissocCommA_assertOpt scOpt) fun scp =>
        dissocCommA_bind ?_ fun suf =>
        dissocCommA_bind ?_ fun rdy =>
        dissocCommA_bind (dissocCommA_assert _) fun _ =>
        dissocCommA_tcbSchedAction tcbSchedEnqueue p) fun _ => hset
    · unfold getScRefillSufficient
      refine dissocCommA_getsThe _ fun σ0 σ1 hrel => ?_
      have hlb : ∀ {α β : Type} (m : Lookup (State Unit) α) (f : α → Lookup (State Unit) β) (s : State Unit),
          (m >>= f) s = Option.bind (m s) (fun a => f a s) := fun _ _ _ => rfl
      have hsc_eq : readSchedContext (Z := Unit) scp σ1 = readSchedContext (Z := Unit) scp σ0 := by
        unfold readSchedContext readObject
        rw [hlb, hlb]
        by_cases hpv : scp = v
        · subst hpv; obtain ⟨xv, hkv0, _, hkv1⟩ := hrel.kheap_v; rw [hkv0, hkv1]; rfl
        · by_cases hpt : scp = t
          · subst hpt; obtain ⟨xt, hkt0, _, hkt1⟩ := hrel.kheap_t; rw [hkt0, hkt1]; rfl
          · rw [hrel.kheap_ne scp hpv hpt]
            cases σ0.kheap scp with
            | none => rfl
            | some obj => cases obj <;> rfl
      have hrh : readRefillHead (Z := Unit) scp σ1 = readRefillHead (Z := Unit) scp σ0 := by
        unfold readRefillHead
        rw [hlb, hlb, hsc_eq]
        cases readSchedContext (Z := Unit) scp σ0 with
        | none => rfl
        | some sc =>
          dsimp only [Option.bind, Lookup.oassert]
          by_cases hne : sc.scRefills ≠ []
          · simp [hne, hlb, Lookup.oreturn]
          · simp [hne, hlb, Lookup.ofail]
      unfold readScRefillSufficient
      rw [hlb, hlb, hrh]
      cases readRefillHead (Z := Unit) scp σ0 <;> rfl
    · unfold getScRefillReady
      refine dissocCommA_getsThe _ fun σ0 σ1 hrel => ?_
      have hlb : ∀ {α β : Type} (m : Lookup (State Unit) α) (f : α → Lookup (State Unit) β) (s : State Unit),
          (m >>= f) s = Option.bind (m s) (fun a => f a s) := fun _ _ _ => rfl
      have hsc_eq : readSchedContext (Z := Unit) scp σ1 = readSchedContext (Z := Unit) scp σ0 := by
        unfold readSchedContext readObject
        rw [hlb, hlb]
        by_cases hpv : scp = v
        · subst hpv; obtain ⟨xv, hkv0, _, hkv1⟩ := hrel.kheap_v; rw [hkv0, hkv1]; rfl
        · by_cases hpt : scp = t
          · subst hpt; obtain ⟨xt, hkt0, _, hkt1⟩ := hrel.kheap_t; rw [hkt0, hkt1]; rfl
          · rw [hrel.kheap_ne scp hpv hpt]
            cases σ0.kheap scp with
            | none => rfl
            | some obj => cases obj <;> rfl
      have hrh : readRefillHead (Z := Unit) scp σ1 = readRefillHead (Z := Unit) scp σ0 := by
        unfold readRefillHead
        rw [hlb, hlb, hsc_eq]
        cases readSchedContext (Z := Unit) scp σ0 with
        | none => rfl
        | some sc =>
          dsimp only [Option.bind, Lookup.oassert]
          by_cases hne : sc.scRefills ≠ []
          · simp [hne, hlb, Lookup.oreturn]
          · simp [hne, hlb, Lookup.ofail]
      unfold readScRefillReady
      rw [hlb, hlb, hrh]
      cases readRefillHead (Z := Unit) scp σ0 with
      | none => rfl
      | some rh =>
        dsimp only [Option.bind]
        rw [hlb, hlb]
        simp [Lookup.asks, Lookup.oreturn, hrel.curTime]
  | _ => exact hset

private theorem dissocCommA_setMrs {v t : ObjRef} (p : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    DissocCommA v t (setMrs (Z := Unit) p buf msgs) := by
  have hnot_spsr : Register.spsrEl1 ∉ msg_registers.take msgs.length := by
    intro hmem
    have hmem' := List.mem_of_mem_take hmem
    simp [msg_registers, msgRegisters, Register.x2ToX5] at hmem'
  let updMrs : Tcb → Tcb := fun tcb =>
    let newRegs := fun reg =>
      if reg ∈ msg_registers.take msgs.length
      then the msgs[theIndex msg_registers reg]?
      else archTcbGetRegisters tcb.tcbArch reg
    { tcb with tcbArch := archTcbSetRegisters newRegs tcb.tcbArch }
  have hmain : ∀ (l1 : List Nat) (l2 : List Word) (pptr : ObjRef),
      DissocCommA v t (NonDet.zipWithMx (σ := State Unit) (fun x => storeWordOffs pptr x) l1 l2) := by
    intro l1; induction l1 with
    | nil => intro l2 _; cases l2 <;> exact dissocCommA_pure ()
    | cons a l1 ih =>
      intro l2 pptr; cases l2 with
      | nil => exact dissocCommA_pure ()
      | cons b l2 => exact dissocCommA_bind (dissocCommA_storeWordOffs pptr a b) fun _ => ih l2 pptr
  have hsplit : setMrs (Z := Unit) p buf msgs =
      (threadSet updMrs p >>= fun _ =>
        match buf with
        | none => pure (natToLen (min msg_registers.length msgs.length))
        | some pptr => do
          NonDet.zipWithMx (fun x => storeWordOffs pptr x)
            (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1)))
            (msgs.drop msg_registers.length)
          pure (natToLen (min msgs.length msgMaxLength))) := by
    funext s
    unfold setMrs threadSet
    simp only [nd_bind_assoc_funA]
    refine nd_bind_congr_rightA _ _ _ (fun tcb s1 => ?_) s
    rw [nd_bind_pure_leftA, nd_bind_pure_leftA]
    refine nd_bind_congr_rightA _ _ _ (fun _ s2 => ?_) s1
    rw [nd_bind_pure_leftA]
    cases buf <;> rfl
  rw [hsplit]
  refine dissocCommA_bind (dissocCommA_threadSet updMrs (fun x => ?_) (fun _ => rfl) p) fun _ => ?_
  · have hreg_eq : (updMrs (dissocTcbObjA x)).tcbArch.tcbContext.userRegs =
        (dissocTcbObjA (updMrs x)).tcbArch.tcbContext.userRegs := by
      funext reg
      by_cases hreg : reg ∈ msg_registers.take msgs.length
      · have hne : reg ≠ .spsrEl1 := fun e => hnot_spsr (e ▸ hreg)
        simp [updMrs, dissocTcbObjA, archTcbSetRegisters, archTcbGetRegisters, Function.update, hreg, hne]
      · by_cases hrs : reg = .spsrEl1
        · subst hrs; simp [updMrs, dissocTcbObjA, archTcbSetRegisters, archTcbGetRegisters, Function.update, hnot_spsr]
        · simp [updMrs, dissocTcbObjA, archTcbSetRegisters, archTcbGetRegisters, Function.update, hreg, hrs]
    dsimp only [updMrs, dissocTcbObjA, archTcbSetRegisters, archTcbGetRegisters] at hreg_eq ⊢
    rw [hreg_eq]
  · cases buf with
    | none => exact dissocCommA_pure _
    | some pptr => exact dissocCommA_bind (hmain _ _ pptr) fun _ => dissocCommA_pure _

private theorem dissocCommA_unbindNotification {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (unbindNotification (Z := Unit) p) := by
  unfold unbindNotification getTcbObjRef
  refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbBoundNotification (fun _ => rfl) p) fun nopt =>
    dissocCommA_maybeM (fun nptr => ?_) nopt
  unfold doUnbindNotification setNtfnObjRef updateSkObjRef setTcbObjRef
  exact dissocCommA_bind (dissocCommA_bind (dissocCommA_getNotification nptr) fun _ =>
      dissocCommA_setNotification nptr _) fun _ =>
    dissocCommA_threadSet (tcbBoundNotificationUpdate fun _ => none) (fun _ => rfl) (fun _ => rfl) p

private theorem dissocCommA_schedContextCancelYieldTo {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (schedContextCancelYieldTo (Z := Unit) p) := by
  unfold schedContextCancelYieldTo getTcbObjRef
  refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbYieldTo (fun _ => rfl) p) fun yopt =>
    dissocCommA_maybeM (fun scPtr => ?_) yopt
  unfold setScObjRef setTcbObjRef
  exact dissocCommA_bind (dissocCommA_updateSchedContext scPtr _) fun _ =>
    dissocCommA_threadSet (tcbYieldToUpdate fun _ => none) (fun _ => rfl) (fun _ => rfl) p

private theorem dissocCommA_unbindFromSc {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (unbindFromSc (Z := Unit) p) := by
  unfold unbindFromSc getTcbObjRef
  refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbSchedContext (fun _ => rfl) p) fun scOpt =>
    dissocCommA_bind (dissocCommA_maybeM (fun scPtr => ?_) scOpt) fun _ =>
    dissocCommA_maybeM (fun scPtr => ?_) scOpt
  · unfold schedContextUnbindTcb setTcbObjRef setScObjRef
    refine dissocCommA_bind (dissocCommA_getSchedContext scPtr) fun sc =>
      dissocCommA_bind (dissocCommA_assertOpt sc.scTcb) fun tptr =>
      dissocCommA_bind (dissocCommA_gets (fun s => s.curThread) fun _ _ h => h.curThread) fun cur =>
      dissocCommA_bind (dissocCommA_when _ dissocCommA_rescheduleRequired) fun _ =>
      dissocCommA_bind (dissocCommA_tcbSchedAction tcbSchedDequeue tptr) fun _ =>
      dissocCommA_bind (dissocCommA_tcbReleaseRemove tptr) fun _ =>
      dissocCommA_bind (dissocCommA_threadSet (tcbSchedContextUpdate fun _ => none) (fun _ => rfl) (fun _ => rfl) tptr) fun _ =>
      dissocCommA_updateSchedContext scPtr _
  · refine dissocCommA_bind (dissocCommA_getSchedContext scPtr) fun sc =>
      dissocCommA_maybeM (fun yt => ?_) sc.scYieldFrom
    unfold completeYieldTo getTcbObjRef
    refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbYieldTo (fun _ => rfl) yt) fun yopt =>
      dissocCommA_maybeM (fun sc2 => ?_) yopt
    refine dissocCommA_bind ?_ fun _ => dissocCommA_schedContextCancelYieldTo yt
    unfold setConsumed schedContextUpdateConsumed setScObjRef replyFromKernel
      lookupIpcBuffer setMessageInfo
    refine dissocCommA_bind (dissocCommA_bind (dissocCommA_getSchedContext sc2) fun scObj =>
        dissocCommA_bind (dissocCommA_pure scObj.scConsumed) fun cons => by
          split
          · exact dissocCommA_bind (dissocCommA_updateSchedContext sc2 _) fun _ => dissocCommA_pure _
          · exact dissocCommA_bind (dissocCommA_updateSchedContext sc2 _) fun _ => dissocCommA_pure _) fun consumed =>
      dissocCommA_bind (dissocCommA_pure _) fun _ =>
      dissocCommA_bind (dissocCommA_bind (dissocCommA_threadGet Tcb.tcbIpcBuffer (fun _ => rfl) yt) fun _ =>
        dissocCommA_bind (dissocCommA_pure _) fun _ =>
        dissocCommA_bind (dissocCommA_getCap _) fun cap => by
          cases cap with
          | archObjectCap ac => cases ac with
            | frameCap _ _ _ dev _ => cases dev with
              | false => dsimp only; split <;> exact dissocCommA_pure _
              | true => exact dissocCommA_pure _
            | _ => exact dissocCommA_pure _
          | _ => exact dissocCommA_pure _) fun buf =>
      dissocCommA_bind (dissocCommA_asUser_setReg yt badge_register (by decide) 0) fun _ =>
      dissocCommA_bind (dissocCommA_setMrs yt buf _) fun len =>
      dissocCommA_asUser_setReg yt msg_info_register (by decide) _

private theorem dissocCommA_setThreadState {v t : ObjRef} (p : ObjRef) (ts : ThreadState) :
    DissocCommA v t (setThreadState (Z := Unit) p ts) := by
  unfold setThreadState setThreadStateAct setSchedulerAction
  exact dissocCommA_bind (dissocCommA_threadSet (fun tcb => { tcb with tcbState := ts }) (fun _ => rfl) (fun _ => rfl) p) fun _ =>
    dissocCommA_bind (dissocCommA_gets (fun s => s.curThread) fun _ _ h => h.curThread) fun _ =>
    dissocCommA_bind (dissocCommA_gets (fun s => s.schedulerAction) fun _ _ h => h.schedulerAction) fun _ =>
    dissocCommA_bind (dissocCommA_gets (schedulable p) fun _ _ h => dissocCommA_schedulable_eq h p) fun _ =>
    dissocCommA_when _ (dissocCommA_modify_sched _ fun _ _ h => { h with schedulerAction := rfl })

private theorem dissocCommA_replyUnlinkTcb {v t : ObjRef} (p r : ObjRef) :
    DissocCommA v t (replyUnlinkTcb (Z := Unit) p r) := by
  unfold replyUnlinkTcb getThreadState setReplyObjRef updateSkObjRef
  refine dissocCommA_bind (dissocCommA_getReply r) fun rep =>
    dissocCommA_bind (dissocCommA_assert _) fun _ =>
    dissocCommA_bind (dissocCommA_threadGet Tcb.tcbState (fun _ => rfl) p) fun ts =>
    dissocCommA_bind (dissocCommA_assert _) fun _ =>
    dissocCommA_bind (dissocCommA_bind (dissocCommA_getReply r) fun rep2 =>
      dissocCommA_setReply r _) fun _ =>
    dissocCommA_setThreadState p .inactive

private theorem dissocCommA_suspend {v t : ObjRef} (p : ObjRef) :
    DissocCommA v t (suspend (Z := Unit) p) := by
  unfold suspend cancelIpc getThreadState
  refine dissocCommA_bind (dissocCommA_bind (dissocCommA_threadGet Tcb.tcbState (fun _ => rfl) p) fun st =>
      dissocCommA_bind (dissocCommA_threadSet (fun tcb => { tcb with tcbFault := none }) (fun _ => rfl) (fun _ => rfl) p) fun _ => ?_) fun _ =>
    dissocCommA_bind (dissocCommA_threadGet Tcb.tcbState (fun _ => rfl) p) fun st2 =>
    dissocCommA_bind (dissocCommA_when _ ?_) fun _ =>
    dissocCommA_bind (dissocCommA_tcbSchedAction tcbSchedDequeue p) fun _ =>
    dissocCommA_bind (dissocCommA_tcbReleaseRemove p) fun _ =>
    dissocCommA_bind (dissocCommA_schedContextCancelYieldTo p) fun _ =>
    dissocCommA_setThreadState p .inactive
  · cases st with
    | blockedOnSend ep _ =>
      unfold blockedCancelIpc getBlockingObject tcbEpDequeue
      refine dissocCommA_bind (dissocCommA_assertOpt _) fun epptr =>
        dissocCommA_bind (dissocCommA_bind (dissocCommA_getEndpoint epptr) fun e =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_assert _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun e' =>
          dissocCommA_setEndpoint epptr e') fun _ =>
        dissocCommA_setThreadState p .inactive
    | blockedOnReceive ep ropt _ =>
      unfold blockedCancelIpc getBlockingObject tcbEpDequeue
      refine dissocCommA_bind (dissocCommA_assertOpt _) fun epptr =>
        dissocCommA_bind (dissocCommA_bind (dissocCommA_getEndpoint epptr) fun e =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_assert _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun e' =>
          dissocCommA_setEndpoint epptr e') fun _ => ?_
      cases ropt with
      | none => exact dissocCommA_setThreadState p .inactive
      | some r => exact dissocCommA_bind (dissocCommA_replyUnlinkTcb p r) fun _ =>
          dissocCommA_setThreadState p .inactive
    | blockedOnNotification nptr =>
      unfold cancelSignal tcbNtfnDequeue
      refine dissocCommA_bind (dissocCommA_bind (dissocCommA_getNotification nptr) fun n =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_assert _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun _ =>
          dissocCommA_bind (dissocCommA_pure _) fun n' =>
          dissocCommA_setNotification nptr n') fun _ =>
        dissocCommA_setThreadState p .inactive
    | blockedOnReply rptr =>
      unfold replyRemoveTcb getThreadState getReplyObjRef setReplyObjRef updateSkObjRef
      refine dissocCommA_bind (dissocCommA_threadGet Tcb.tcbState (fun _ => rfl) p) fun _ =>
        dissocCommA_bind (dissocCommA_assert _) fun _ =>
        dissocCommA_bind (dissocCommA_gets (scWithReply rptr) fun σ0 σ1 h => by
          unfold scWithReply; congr 1; funext scPtr
          by_cases hpv : scPtr = v
          · subst hpv; obtain ⟨xv, hkv0, _, hkv1⟩ := h.kheap_v; simp [hkv0, hkv1]
          · by_cases hpt : scPtr = t
            · subst hpt; obtain ⟨xt, hkt0, _, hkt1⟩ := h.kheap_t; simp [hkt0, hkt1]
            · simp [h.kheap_ne scPtr hpv hpt]) fun scOpt => ?_
      cases scOpt with
      | none => exact dissocCommA_replyUnlinkTcb p rptr
      | some scPtr =>
        exact dissocCommA_bind (dissocCommA_liftM _ (dissocCommA_getSchedContext scPtr)) fun _ =>
          dissocCommA_bind (dissocCommA_liftM _ (dissocCommA_getReply rptr)) fun _ =>
          dissocCommA_bind (dissocCommA_assert _) fun _ =>
          dissocCommA_bind (dissocCommA_updateSchedContext scPtr _) fun _ =>
          dissocCommA_bind (dissocCommA_bind (dissocCommA_getReply rptr) fun _ =>
            dissocCommA_setReply rptr _) fun _ =>
          dissocCommA_replyUnlinkTcb p rptr
    | _ => exact dissocCommA_pure ()
  · exact dissocCommA_updateRestartPc p

/-- Moving `dissociateVcpuTcb v t` (for `t`'s bound VCPU `v`) from before
`unbindNotification t >> unbindFromSc t >> suspend t` to after it (matching
`fl4FinaliseCap (.threadCap t) true`'s `prepareThreadDelete t` position after
`af8c696e2`, which already places `fl4CancelRun t` and `fl4VcpuEndRun v` before
`finaliseCap (.threadCap t) true`). -/
theorem fl4Dissociate_comm_tcbFinA {σ σ1 σ2 : Fl4SpecA64.State Unit} {t v : ObjRef}
    (htv : ∃ xt, σ.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v)
    (hvt : ∃ xv, σ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t)
    (h1 : ((), σ1) ∈ (dissociateVcpuTcb (Z := Unit) v t σ).1)
    (h2 : ((), σ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t) : SMonad Unit Unit) σ1).1) :
    ((), σ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t; dissociateVcpuTcb v t) : SMonad Unit Unit) σ).1 := by
  rcases htv with ⟨xt, hkt, htv'⟩
  rcases hvt with ⟨xv, hkv, hvt'⟩
  have hrel := dissocRelA_of_mem hkt hkv htv' hvt' h1
  have hcomm : DissocCommA v t (do unbindNotification (Z := Unit) t; unbindFromSc t; suspend t) :=
    dissocCommA_bind (dissocCommA_unbindNotification t) fun _ =>
      dissocCommA_bind (dissocCommA_unbindFromSc t) fun _ =>
        dissocCommA_suspend t
  obtain ⟨σ0', h02, hrel'⟩ := hcomm σ σ1 () σ2 hrel h2
  have hdiss := dissocRelA_to_mem hrel'
  have hassoc : ((do unbindNotification (Z := Unit) t; unbindFromSc t; suspend t; dissociateVcpuTcb v t) σ) =
      (((do unbindNotification (Z := Unit) t; unbindFromSc t; suspend t) >>= fun _ => dissociateVcpuTcb v t) σ) := by
    simp only [nd_bind_assoc_funA]
  rw [hassoc, nd_bind_mem_iffA]
  exact ⟨(), σ0', h02, hdiss⟩

end

end Fl4ProofsA64.P3.Vcpu
