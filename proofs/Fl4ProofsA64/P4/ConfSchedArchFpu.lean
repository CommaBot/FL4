/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a-fpu: the FPU-enabled branch of `archSwitchToThread`** (`lazyFpuRestore a` with `fpuDisabled ∉ tcbFlags`).

WIP.
-/
import Fl4ProofsA64.P4.ConfSchedArchSw

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### The runs -/

/-- The TCB with its `tcbCurFpu` flag set to `b`. -/
def curFpuT (b : Bool) (tcb : Tcb) : Tcb := { tcb with tcbArch := { tcb.tcbArch with tcbCurFpu := b } }

/-- `lazyFpuRestore a` when `a` already owns the FPU: `enableFpu` only. -/
def enOn (σ : State DetExt) (mr : MachineStateRest) : State DetExt :=
  { σ with machineState := { σ.machineState with machineStateRest := mr, fpuEnabled := true } }

/-- `lazyFpuRestore a` when another thread (or none) owns the FPU: the old owner's context is saved (`fpuKh`), `a`'s FPU state is loaded, `a` owns the FPU. -/
def swOn (σ : State DetExt) (a : ObjRef) (tcb : Tcb) (mr : MachineStateRest) : State DetExt :=
  let ms : MachineState := { σ.machineState with machineStateRest := mr, fpuEnabled := true, fpuState := (archTcbContextGet tcb.tcbArch).userFpuState }
  { σ with kheap := Function.update (fpuKh σ) a (some (.tcb (curFpuT true tcb))), machineState := ms,
           archState := { σ.archState with armCurrentFpuOwner := some a } }

theorem writeFpuState_eval {fpu : FpuState} {ms ms' : MachineState} {u : Unit} (h : (u, ms') ∈ (writeFpuState fpu ms).1) :
    ms.fpuEnabled = true ∧ ∃ mr, ms' = { ms with fpuState := fpu, machineStateRest := mr } := by
  unfold writeFpuState at h
  obtain ⟨z, hz, h2⟩ := nbind_mem h
  have hz' : z = ((), ms) := hz.2
  subst hz'
  obtain ⟨w, hw, h3⟩ := nbind_mem h2
  have hw' : w = ((), { ms with fpuState := fpu }) := hw
  subst hw'
  obtain ⟨mr, hmr⟩ := machineOpLift_rest _ h3
  exact ⟨hz.1, mr, hmr⟩

theorem loadFpuState_eval {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb)) {x : Unit × State DetExt}
    (h : x ∈ ((loadFpuState a : SMonad DetExt Unit) σ).1) :
    σ.machineState.fpuEnabled = true ∧ ∃ mr, x.2 = { σ with machineState :=
      { σ.machineState with fpuState := (archTcbContextGet tcb.tcbArch).userFpuState, machineStateRest := mr } } := by
  unfold loadFpuState at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨tcb', uc', hk', hu, hkh, hs⟩ := asUser_memX hy
  have ht : tcb' = tcb := by
    rw [hk] at hk'
    exact (KernelObject.tcb.inj (Option.some.inj hk')).symm
  subst ht
  have hu' : (y.1, uc') = ((archTcbContextGet tcb'.tcbArch).userFpuState, archTcbContextGet tcb'.tcbArch) := hu
  obtain ⟨e1, e2⟩ := Prod.mk.inj hu'
  have hup : Function.update σ.kheap a (some (.tcb { tcb' with tcbArch := archTcbContextSet uc' tcb'.tcbArch })) = σ.kheap := by
    rw [Function.update_eq_self_iff, hk, e2]
    rfl
  have hy2 : y.2 = σ := by rw [hs, hkh, hup]
  obtain ⟨ms2, es2, hm2⟩ := doMachineOp_mem h2
  rw [hy2, e1] at hm2
  obtain ⟨he, mr, hmr⟩ := writeFpuState_eval hm2
  exact ⟨he, mr, by rw [es2, hmr, hy2]⟩

/-- The heap after the old FPU owner's `tcbCurFpu` is cleared. -/
def clrKh (σ : State DetExt) : ObjRef → Option KernelObject :=
  match σ.archState.armCurrentFpuOwner with
  | none => σ.kheap
  | some o =>
    match σ.kheap o with
    | some (.tcb t) => Function.update σ.kheap o (some (.tcb (curFpuT false t)))
    | _ => σ.kheap

theorem setOwnerSome_eval {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb))
    (hne : σ.archState.armCurrentFpuOwner ≠ some a) {x : Unit × State DetExt}
    (h : x ∈ ((setArmCurrentFpuOwner (some a) : SMonad DetExt Unit) σ).1) :
    x = ((), { σ with kheap := Function.update (clrKh σ) a (some (.tcb (curFpuT true tcb))),
                      archState := { σ.archState with armCurrentFpuOwner := some a } }) := by
  unfold setArmCurrentFpuOwner at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentFpuOwner, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), { y2.2 with archState := { y2.2.archState with armCurrentFpuOwner := some a } }) := hy3
  subst e3
  have hth : (archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := true }) a : SMonad DetExt Unit) =
      threadSet (curFpuT true) a := rfl
  have hy2' : y2.2.kheap a = some (.tcb tcb) ∧ y2.2.kheap = clrKh σ ∧ y2.2 = { σ with kheap := y2.2.kheap } := by
    rcases ho : σ.archState.armCurrentFpuOwner with _ | o
    · rw [ho] at hy2
      have : y2 = ((), σ) := hy2
      subst this
      exact ⟨hk, by simp [clrKh, ho], rfl⟩
    · rw [ho] at hy2
      have hth' : (archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := false }) o : SMonad DetExt Unit) =
          threadSet (curFpuT false) o := rfl
      have hy2c : y2 ∈ ((archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := false }) o : SMonad DetExt Unit) σ).1 := hy2
      rw [hth'] at hy2c
      obtain ⟨tOld, hko, e2⟩ := threadSet_memT hy2c
      subst e2
      have hoa : a ≠ o := fun e => hne (by rw [ho, e])
      exact ⟨by simp [updHeap, Function.update_of_ne hoa, hk], by simp [updHeap, clrKh, ho, hko], rfl⟩
  obtain ⟨hka, hkc, hs2⟩ := hy2'
  have h3' : x ∈ ((archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := true }) a : SMonad DetExt Unit) _).1 := h3
  rw [hth] at h3'
  obtain ⟨t3, hk3, e3'⟩ := threadSet_memT h3'
  have ht3 : t3 = tcb := by
    have : y2.2.kheap a = some (.tcb t3) := hk3
    rw [hka] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  subst ht3
  rw [e3']
  simp only [updHeap]
  rw [hs2, hkc]

theorem switchLocalFpuOwner_some_eval {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb))
    (hne : σ.archState.armCurrentFpuOwner ≠ some a) {x : Unit × State DetExt}
    (h : x ∈ ((switchLocalFpuOwner (some a) : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), swOn σ a tcb mr) := by
  unfold switchLocalFpuOwner at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentFpuOwner, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨ms1, es1, hm1⟩ := doMachineOp_mem hy2
  obtain ⟨mr1, hmr1⟩ := fpuToggle_eval true (Or.inl rfl) hm1
  have hσ1 : y2.2 = { σ with machineState := { σ.machineState with machineStateRest := mr1, fpuEnabled := true } } := by
    rw [es1, hmr1]
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3s : y3.2.kheap a = some (.tcb tcb) ∧ clrKh y3.2 = fpuKh σ ∧
      y3.2 = { σ with kheap := y3.2.kheap, machineState := y2.2.machineState } := by
    rcases ho : σ.archState.armCurrentFpuOwner with _ | o
    · rw [ho] at hy3
      have e3 : y3 = ((), y2.2) := hy3
      subst e3
      exact ⟨by rw [hσ1]; exact hk, by rw [hσ1]; simp [clrKh, fpuKh, ho], by rw [hσ1]⟩
    · rw [ho] at hy3
      obtain ⟨tcbo, hko, e3⟩ := saveFpuState_eval (σ := y2.2) (by rw [hσ1]) hy3
      have hoa : a ≠ o := fun e => hne (by rw [ho, e])
      have hko' : σ.kheap o = some (.tcb tcbo) := by rw [hσ1] at hko; exact hko
      refine ⟨by rw [e3, hσ1]; simp [Function.update_of_ne hoa, hk], ?_, by rw [e3, hσ1]⟩
      rw [e3, hσ1]
      simp [clrKh, fpuKh, ho, hko', Function.update_idem, fpuTcb, curFpuT]
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨he4, mr3, e4⟩ := loadFpuState_eval hy3s.1 hy4
  have hk4 : y4.2.kheap a = some (.tcb tcb) := by rw [e4]; exact hy3s.1
  have hne4 : y4.2.archState.armCurrentFpuOwner ≠ some a := by rw [e4, hy3s.2.2]; exact hne
  have e5 := setOwnerSome_eval hk4 hne4 h4
  have hcl : clrKh y4.2 = fpuKh σ := by
    have : clrKh y4.2 = clrKh y3.2 := by rw [e4]; rfl
    rw [this]
    exact hy3s.2.1
  refine ⟨mr3, ?_⟩
  rw [e5, hcl, e4, hy3s.2.2, hσ1]
  rfl

/-- **`lazyFpuRestore a`, FPU-enabled branch**, in one shape: `a` owns the FPU afterwards, the FPU is enabled; if `a` was not the owner the old owner's context is saved,
`a`'s is loaded and `a`'s `tcbCurFpu` is set. -/
def fpuPost (σ : State DetExt) (a : ObjRef) (tcb : Tcb) (mr : MachineStateRest) : State DetExt :=
  let fs : FpuState := if σ.archState.armCurrentFpuOwner ≠ some a then (archTcbContextGet tcb.tcbArch).userFpuState else σ.machineState.fpuState
  let kh : ObjRef → Option KernelObject :=
    if σ.archState.armCurrentFpuOwner ≠ some a then Function.update (fpuKh σ) a (some (.tcb (curFpuT true tcb))) else σ.kheap
  { σ with kheap := kh, machineState := { σ.machineState with machineStateRest := mr, fpuEnabled := true, fpuState := fs },
           archState := { σ.archState with armCurrentFpuOwner := some a } }

theorem lazyFpuOn_eval {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb))
    (hf : TcbFlag.fpuDisabled ∉ tcb.tcbFlags) {x : Unit × State DetExt}
    (h : x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), fpuPost σ a tcb mr) := by
  unfold lazyFpuRestore at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨tcb1, hk1, e1⟩ := threadGet_memZ hy1
  have ht1 : tcb1 = tcb := by
    rw [hk] at hk1
    exact (KernelObject.tcb.inj (Option.some.inj hk1)).symm
  subst ht1
  rw [e1, if_neg hf] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.archState.armCurrentFpuOwner, σ) := hy2
  subst e2
  by_cases ho : σ.archState.armCurrentFpuOwner = some a
  · rw [if_pos ho] at h2
    obtain ⟨ms2, es2, hm2⟩ := doMachineOp_mem h2
    obtain ⟨mr, hmr⟩ := fpuToggle_eval true (Or.inl rfl) hm2
    have hn : ¬ σ.archState.armCurrentFpuOwner ≠ some a := not_not.mpr ho
    have har : ({ σ.archState with armCurrentFpuOwner := some a } : ArchState) = σ.archState := by rw [← ho]
    have hx : x = ((), { σ with machineState := ms2 }) := Prod.ext (by cases x.1; rfl) es2
    refine ⟨mr, ?_⟩
    rw [hx, hmr]
    simp only [fpuPost, if_neg hn, har] <;> rfl
  · rw [if_neg ho] at h2
    obtain ⟨mr, e⟩ := switchLocalFpuOwner_some_eval hk ho h2
    have hc : σ.archState.armCurrentFpuOwner ≠ some a := ho
    exact ⟨mr, by rw [e]; simp only [fpuPost, swOn, if_pos hc] <;> rfl⟩

end

end Fl4ProofsA64.P4
