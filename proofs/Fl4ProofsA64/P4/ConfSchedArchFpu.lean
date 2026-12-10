/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a-fpu: the FPU-enabled branch of `archSwitchToThread`** (`lazyFpuRestore a` with `fpuDisabled ∉ tcbFlags`).

The runs of the FPU-enabled branch (`fpuPost`), the paired equivalence (`StatesEquivFor.fpuPost`) and `lazyFpuRestore_rr`; EquivFpu only, no `FpuDom` premise. No [J]/[P]/[W].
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

/-! ### The pair of runs -/

theorem fpuPost_cases {σ : State DetExt} {a : ObjRef} {tcb : Tcb} {mr : MachineStateRest} (hk : σ.kheap a = some (.tcb tcb)) (p : ObjRef) :
    (fpuPost σ a tcb mr).kheap p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ (fpuPost σ a tcb mr).kheap p = some (.tcb t') := by
  by_cases c : σ.archState.armCurrentFpuOwner ≠ some a
  · by_cases e : p = a
    · subst e
      exact Or.inr ⟨tcb, curFpuT true tcb, hk, by simp [fpuPost, c]⟩
    · rcases fpuKh_cases σ p with h | ⟨t, t', h1, h2⟩
      · exact Or.inl (by simp [fpuPost, c, Function.update_of_ne e, h])
      · exact Or.inr ⟨t, t', h1, by simp [fpuPost, c, Function.update_of_ne e, h2]⟩
  · exact Or.inl (by simp [fpuPost, c])

theorem vcpuAt_fpuPost {σ : State DetExt} {a : ObjRef} {tcb : Tcb} {mr : MachineStateRest} (hk : σ.kheap a = some (.tcb tcb)) (x : ObjRef) :
    vcpuAt (fpuPost σ a tcb mr) x = vcpuAt σ x := by
  rcases fpuPost_cases (mr := mr) hk x with h | ⟨t, t', h1, h2⟩
  · simp [vcpuAt, h]
  · simp [vcpuAt, h1, h2]

theorem asidPoolOf_fpuPost {σ : State DetExt} {a : ObjRef} {tcb : Tcb} {mr : MachineStateRest} (hk : σ.kheap a = some (.tcb tcb)) (x : ObjRef) :
    asidPoolOf (fpuPost σ a tcb mr) x = asidPoolOf σ x := by
  rcases fpuPost_cases (mr := mr) hk x with h | ⟨t, t', h1, h2⟩
  · simp [asidPoolOf, h]
  · simp [asidPoolOf, h1, h2]

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
  {a b : ObjRef} {tA tB : Tcb} {mr mr' : MachineStateRest}

/-- Observed objects own the FPU in both runs or in neither. -/
theorem fpuOwn (h : StatesEquivFor P Q R S s t) {x : ObjRef} (hx : P x) :
    s.archState.armCurrentFpuOwner = some x ↔ t.archState.armCurrentFpuOwner = some x := by
  have hf := h.fpu x hx
  constructor <;> intro ho <;> by_contra hn <;> simp [hwFpuOf, ho, hn] at hf

theorem fpuPost_kheap (h : StatesEquivFor P Q R S s t) (hA : s.kheap a = some (.tcb tA)) (hB : t.kheap b = some (.tcb tB))
    (hP : a = b ∨ (¬ P a ∧ ¬ P b)) {x : ObjRef} (hx : P x) :
    (fpuPost s a tA mr).kheap x = (fpuPost t b tB mr').kheap x := by
  have hab : P a → a = b := fun hh => hP.elim id fun hh' => absurd hh hh'.1
  have hba : P b → a = b := fun hh => hP.elim id fun hh' => absurd hh hh'.2
  have hxb : x = b → x = a := fun e => by
    have := hba (e ▸ hx)
    rw [e, ← this]
  by_cases cs : s.archState.armCurrentFpuOwner ≠ some a <;> by_cases ct : t.archState.armCurrentFpuOwner ≠ some b
  · simp only [fpuPost, if_pos cs, if_pos ct]
    by_cases e : x = a
    · subst e
      obtain rfl := hab hx
      have : tA = tB := by
        have h0 : s.kheap x = t.kheap x := h.kheap x hx
        rw [hA, hB] at h0
        exact KernelObject.tcb.inj (Option.some.inj h0)
      subst this
      simp
    · simp [Function.update_of_ne e, Function.update_of_ne (fun e' => e (hxb e'))]
      exact fpuKh_eq h hx
  · simp only [fpuPost, if_pos cs, if_neg ct]
    have e : x ≠ a := fun e => by
      subst e
      obtain rfl := hab hx
      exact cs ((h.fpuOwn hx).2 (not_not.mp ct))
    have hno : s.archState.armCurrentFpuOwner ≠ some x := fun hs => e (by
      have := (h.fpuOwn hx).1 hs
      rw [not_not.mp ct] at this
      exact hxb (Option.some.inj this).symm)
    simp [Function.update_of_ne e, fpuKh_other s hno]
    exact h.kheap x hx
  · simp only [fpuPost, if_neg cs, if_pos ct]
    have e : x ≠ b := fun e => by
      subst e
      obtain rfl := hba hx
      exact ct ((h.fpuOwn hx).1 (not_not.mp cs))
    have hno : t.archState.armCurrentFpuOwner ≠ some x := fun ht => e (by
      have h1 := (h.fpuOwn hx).2 ht
      rw [not_not.mp cs] at h1
      have hxa : a = x := Option.some.inj h1
      exact hxa.symm.trans (hab (by rw [hxa]; exact hx)))
    simp [Function.update_of_ne e, fpuKh_other t hno]
    exact h.kheap x hx
  · simp only [fpuPost, if_neg cs, if_neg ct]
    exact h.kheap x hx

theorem fpuPost_hw (h : StatesEquivFor P Q R S s t) (hA : s.kheap a = some (.tcb tA)) (hB : t.kheap b = some (.tcb tB))
    (hP : a = b ∨ (¬ P a ∧ ¬ P b)) {x : ObjRef} (hx : P x) :
    hwFpuOf (fpuPost s a tA mr) x = hwFpuOf (fpuPost t b tB mr') x := by
  have hab : P a → a = b := fun hh => hP.elim id fun hh' => absurd hh hh'.1
  by_cases e : a = x
  · subst e
    obtain rfl := hab hx
    have hf := h.fpu a hx
    by_cases cs : s.archState.armCurrentFpuOwner ≠ some a
    · have ct : t.archState.armCurrentFpuOwner ≠ some a := fun ht => cs ((h.fpuOwn hx).2 ht)
      have h0 : s.kheap a = t.kheap a := h.kheap a hx
      rw [hA, hB] at h0
      obtain rfl := KernelObject.tcb.inj (Option.some.inj h0)
      simp [hwFpuOf, fpuPost, cs, ct]
    · have hs := not_not.mp cs
      have ht := (h.fpuOwn hx).1 hs
      simp [hwFpuOf, hs, ht] at hf
      simp [hwFpuOf, fpuPost, hs, ht, hf.1]
  · have hba : P b → a = b := fun hh => hP.elim id fun hh' => absurd hh hh'.2
    have e' : b ≠ x := fun e2 => e ((hba (by rw [e2]; exact hx)).trans e2)
    simp [hwFpuOf, fpuPost, e, e']

theorem hwVcpuOf_fpuPost (hk : s.kheap a = some (.tcb tA)) (x : ObjRef) : hwVcpuOf (fpuPost s a tA mr) x = hwVcpuOf s x := by
  unfold hwVcpuOf
  rw [vcpuAt_fpuPost hk]
  rfl

/-- **`lazyFpuRestore`'s FPU-enabled branch** in both runs, for a candidate that is the same observed thread or unobserved in both. -/
theorem fpuPost (h : StatesEquivFor P Q R S s t) (hA : s.kheap a = some (.tcb tA)) (hB : t.kheap b = some (.tcb tB))
    (hP : a = b ∨ (¬ P a ∧ ¬ P b)) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.fpuPost s a tA mr) (Fl4ProofsA64.P4.fpuPost t b tB mr') where
  kheap := fun x hx => fpuPost_kheap h hA hB hP hx
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun c hc hr => by
    obtain ⟨e1, e2⟩ := h.asids c hc hr
    refine ⟨e1, fun p hp => ?_⟩
    have := e2 p hp
    simp only [asidPoolOf_fpuPost hA, asidPoolOf_fpuPost hB]
    exact this
  hyp := fun x hx => by
    obtain ⟨e1, e2, e3⟩ := h.hyp x hx
    exact ⟨e1, e2, by rw [hwVcpuOf_fpuPost hA, hwVcpuOf_fpuPost hB]; exact e3⟩
  fpu := fun x hx => fpuPost_hw h hA hB hP hx
  releaseQueue := h.releaseQueue

end StatesEquivFor

/-- **`lazyFpuRestore`, FPU-enabled branch**, for two candidates that are the same thread or unobserved in both runs. -/
theorem lazyFpuRestore_rr {aag : PASA L} {l : L} {s t : State DetExt} {a b : ObjRef} {tA tB : Tcb} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hkA : s.kheap a = some (.tcb tA)) (hkB : t.kheap b = some (.tcb tB))
    (hfA : TcbFlag.fpuDisabled ∉ tA.tcbFlags) (hfB : TcbFlag.fpuDisabled ∉ tB.tcbFlags)
    (hsw : a = b ∨ (¬ aag.canRead a ∧ ¬ aag.canAffect l a ∧ ¬ aag.canRead b ∧ ¬ aag.canAffect l b)) {p q : Unit × State DetExt}
    (hp : p ∈ ((lazyFpuRestore a : SMonad DetExt Unit) s).1) (hq : q ∈ ((lazyFpuRestore b : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  obtain ⟨mr, ep⟩ := lazyFpuOn_eval hkA hfA hp
  obtain ⟨mr', eq⟩ := lazyFpuOn_eval hkB hfB hq
  rw [ep, eq]
  refine ⟨{ hI with states := fun d hd => StatesEquivFor.fpuPost (hI.states d hd) hkA hkB ?_ }, fun hc => StatesEquivFor.fpuPost (hA hc) hkA hkB ?_⟩
  · rcases hsw with e | ⟨h1, -, h3, -⟩
    · exact Or.inl e
    · refine Or.inr ⟨fun e => h1 ?_, fun e => h3 ?_⟩ <;>
      · have e' := e
        show SubjectReads aag.policy aag.subject _
        rw [e']
        exact hd
  · rcases hsw with e | ⟨-, h2, -, h4⟩
    · exact Or.inl e
    · exact Or.inr ⟨fun hh => h2 ⟨hc, hh⟩, fun hh => h4 ⟨hc, hh⟩⟩

/-- The FPU owner after the enabled branch is the candidate, a TCB of the current domain. -/
theorem FpuDom.post {σ : State DetExt} {a : ObjRef} {tcb : Tcb} {mr : MachineStateRest} (hk : σ.kheap a = some (.tcb tcb))
    (hd : tcb.tcbDomain = σ.curDomain) : FpuDom (fpuPost σ a tcb mr) := by
  intro y hy
  obtain rfl : a = y := Option.some.inj (show some a = some y from hy)
  by_cases c : σ.archState.armCurrentFpuOwner ≠ some a
  · exact ⟨curFpuT true tcb, by simp [fpuPost, c], hd⟩
  · exact ⟨tcb, by simp [fpuPost, c, hk], hd⟩

end

end Fl4ProofsA64.P4
