/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d: the exact post-states of `switchLocalFpuOwner` and `lazyFpuRestore`**
(l4v `FPU_A`). The heap changes are written as total functions (`xfe_upd`), so that the two runs can be compared pointwise.
Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P4.AcSwitch
import Fl4Proofs.P4.AcTcbNtfn

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- `f` applied to a TCB; other objects are kept. -/
def xfe_obj (f : Tcb → Tcb) : KernelObject → KernelObject
  | .tcb t => .tcb (f t)
  | k => k

/-- The heap with `f` applied to the TCB at `p`, if any. -/
def xfe_upd (f : Tcb → Tcb) (p : Option ObjRef) (K : ObjRef → Option KernelObject) : ObjRef → Option KernelObject :=
  fun x => if p = some x then (K x).map (xfe_obj f) else K x

/-- `save_fpu_state` on the TCB. -/
def xfe_save (v : FpuState) (t : Tcb) : Tcb :=
  { t with tcbArch := { t.tcbArch with tcbContext := ⟨v, t.tcbArch.tcbContext.userRegs⟩ } }

/-- The `tcbCurFpu` flag. -/
def xfe_flag (b : Bool) (t : Tcb) : Tcb := { t with tcbArch := { t.tcbArch with tcbCurFpu := b } }

theorem xfe_upd_none (f : Tcb → Tcb) (K : ObjRef → Option KernelObject) : xfe_upd f none K = K := by
  funext x
  simp [xfe_upd]

theorem xfe_upd_at {f : Tcb → Tcb} {o : ObjRef} {K : ObjRef → Option KernelObject} {t : Tcb} (h : K o = some (.tcb t)) :
    Function.update K o (some (.tcb (f t))) = xfe_upd f (some o) K := by
  funext x
  by_cases hx : x = o
  · subst hx
    simp [xfe_upd, xfe_obj, h]
  · simp [xfe_upd, Function.update_of_ne hx, Ne.symm hx]

theorem xfe_flags {b : Bool} {p : Option ObjRef} {s : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((NonDet.maybeM (archThreadSet fun a => { a with tcbCurFpu := b }) p : SMonad DetExt Unit) s).1) :
    y.2 = { s with kheap := xfe_upd (xfe_flag b) p s.kheap } := by
  cases p with
  | none =>
    rw [pure_mem h, xfe_upd_none]
  | some o =>
    have h' : y ∈ ((archThreadSet (fun a => { a with tcbCurFpu := b }) o : SMonad DetExt Unit) s).1 := h
    obtain ⟨t, hk, e⟩ := archThreadSet_spec h'
    rw [e, ← xfe_upd_at hk]
    rfl

theorem xfe_saves {p : Option ObjRef} {s : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((NonDet.maybeM saveFpuState p : SMonad DetExt Unit) s).1) :
    y.2 = { s with kheap := xfe_upd (xfe_save (readFpuStateVal s.machineState.machineStateRest)) p s.kheap } := by
  cases p with
  | none =>
    rw [pure_mem h, xfe_upd_none]
  | some o =>
    have h' : y ∈ ((saveFpuState o : SMonad DetExt Unit) s).1 := h
    unfold saveFpuState at h'
    obtain ⟨⟨v, s1⟩, h1, h2⟩ := bind_mem h'
    obtain ⟨m, e1, hr⟩ := doMachineOp_mem h1
    have hv : v = readFpuStateVal s.machineState.machineStateRest := readFpuState_val hr
    have hm : m = s.machineState := xcb_read_state hr
    have e : s1 = s := by
      rw [show s1 = _ from e1, hm]
    rw [e] at h2
    obtain ⟨t, uc, hk, hu, hk2, e2⟩ := asUser_memX h2
    have hu' : uc = ⟨v, (archTcbContextGet t.tcbArch).userRegs⟩ :=
      (Prod.mk.inj (show (y.1, uc) = ((), (⟨v, (archTcbContextGet t.tcbArch).userRegs⟩ : UserContext)) from hu)).2
    rw [e2, hk2, hu', hv, ← xfe_upd_at hk]
    rfl

theorem xfe_keep_trans {a b c : MachineState} (h : XcbMKeep a b) (h' : XcbMKeep b c) : XcbMKeep a c :=
  ⟨h'.mem.trans h.mem, h'.dev.trans h.dev, h'.masks.trans h.masks, h'.irqState.trans h.irqState,
    h'.timeState.trans h.timeState, h'.lastTime.trans h.lastTime⟩

/-- The heap after the switch from the current owner to `new`. -/
def xfe_heap (σ : State DetExt) (new : Option ObjRef) : ObjRef → Option KernelObject :=
  xfe_upd (xfe_flag true) new (xfe_upd (xfe_flag false) σ.archState.x64CurrentFpuOwner
    (xfe_upd (xfe_save (readFpuStateVal σ.machineState.machineStateRest)) σ.archState.x64CurrentFpuOwner σ.kheap))

/-- The state after `switchLocalFpuOwner new`, with machine state `M`. -/
abbrev xfe_post (σ : State DetExt) (new : Option ObjRef) (M : MachineState) : State DetExt :=
  { σ with kheap := xfe_heap σ new, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := new } }

/-- The hardware image and enable bit after the switch: disabled and unchanged, or enabled with the new owner's saved image. -/
def xfe_img (σ : State DetExt) (new : Option ObjRef) (M : MachineState) : Prop :=
  match new with
  | none => readFpuStateVal M.machineStateRest = readFpuStateVal σ.machineState.machineStateRest ∧ M.fpuEnabled = false
  | some n => M.fpuEnabled = true ∧ ∃ t,
      xfe_upd (xfe_save (readFpuStateVal σ.machineState.machineStateRest)) σ.archState.x64CurrentFpuOwner σ.kheap n = some (.tcb t) ∧
        readFpuStateVal M.machineStateRest = t.tcbArch.tcbContext.userFpuState

theorem xfe_setOwner {new : Option ObjRef} {s : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((setX64CurrentFpuOwner new : SMonad DetExt Unit) s).1) :
    y.2 = { s with
      kheap := xfe_upd (xfe_flag true) new (xfe_upd (xfe_flag false) s.archState.x64CurrentFpuOwner s.kheap),
      archState := { s.archState with x64CurrentFpuOwner := new } } := by
  unfold setX64CurrentFpuOwner at h
  obtain ⟨⟨cur, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ec, es⟩ := Prod.mk.inj (show (cur, s0) = (s.archState.x64CurrentFpuOwner, s) from h1)
  rw [es, ec] at h2
  obtain ⟨⟨_, s1⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨⟨_, s2⟩, h5, h6⟩ := bind_mem h4
  have e1 : s1 = _ := xfe_flags h3
  have e2 : s2 = { s1 with archState := { s1.archState with x64CurrentFpuOwner := new } } := (Prod.mk.inj (show (_, s2) = _ from h5)).2
  rw [xfe_flags h6, e2, e1]

theorem xfe_switch [X86HwP] {new : Option ObjRef} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((switchLocalFpuOwner new : SMonad DetExt Unit) σ).1) :
    ∃ M, y.2 = xfe_post σ new M ∧ XcbMKeep σ.machineState M ∧ xfe_img σ new M := by
  unfold switchLocalFpuOwner at h
  obtain ⟨⟨cur, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ec, es⟩ := Prod.mk.inj (show (cur, s0) = (σ.archState.x64CurrentFpuOwner, σ) from h1)
  rw [es, ec] at h2
  obtain ⟨⟨_, s1⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨m1, e1, r1⟩ := doMachineOp_mem h3
  obtain ⟨k1, i1, n1⟩ := xcb_enable r1
  obtain ⟨⟨_, s2⟩, h5, h6⟩ := bind_mem h4
  have e2 : s2 = _ := xfe_saves h5
  rw [show s1 = _ from e1] at e2
  cases new with
  | none =>
    have h6' : y ∈ ((doMachineOp disableFpu >>= fun _ => setX64CurrentFpuOwner none : SMonad DetExt Unit) s2).1 := h6
    obtain ⟨⟨_, s3⟩, h7, h8⟩ := bind_mem h6'
    obtain ⟨m3, e3, r3⟩ := doMachineOp_mem h7
    obtain ⟨k3, i3, n3⟩ := xcb_disable r3
    rw [e2] at k3 i3
    refine ⟨m3, ?_, xfe_keep_trans k1 k3, i3.trans i1, n3⟩
    rw [xfe_setOwner h8, show s3 = _ from e3, e2]
    simp only [xfe_post, xfe_heap, i1]
  | some n =>
    have h6' : y ∈ ((loadFpuState n >>= fun _ => setX64CurrentFpuOwner (some n) : SMonad DetExt Unit) s2).1 := h6
    obtain ⟨⟨_, s3⟩, h7, h8⟩ := bind_mem h6'
    unfold loadFpuState at h7
    obtain ⟨⟨v, s4⟩, h9, h10⟩ := bind_mem h7
    obtain ⟨t, ht, ev, es4⟩ := asUser_getFPU_spec n s2 (v, s4) h9
    rw [show s4 = s2 from es4] at h10
    obtain ⟨m3, e3, r3⟩ := doMachineOp_mem h10
    obtain ⟨k3, i3, n3⟩ := xcb_write r3
    rw [e2] at k3 n3
    have hk : s2.kheap n = some (.tcb t) := by
      unfold tcbOf at ht
      split at ht
      · rename_i heq
        rw [heq, Option.some.inj ht]
      · cases ht
    refine ⟨m3, ?_, xfe_keep_trans k1 k3, n3.trans n1, t, ?_, i3.trans ev⟩
    · rw [xfe_setOwner h8, show s3 = _ from e3, e2]
      simp only [xfe_post, xfe_heap, i1]
    · rw [e2] at hk
      simpa only [i1] using hk

/-- Only the enable bit is set to `b`. -/
def xfe_tog (σ σ' : State DetExt) (b : Bool) : Prop :=
  ∃ M, σ' = { σ with machineState := M } ∧ XcbMKeep σ.machineState M ∧
    readFpuStateVal M.machineStateRest = readFpuStateVal σ.machineState.machineStateRest ∧ M.fpuEnabled = b

theorem xfe_lazy [X86HwP] {a : ObjRef} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((lazyFpuRestore a : SMonad DetExt Unit) σ).1) :
    ∃ t, σ.kheap a = some (.tcb t) ∧
      ((TcbFlag.fpuDisabled ∈ t.tcbFlags ∧ xfe_tog σ y.2 false) ∨
       (TcbFlag.fpuDisabled ∉ t.tcbFlags ∧ σ.archState.x64CurrentFpuOwner = some a ∧ xfe_tog σ y.2 true) ∨
       (TcbFlag.fpuDisabled ∉ t.tcbFlags ∧ σ.archState.x64CurrentFpuOwner ≠ some a ∧
         ∃ M, y.2 = xfe_post σ (some a) M ∧ XcbMKeep σ.machineState M ∧ xfe_img σ (some a) M)) := by
  unfold lazyFpuRestore at h
  obtain ⟨⟨fl, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t, hk, e⟩ := threadGet_memT h1
  obtain ⟨ef, es⟩ := Prod.mk.inj e
  rw [es, ef] at h2
  refine ⟨t, hk, ?_⟩
  dsimp only at h2
  by_cases hd : TcbFlag.fpuDisabled ∈ t.tcbFlags
  · have h3 : y ∈ ((doMachineOp disableFpu : SMonad DetExt Unit) σ).1 := by simpa only [hd, ite_true] using h2
    obtain ⟨m, em, r⟩ := doMachineOp_mem h3
    obtain ⟨k, i, n⟩ := xcb_disable r
    exact Or.inl ⟨hd, m, em, k, i, n⟩
  · rw [ite_eq_right hd] at h2
    obtain ⟨⟨cur, s1⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨ec, es1⟩ := Prod.mk.inj (show (cur, s1) = (σ.archState.x64CurrentFpuOwner, σ) from h3)
    rw [es1, ec] at h4
    by_cases ho : σ.archState.x64CurrentFpuOwner = some a
    · have h5 : y ∈ ((doMachineOp enableFpu : SMonad DetExt Unit) σ).1 := by simpa only [ho, ite_true] using h4
      obtain ⟨m, em, r⟩ := doMachineOp_mem h5
      obtain ⟨k, i, n⟩ := xcb_enable r
      exact Or.inr (Or.inl ⟨hd, ho, m, em, k, i, n⟩)
    · have h5 : y ∈ ((switchLocalFpuOwner (some a) : SMonad DetExt Unit) σ).1 := by simpa only [ho, ite_false] using h4
      exact Or.inr (Or.inr ⟨hd, ho, xfe_switch h5⟩)

end

end Fl4Proofs.P4
