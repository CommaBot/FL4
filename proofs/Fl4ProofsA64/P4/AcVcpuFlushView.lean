/-
P4 (DESIGN.md §9), S1 (E2 executor), AArch64: **the foreign-VCPU flush view** `fl4VcpuFlush_view : FlushViewOk vc`.

`AcVcpuFlush`'s `FRm`/`FlushRel` only say that a flush changes the VCPU object `vc` *somehow*. The view lemma needs the exact
result, so this module runs `vcpuSave (some (vc, active))` through an **exact trace** `Tr vc n P Q m R F`: from a state whose
hardware VCPU state satisfies `P`, every outcome of `m` returns the constant `R`, keeps `archState`, leaves the hardware state
in `Q` and rewrites the object `vc` by `F`. `P`/`Q` are `EQ vst0` (the hardware state is still the entry's `vst0`) and `SK vst0`
(only `CNTV_CTL` and `CNTKCTL`, which `disableVirtTimer` writes after saving them, and nothing of the VGIC, differ from `vst0`).

Result (`vcpuSave_fields`): `regs r = if ¬active ∧ savedWhenDisabled r then v0.regs r else vst0.regs r`, `hcr` likewise, `vmcr`,
`apr`, `lr i (i < n)` are `vst0`'s, the rest is `v0`'s — exactly the `some enabled` branch of `vcpuOfState`. After
`vcpuInvalidateActive` the current VCPU is none, so the view is `vcpuMask n` of the object.
Premise: `numlistregs ≤ 2^64` (LR `vreg` is read through `ofNat 64 vreg`). No other. New module.
-/
import Fl4ProofsA64.P4.AcVcpuView
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- Hardware VCPU state is still `vst0`. -/
def EQ (vst0 s : VcpuState) : Prop := s = vst0

/-- Hardware VCPU state agrees with `vst0` but for the two timer registers `disableVirtTimer` writes. -/
private def SK (vst0 s : VcpuState) : Prop :=
  (∀ r, r ≠ VCPUReg.vcpuRegCNTV_CTL → r ≠ VCPUReg.vcpuRegCNTKCTL_EL1 → s.vcpuRegs r = vst0.vcpuRegs r) ∧
    s.vcpuVgic = vst0.vcpuVgic

theorem EQ.sk {vst0 s : VcpuState} (h : EQ vst0 s) : SK vst0 s := by
  subst h; exact ⟨fun _ _ _ => rfl, rfl⟩

/-- **Exact trace** of `m` on the VCPU object `vc` (module docstring). -/
def Tr (vc : ObjRef) (n : Nat) {α : Type} (P Q : VcpuState → Prop) (m : SMonad Unit α) (R : α) (F : Vcpu → Vcpu) : Prop :=
  ∀ (σ : State Unit) (v : Vcpu), σ.archState.armGicvcpuNumlistregs = n → P σ.machineState.vcpuState →
    σ.kheap vc = some (.archObj (.vcpu v)) → ∀ y ∈ (m σ).1,
      y.1 = R ∧ y.2.archState = σ.archState ∧ Q y.2.machineState.vcpuState ∧
        y.2.kheap vc = some (.archObj (.vcpu (F v)))

section
variable {vc : ObjRef} {n : Nat}

theorem Tr.pure {α : Type} (P : VcpuState → Prop) (a : α) : Tr vc n P P (Pure.pure a : SMonad Unit α) a id := by
  intro σ v hn hp hk y hy
  have : y = (a, σ) := pure_mem hy
  subst this
  exact ⟨rfl, rfl, hp, hk⟩

theorem Tr.npure {α : Type} (P : VcpuState → Prop) (a : α) : Tr vc n P P (NonDet.pure a : SMonad Unit α) a id := by
  intro σ v hn hp hk y hy
  have : y = (a, σ) := hy
  subst this
  exact ⟨rfl, rfl, hp, hk⟩

theorem Tr.bind {α β : Type} {P M Q : VcpuState → Prop} {m : SMonad Unit α} {f : α → SMonad Unit β} {R : α} {R2 : β}
    {F1 F2 : Vcpu → Vcpu} (h1 : Tr vc n P M m R F1) (h2 : Tr vc n M Q (f R) R2 F2) :
    Tr vc n P Q (m >>= f) R2 (F2 ∘ F1) := by
  intro σ v hn hp hk y hy
  obtain ⟨z, hz, hy2⟩ := bind_mem hy
  obtain ⟨r1, a1, p1, k1⟩ := h1 σ v hn hp hk z hz
  rw [r1] at hy2
  obtain ⟨r2, a2, p2, k2⟩ := h2 z.2 (F1 v) (by rw [a1]; exact hn) p1 k1 y hy2
  exact ⟨r2, a2.trans a1, p2, k2⟩

theorem Tr.weak {α : Type} {P P' Q Q' : VcpuState → Prop} {m : SMonad Unit α} {R : α} {F : Vcpu → Vcpu}
    (h : Tr vc n P Q m R F) (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) : Tr vc n P' Q' m R F := by
  intro σ v hn hp hk y hy
  obtain ⟨a, b, c, d⟩ := h σ v hn (hP _ hp) hk y hy
  exact ⟨a, b, hQ _ c, d⟩

theorem Tr.congr {α : Type} {P Q : VcpuState → Prop} {m : SMonad Unit α} {R : α} {F G : Vcpu → Vcpu}
    (h : Tr vc n P Q m R F) (e : ∀ v, F v = G v) : Tr vc n P Q m R G := by
  intro σ v hn hp hk y hy
  obtain ⟨a, b, c, d⟩ := h σ v hn hp hk y hy
  exact ⟨a, b, c, by rw [← e]; exact d⟩

theorem Tr.when (c : Prop) [Decidable c] {P Q : VcpuState → Prop} {m : SMonad Unit Unit} {F : Vcpu → Vcpu}
    (h : c → Tr vc n P Q m () F) (hpq : ∀ s, P s → Q s) :
    Tr vc n P Q (NonDet.when c m : SMonad Unit Unit) () (if c then F else id) := by
  intro σ v hn hp hk y hy
  unfold NonDet.when at hy
  by_cases hc : c
  · rw [if_pos hc] at hy; rw [if_pos hc]; exact h hc σ v hn hp hk y hy
  · rw [if_neg hc] at hy; rw [if_neg hc]
    have : y = ((), σ) := pure_mem hy
    subst this
    exact ⟨rfl, rfl, hpq _ hp, hk⟩

/-- Composite of a per-element object rewrite over a list. -/
def FL {ι : Type} (F : ι → Vcpu → Vcpu) : List ι → Vcpu → Vcpu
  | [] => id
  | a :: t => FL F t ∘ F a

theorem Tr.mapMx {ι : Type} {Q : VcpuState → Prop} {f : ι → SMonad Unit Unit} {F : ι → Vcpu → Vcpu}
    (l : List ι) (h : ∀ a ∈ l, Tr vc n Q Q (f a) () (F a)) : Tr vc n Q Q (NonDet.mapMx f l : SMonad Unit Unit) () (FL F l) := by
  induction l with
  | nil => exact Tr.npure Q ()
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 : Tr vc n Q Q (NonDet.mapMx f t : SMonad Unit Unit) () (FL F t) :=
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact Tr.bind (m := f a) (f := fun _ => NonDet.mapMx f t) h1 h2

theorem Tr.mapM {ι : Type} {Q : VcpuState → Prop} {f : ι → SMonad Unit Unit} {F : ι → Vcpu → Vcpu}
    (l : List ι) (h : ∀ a ∈ l, Tr vc n Q Q (f a) () (F a)) :
    Tr vc n Q Q (NonDet.mapM f l : SMonad Unit (List Unit)) (l.map fun _ => ()) (FL F l) := by
  induction l with
  | nil => exact Tr.npure Q []
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 : Tr vc n Q Q (NonDet.mapM f t >>= fun bs => NonDet.pure (() :: bs) : SMonad Unit (List Unit))
        (() :: t.map fun _ => ()) (id ∘ FL F t) :=
      Tr.bind (m := NonDet.mapM f t) (f := fun bs => NonDet.pure (() :: bs)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
        (Tr.npure Q _)
    exact Tr.bind (m := f a) (f := fun b => NonDet.mapM f t >>= fun bs => NonDet.pure (b :: bs)) h1
      (Tr.congr h2 (by intro v; rfl))

theorem Tr.upd (P : VcpuState → Prop) (f : Vcpu → Vcpu) : Tr vc n P P (vcpuUpdate vc f : SMonad Unit Unit) () f := by
  intro σ v hn hp hk y hy
  unfold vcpuUpdate at hy
  obtain ⟨⟨vc1, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨hk1, e1⟩ := getVcpu_mem h1
  simp only at hk1 e1
  subst e1
  have hv : vc1 = v := by
    rw [hk] at hk1
    simp at hk1
    exact hk1.symm
  unfold setVcpu at h2
  obtain ⟨old, hold, rfl⟩ := setObject_memC h2
  subst hv
  exact ⟨rfl, rfl, hp, by simp [updHeap]⟩

theorem Tr.dmo {α : Type} {P Q : VcpuState → Prop} {r : α} {mop : NonDet MachineState α}
    (h : ∀ ms y, y ∈ (mop ms).1 → P ms.vcpuState → y.1 = r ∧ Q y.2.vcpuState) :
    Tr vc n P Q (doMachineOp mop : SMonad Unit α) r id := by
  intro σ v hn hp hk y hy
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem hy
  obtain ⟨h1, h2⟩ := h σ.machineState (y.1, ms') hm hp
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [e]
  · rw [e]; exact h2
  · rw [e]; exact hk

theorem mkp_dsb : MKp dsb := by unfold dsb; exact MKp.machineOpLift _

theorem tr_dsb (P : VcpuState → Prop) : Tr vc n P P (doMachineOp dsb : SMonad Unit Unit) () id :=
  Tr.dmo fun ms y hy hp => ⟨rfl, by rw [(mkp_dsb ms y hy).vcpu]; exact hp⟩

theorem tr_gets {α : Type} {P : VcpuState → Prop} (f : VcpuState → α) (k : α) (hP : ∀ s, P s → f s = k) :
    Tr vc n P P (doMachineOp (NonDet.gets fun ms : MachineState => f ms.vcpuState) : SMonad Unit α) k id :=
  Tr.dmo fun ms y hy hp => by
    have : y = (f ms.vcpuState, ms) := hy
    subst this
    exact ⟨hP _ hp, hp⟩

theorem tr_getLr {P : VcpuState → Prop} (i : Nat) (hi : i < 2 ^ 64) (k : Virq) (hP : ∀ s, P s → s.vcpuVgic.vgicLr i = k) :
    Tr vc n P P (doMachineOp (getGicVcpuCtrlLr (BitVec.ofNat 64 i)) : SMonad Unit Virq) k id :=
  Tr.dmo fun ms y hy hp => by
    unfold getGicVcpuCtrlLr at hy
    obtain ⟨z, hz, hy2⟩ := nbind_mem hy
    have hk := machineOpLift_keep _ ms z.1 z.2 hz
    have e : y = (z.2.vcpuState.vcpuVgic.vgicLr (unat (BitVec.ofNat 64 i)), z.2) := hy2
    have hu : unat (BitVec.ofNat 64 i) = i := by unfold unat; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi
    have hv : z.2.vcpuState = ms.vcpuState := hk.vcpu
    rw [e]
    simp only [hu, hv]
    exact ⟨hP _ hp, hp⟩

theorem tr_write (reg : VCPUReg) (val : Word) {vst0 : VcpuState} 
    (hr : ∀ r, r ≠ VCPUReg.vcpuRegCNTV_CTL → r ≠ VCPUReg.vcpuRegCNTKCTL_EL1 → r ≠ reg) :
    Tr vc n (SK vst0) (SK vst0) (doMachineOp (writeVCPUHardwareReg reg val) : SMonad Unit Unit) () id :=
  Tr.dmo fun ms y hy hp => by
    unfold writeVCPUHardwareReg at hy
    obtain ⟨z, hz, hy2⟩ := nbind_mem hy
    have hz' : z = ((), { ms with vcpuState := { ms.vcpuState with
        vcpuRegs := Function.update ms.vcpuState.vcpuRegs reg val } }) := hz
    have hk := machineOpLift_keep _ z.2 y.1 y.2 hy2
    refine ⟨rfl, ?_⟩
    rw [hk.vcpu, hz']
    refine ⟨fun r a b => ?_, hp.2⟩
    show Function.update ms.vcpuState.vcpuRegs reg val r = vst0.vcpuRegs r
    rw [Function.update_of_ne (hr r a b)]
    exact hp.1 r a b

theorem tr_checkExport {vst0 : VcpuState} :
    Tr vc n (SK vst0) (SK vst0) (doMachineOp checkExportArchTimer : SMonad Unit Unit) () id :=
  Tr.dmo fun ms y hy hp => by
    unfold checkExportArchTimer at hy
    obtain ⟨z, hz, hy2⟩ := nbind_mem hy
    have hz' : z = ((), { ms with vcpuState := { ms.vcpuState with
        vcpuRegs := Function.update ms.vcpuState.vcpuRegs .vcpuRegCNTKCTL_EL1 checkExportArchTimerVal } }) := hz
    have hk := machineOpLift_keep _ z.2 y.1 y.2 hy2
    refine ⟨rfl, ?_⟩
    rw [hk.vcpu, hz']
    refine ⟨fun r a b => ?_, hp.2⟩
    show Function.update ms.vcpuState.vcpuRegs .vcpuRegCNTKCTL_EL1 checkExportArchTimerVal r = vst0.vcpuRegs r
    rw [Function.update_of_ne b]
    exact hp.1 r a b

theorem tr_saveReg {P : VcpuState → Prop} (reg : VCPUReg) (k : Word) (hP : ∀ s, P s → s.vcpuRegs reg = k) :
    Tr vc n P P (vcpuSaveReg vc reg : SMonad Unit Unit) ()
      (fun v => { v with vcpuRegs := Function.update v.vcpuRegs reg k }) :=
  Tr.congr (by
    unfold vcpuSaveReg
    apply Tr.bind (tr_gets (fun s => s.vcpuRegs reg) k hP)
    exact Tr.upd P _) (by intro v; rfl)

theorem tr_nlr (P : VcpuState → Prop) :
    Tr vc n P P (NonDet.gets fun s : State Unit => s.archState.armGicvcpuNumlistregs : SMonad Unit Nat) n id := by
  intro σ v hn hp hk y hy
  have : y = (σ.archState.armGicvcpuNumlistregs, σ) := hy
  subst this
  exact ⟨hn, rfl, hp, hk⟩

theorem vcpu_eq_of (a b : Vcpu) (h1 : a.vcpuRegs = b.vcpuRegs) (h2 : a.vcpuVgic = b.vcpuVgic) (h3 : a.vcpuTcb = b.vcpuTcb)
    (h4 : a.vcpuVppiMasked = b.vcpuVppiMasked) (h5 : a.vcpuExt = b.vcpuExt) : a = b := by
  rcases a with ⟨⟨a1, a2⟩, a3, a4, a5⟩
  rcases b with ⟨⟨b1, b2⟩, b3, b4, b5⟩
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem gic_eq_of (a b : GicVcpuInterface) (h1 : a.vgicHcr = b.vgicHcr) (h2 : a.vgicVmcr = b.vgicVmcr)
    (h3 : a.vgicApr = b.vgicApr) (h4 : a.vgicLr = b.vgicLr) : a = b := by
  cases a; cases b; simp_all

/-- **Per-register save under `P`**, shorthand for the timer / control registers. -/
theorem tr_save {P : VcpuState → Prop} (reg : VCPUReg) (vst0 : VcpuState) (hP : ∀ s, P s → s.vcpuRegs reg = vst0.vcpuRegs reg) :
    Tr vc n P P (vcpuSaveReg vc reg : SMonad Unit Unit) ()
      (fun v => { v with vcpuRegs := Function.update v.vcpuRegs reg (vst0.vcpuRegs reg) }) := tr_saveReg reg _ hP

/-- `disableVirtTimer (some vc)` from the entry hardware state: saves the four timer registers, then writes the hardware. -/
theorem tr_dvt (vst0 : VcpuState) :
    Tr vc n (EQ vst0) (SK vst0) (disableVirtTimer (some vc) : SMonad Unit Unit) ()
      (fun v => { v with vcpuRegs := fun r => if r = .vcpuRegCNTV_CTL ∨ r = .vcpuRegCNTV_CVAL ∨ r = .vcpuRegCNTVOFF ∨
          r = .vcpuRegCNTKCTL_EL1 then vst0.vcpuRegs r else v.vcpuRegs r }) := by
  have hE : ∀ reg, Tr vc n (EQ vst0) (EQ vst0) (vcpuSaveReg vc reg : SMonad Unit Unit) ()
      (fun v => { v with vcpuRegs := Function.update v.vcpuRegs reg (vst0.vcpuRegs reg) }) :=
    fun reg => tr_save reg vst0 (fun s hs => by rw [hs])
  have hW : Tr vc n (EQ vst0) (SK vst0) (doMachineOp (writeVCPUHardwareReg .vcpuRegCNTV_CTL 0) : SMonad Unit Unit) () id :=
    (tr_write (vst0 := vst0) .vcpuRegCNTV_CTL 0 (fun r h _ => h)).weak (fun s h => EQ.sk h) (fun _ h => h)
  refine Tr.congr (by
    unfold disableVirtTimer
    apply Tr.bind (hE _)
    apply Tr.bind (hE _)
    apply Tr.bind (hE _)
    apply Tr.bind (hE _)
    apply Tr.bind hW
    exact tr_checkExport (vst0 := vst0)) (fun v => ?_)
  refine vcpu_eq_of _ _ ?_ rfl rfl rfl rfl
  funext r
  simp only [Function.comp, id, Function.update_apply]
  split_ifs <;> simp_all


/-- The LR save of index `i`. -/
def Flr (c : Nat → Virq) (i : Nat) (v : Vcpu) : Vcpu :=
  { v with vcpuVgic := { v.vcpuVgic with vgicLr := Function.update v.vcpuVgic.vgicLr i (c i) } }

/-- The register save of `r`. -/
def Fsv (c : VCPUReg → Word) (r : VCPUReg) (v : Vcpu) : Vcpu :=
  { v with vcpuRegs := Function.update v.vcpuRegs r (c r) }

theorem FL_lr (c : Nat → Virq) (l : List Nat) (v : Vcpu) :
    (FL (Flr c) l v).vcpuRegs = v.vcpuRegs ∧ (FL (Flr c) l v).vcpuVgic.vgicHcr = v.vcpuVgic.vgicHcr ∧
    (FL (Flr c) l v).vcpuVgic.vgicVmcr = v.vcpuVgic.vgicVmcr ∧ (FL (Flr c) l v).vcpuVgic.vgicApr = v.vcpuVgic.vgicApr ∧
    (FL (Flr c) l v).vcpuVgic.vgicLr = (fun i => if i ∈ l then c i else v.vcpuVgic.vgicLr i) ∧
    (FL (Flr c) l v).vcpuTcb = v.vcpuTcb ∧ (FL (Flr c) l v).vcpuVppiMasked = v.vcpuVppiMasked ∧
    (FL (Flr c) l v).vcpuExt = v.vcpuExt := by
  induction l generalizing v with
  | nil => simp [FL]
  | cons a t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (Flr c a v)
    simp only [FL, Function.comp] at *
    refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8⟩
    rw [h5]
    funext i
    simp only [Flr, Function.update_apply, List.mem_cons]
    split_ifs <;> simp_all

theorem FL_sv (c : VCPUReg → Word) (l : List VCPUReg) (v : Vcpu) :
    (FL (Fsv c) l v).vcpuRegs = (fun r => if r ∈ l then c r else v.vcpuRegs r) ∧ (FL (Fsv c) l v).vcpuVgic = v.vcpuVgic ∧
    (FL (Fsv c) l v).vcpuTcb = v.vcpuTcb ∧ (FL (Fsv c) l v).vcpuVppiMasked = v.vcpuVppiMasked ∧
    (FL (Fsv c) l v).vcpuExt = v.vcpuExt := by
  induction l generalizing v with
  | nil => simp [FL]
  | cons a t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (Fsv c a v)
    simp only [FL, Function.comp] at *
    refine ⟨?_, h2, h3, h4, h5⟩
    rw [h1]
    funext i
    simp only [Fsv, Function.update_apply, List.mem_cons]
    split_ifs <;> simp_all

theorem tr_lrLoop (vst0 : VcpuState) (hn : n ≤ 2 ^ 64) :
    Tr vc n (SK vst0) (SK vst0)
      (NonDet.mapM (fun vreg : Nat => (do
          let val ← doMachineOp (getGicVcpuCtrlLr (BitVec.ofNat 64 vreg))
          vgicUpdateLr vc vreg val : SMonad Unit Unit)) (List.range n) : SMonad Unit (List Unit))
      ((List.range n).map fun _ => ()) (FL (Flr vst0.vcpuVgic.vgicLr) (List.range n)) :=
  Tr.mapM (List.range n) fun i hi =>
    Tr.congr (by
      apply Tr.bind (tr_getLr i (lt_of_lt_of_le (List.mem_range.1 hi) hn) (vst0.vcpuVgic.vgicLr i) (fun s hs => by rw [hs.2]))
      unfold vgicUpdateLr vgicUpdate
      exact Tr.upd _ _) (by intro v; rfl)

theorem tr_range (vst0 : VcpuState) :
    Tr vc n (SK vst0) (SK vst0) (vcpuSaveRegRange vc vcpuRegSaveRangeStart vcpuRegSaveRangeEnd : SMonad Unit Unit) ()
      (FL (Fsv vst0.vcpuRegs) (VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd)) := by
  unfold vcpuSaveRegRange
  have hr : ∀ r ∈ VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd,
      r ≠ VCPUReg.vcpuRegCNTV_CTL ∧ r ≠ VCPUReg.vcpuRegCNTKCTL_EL1 := by decide
  exact Tr.mapMx _ fun r hr' => Tr.congr (tr_saveReg (P := SK vst0) r (vst0.vcpuRegs r)
    (fun s hs => hs.1 r (hr r hr').1 (hr r hr').2)) (fun v => rfl)


theorem uptoEnum_mem (r : VCPUReg) :
    r ∈ VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd ↔
      ¬ (r = .vcpuRegCNTV_CTL ∨ r = .vcpuRegCNTV_CVAL ∨ r = .vcpuRegCNTVOFF ∨ r = .vcpuRegCNTKCTL_EL1 ∨
        r = .vcpuRegSCTLR ∨ r = .vcpuRegCPACR ∨ r = .vcpuRegTCR) := by
  cases r <;> decide

/-- The active block of `vcpuSave`: `SCTLR`, the hardware `hcr`, and `disableVirtTimer`. -/
theorem tr_blockA (vst0 : VcpuState) :
    Tr vc n (EQ vst0) (SK vst0) (do
        vcpuSaveReg vc .vcpuRegSCTLR
        let hcr ← doMachineOp getGicVcpuCtrlHcr
        vgicUpdate vc fun vgic => { vgic with vgicHcr := hcr }
        disableVirtTimer (some vc) : SMonad Unit Unit) ()
      (fun v => { v with
        vcpuRegs := fun r => if r = .vcpuRegSCTLR ∨ r = .vcpuRegCNTV_CTL ∨ r = .vcpuRegCNTV_CVAL ∨ r = .vcpuRegCNTVOFF ∨
          r = .vcpuRegCNTKCTL_EL1 then vst0.vcpuRegs r else v.vcpuRegs r,
        vcpuVgic := { v.vcpuVgic with vgicHcr := vst0.vcpuVgic.vgicHcr } }) := by
  refine Tr.congr (by
    apply Tr.bind (tr_save .vcpuRegSCTLR vst0 (fun s hs => by rw [hs]))
    apply Tr.bind (tr_gets (fun s => s.vcpuVgic.vgicHcr) vst0.vcpuVgic.vgicHcr (fun s hs => by rw [hs]))
    apply Tr.bind (Tr.upd _ _)
    exact tr_dvt vst0) (fun v => ?_)
  refine vcpu_eq_of _ _ ?_ rfl rfl rfl rfl
  funext r
  simp only [Function.comp, Function.update_apply]
  split_ifs <;> simp_all

/-- The second active block: `CPACR` and `TCR`. -/
theorem tr_blockB (vst0 : VcpuState) :
    Tr vc n (SK vst0) (SK vst0) (do
        vcpuSaveReg vc .vcpuRegCPACR
        vcpuSaveReg vc .vcpuRegTCR : SMonad Unit Unit) ()
      (fun v => { v with vcpuRegs := fun r => if r = .vcpuRegCPACR ∨ r = .vcpuRegTCR then vst0.vcpuRegs r else v.vcpuRegs r }) := by
  refine Tr.congr (by
    apply Tr.bind (tr_save .vcpuRegCPACR vst0 (fun s hs => hs.1 _ (by decide) (by decide)))
    exact tr_save .vcpuRegTCR vst0 (fun s hs => hs.1 _ (by decide) (by decide))) (fun v => ?_)
  refine vcpu_eq_of _ _ ?_ rfl rfl rfl rfl
  funext r
  simp only [Function.comp, Function.update_apply]
  split_ifs <;> simp_all


/-- A GIC interface from its four fields. -/
def gicOf (h m a : Word32) (l : Nat → Virq) : GicVcpuInterface :=
  { vgicHcr := h, vgicVmcr := m, vgicApr := a, vgicLr := l }

theorem tr_vcpuSave (vst0 : VcpuState) (active : Bool) (hn : n ≤ 2 ^ 64) :
    Tr vc n (EQ vst0) (SK vst0) (vcpuSave (some (vc, active)) : SMonad Unit Unit) ()
      (fun v => { v with
        vcpuRegs := (fun r => if active = false ∧ vcpuRegSavedWhenDisabled r = true then v.vcpuRegs r else vst0.vcpuRegs r),
        vcpuVgic := gicOf (if active = true then vst0.vcpuVgic.vgicHcr else v.vcpuVgic.vgicHcr) vst0.vcpuVgic.vgicVmcr
          vst0.vcpuVgic.vgicApr (fun i => if i < n then vst0.vcpuVgic.vgicLr i else v.vcpuVgic.vgicLr i) }) := by
  refine Tr.congr (by
    unfold vcpuSave
    apply Tr.bind (tr_dsb _)
    apply Tr.bind (Tr.when (active = true) (fun _ => tr_blockA vst0) (fun s h => EQ.sk h))
    apply Tr.bind (tr_gets (fun s => s.vcpuVgic.vgicVmcr) vst0.vcpuVgic.vgicVmcr (fun s hs => by rw [hs.2]))
    apply Tr.bind (Tr.upd _ _)
    apply Tr.bind (tr_gets (fun s => s.vcpuVgic.vgicApr) vst0.vcpuVgic.vgicApr (fun s hs => by rw [hs.2]))
    apply Tr.bind (Tr.upd _ _)
    apply Tr.bind (tr_nlr _)
    apply Tr.bind (Tr.pure _ _)
    apply Tr.bind (tr_lrLoop vst0 hn)
    apply Tr.bind (Tr.when (active = true) (fun _ => tr_blockB vst0) (fun s h => h))
    exact tr_range vst0) (fun v => ?_)
  refine vcpu_eq_of _ _ ?_ ?_ ?_ ?_ ?_
  · funext r
    cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv, uptoEnum_mem, vcpuRegSavedWhenDisabled] <;> cases r <;> simp
  · refine gic_eq_of _ _ ?_ ?_ ?_ ?_
    · cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv]
    · cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv]
    · cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv]
    · funext i
      cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv, List.mem_range]
  all_goals cases active <;> simp [gicOf, Function.comp, FL_lr, FL_sv]

/-- Machine-only steps: the object heap and the arch state are kept. -/
def DMO (m : SMonad Unit Unit) : Prop :=
  ∀ σ : State Unit, ∀ y ∈ (m σ).1, y.2.kheap = σ.kheap ∧ y.2.archState = σ.archState

theorem DMO.bind {m : SMonad Unit Unit} {f : Unit → SMonad Unit Unit} (h1 : DMO m) (h2 : ∀ a, DMO (f a)) :
    DMO (m >>= f) := by
  intro σ y hy
  obtain ⟨z, hz, hy2⟩ := bind_mem hy
  obtain ⟨a, b⟩ := h1 σ z hz
  obtain ⟨c, d⟩ := h2 z.1 z.2 y hy2
  exact ⟨c.trans a, d.trans b⟩

theorem DMO.pure : DMO (Pure.pure () : SMonad Unit Unit) := by
  intro σ y hy
  have : y = ((), σ) := pure_mem hy
  subst this; exact ⟨rfl, rfl⟩

theorem DMO.dmo (mop : NonDet MachineState Unit) : DMO (doMachineOp mop : SMonad Unit Unit) := by
  intro σ y hy
  obtain ⟨ms', e, -⟩ := doMachineOp_mem hy
  rw [e]; exact ⟨rfl, rfl⟩

theorem dmo_disable : DMO (vcpuDisable none : SMonad Unit Unit) := by
  unfold vcpuDisable disableVirtTimer
  repeat' first
    | exact DMO.dmo _
    | exact DMO.pure
    | apply DMO.bind
    | intro _
    | dsimp only

theorem inv_out {σ : State Unit} {y : Unit × State Unit} (hy : y ∈ (vcpuInvalidateActive σ).1) :
    y.2.kheap = σ.kheap ∧ y.2.archState = { σ.archState with armCurrentVcpu := none } := by
  unfold vcpuInvalidateActive at hy
  obtain ⟨⟨c, s1⟩, g1, g2⟩ := bind_mem hy
  have e1 : (c, s1) = (σ.archState.armCurrentVcpu, σ) := g1
  obtain ⟨hc, hs1⟩ := Prod.mk.inj e1
  subst hs1
  subst hc
  dsimp only at g2
  have key : ∃ s2 : State Unit, (s2.kheap = s1.kheap ∧ s2.archState = s1.archState) ∧
      y ∈ ((NonDet.modify fun s : State Unit => { s with archState := { s.archState with armCurrentVcpu := none } } :
        SMonad Unit Unit) s2).1 := by
    rcases hcur : s1.archState.armCurrentVcpu with _ | ⟨p, _ | _⟩
    · simp only [hcur] at g2
      exact ⟨s1, ⟨rfl, rfl⟩, g2⟩
    · simp only [hcur] at g2
      exact ⟨s1, ⟨rfl, rfl⟩, g2⟩
    · simp only [hcur] at g2
      obtain ⟨z, hz, h⟩ := bind_mem g2
      exact ⟨z.2, dmo_disable s1 z hz, h⟩
  obtain ⟨s2, hs2, hm⟩ := key
  have hy' : y = ((), { s2 with archState := { s2.archState with armCurrentVcpu := none } }) := hm
  rw [hy']
  exact ⟨hs2.1, by rw [hs2.2]⟩


theorem dmo_kheap {α : Type} {mop : NonDet MachineState α} {σ : State Unit} {y : α × State Unit}
    (h : y ∈ ((doMachineOp mop : SMonad Unit α) σ).1) : y.2.kheap = σ.kheap := by
  obtain ⟨ms', e, -⟩ := doMachineOp_mem h
  rw [e]

/-- A `vcpuSave` outcome needs the VCPU object (its first object access is `vgicUpdate`). -/
theorem vcpuSave_obj {σ : State Unit} {b : Bool} {y : Unit × State Unit}
    (hy : y ∈ ((vcpuSave (some (vc, b)) : SMonad Unit Unit) σ).1) : ∃ v0, σ.kheap vc = some (.archObj (.vcpu v0)) := by
  unfold vcpuSave at hy
  obtain ⟨⟨u1, s1⟩, a1, a2⟩ := bind_mem hy
  have e1 : s1.kheap = σ.kheap := dmo_kheap a1
  obtain ⟨⟨u2, s2⟩, b1, b2⟩ := bind_mem a2
  obtain ⟨⟨vm, s3⟩, c1, c2⟩ := bind_mem b2
  have e3 : s3.kheap = s2.kheap := dmo_kheap c1
  obtain ⟨⟨u4, s4⟩, d1, d2⟩ := bind_mem c2
  unfold vgicUpdate vcpuUpdate at d1
  obtain ⟨⟨vcx, s5⟩, g1, g2⟩ := bind_mem d1
  obtain ⟨hk5, -⟩ := getVcpu_mem g1
  simp only at hk5
  by_cases ha : b = true
  · unfold NonDet.when at b1
    rw [if_pos (by simpa using ha)] at b1
    obtain ⟨⟨w, t1⟩, f1, f2⟩ := bind_mem b1
    unfold vcpuSaveReg vcpuUpdate at f1
    obtain ⟨⟨r, t0⟩, h1, h2⟩ := bind_mem f1
    obtain ⟨⟨vcy, t2⟩, i1, i2⟩ := bind_mem h2
    obtain ⟨hk2, -⟩ := getVcpu_mem i1
    simp only at hk2
    have e0 : t0.kheap = s1.kheap := dmo_kheap h1
    exact ⟨_, by rw [← e1, ← e0]; exact hk2⟩
  · unfold NonDet.when at b1
    rw [if_neg (by simpa using ha)] at b1
    have : (u2, s2) = ((), s1) := pure_mem b1
    obtain ⟨-, hs2⟩ := Prod.mk.inj this
    exact ⟨_, by rw [← e1, ← hs2, ← e3]; exact hk5⟩

theorem fl4VcpuFlush_view (vc : ObjRef) : FlushViewOk vc := by
  intro σ hn64 x hx
  unfold fl4VcpuFlush at hx
  obtain ⟨⟨cur, s1⟩, h1, h2⟩ := bind_mem hx
  have e1 : (cur, s1) = (σ.archState.armCurrentVcpu, σ) := h1
  obtain ⟨hc, hs1⟩ := Prod.mk.inj e1
  have h2' : x ∈ ((NonDet.when (σ.archState.armCurrentVcpu.map Prod.fst = some vc) vcpuFlush : SMonad Unit Unit) σ).1 := by
    rw [← hc, ← hs1]; exact h2
  unfold NonDet.when at h2'
  by_cases hm : σ.archState.armCurrentVcpu.map Prod.fst = some vc
  swap
  · rw [if_neg hm] at h2'
    have : x = ((), σ) := pure_mem h2'
    subst this
    exact ⟨FlushRel.refl _ _, fun y => ⟨rfl, rfl, rfl⟩⟩
  rw [if_pos hm] at h2'
  obtain ⟨b, hb⟩ : ∃ b, σ.archState.armCurrentVcpu = some (vc, b) := by
    rcases hcur : σ.archState.armCurrentVcpu with _ | ⟨p, b⟩
    · rw [hcur] at hm; simp at hm
    · rw [hcur] at hm; simp at hm; subst hm; exact ⟨b, rfl⟩
  have hrel := frm_vcpuFlush vc σ (Or.inr ⟨b, hb⟩) x h2'
  refine ⟨hrel.1, fun y => ?_⟩
  unfold vcpuFlush at h2'
  obtain ⟨⟨c2, s2⟩, g1, g2⟩ := bind_mem h2'
  have e2 : (c2, s2) = (σ.archState.armCurrentVcpu, σ) := g1
  obtain ⟨hc2, hs2⟩ := Prod.mk.inj e2
  rw [hs2] at g2
  simp only [hc2, hb] at g2
  unfold NonDet.when at g2
  rw [if_pos (by simp)] at g2
  obtain ⟨⟨u, s3⟩, hs, hi⟩ := bind_mem g2
  obtain ⟨v0, hk0⟩ := vcpuSave_obj hs
  have T := tr_vcpuSave (vc := vc) (n := σ.archState.armGicvcpuNumlistregs) σ.machineState.vcpuState b hn64 σ v0 rfl rfl hk0
    ((), s3) hs
  obtain ⟨-, Ta, -, Tk⟩ := T
  simp only at Ta Tk
  obtain ⟨Ik, Ia⟩ := inv_out hi
  have hxa : x.2.archState = { σ.archState with armCurrentVcpu := none } := by rw [Ia, Ta]
  have hxk : x.2.kheap vc = s3.kheap vc := by rw [Ik]
  by_cases hy : y = vc
  · subst hy
    have hnl : σ.archState.armGicvcpuNumlistregs = x.2.archState.armGicvcpuNumlistregs := by rw [hxa]
    have hc1 : curVcpuOf σ.archState.armCurrentVcpu y = some b := by simp [curVcpuOf, hb]
    have hc2 : curVcpuOf x.2.archState.armCurrentVcpu y = none := by simp [curVcpuOf, hxa]
    refine ⟨hnl, ?_, ?_⟩
    · rw [← hnl]
      simp only [vcpuAt, hxk, Tk, hk0, vcpuExtraLrs, gicOf]
      refine congrArg some ?_
      funext r
      split_ifs <;> first | rfl | omega
    · rw [hc1, hc2, ← hnl]
      simp only [vcpuAt, hxk, Tk, hk0, vcpuOfState, vcpuMask, gicOf]
      refine congrArg some (vcpu_eq_of _ _ ?_ ?_ rfl rfl rfl)
      · funext r
        cases b <;> simp
      · refine gic_eq_of _ _ ?_ rfl rfl ?_
        · cases b <;> simp
        · funext r
          have hh : x.2.archState.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs := hnl.symm
          by_cases h : r < σ.archState.armGicvcpuNumlistregs
          · have h' : ¬ r ≥ σ.archState.armGicvcpuNumlistregs := by omega
            simp [hh, h, h']
          · have h' : r ≥ σ.archState.armGicvcpuNumlistregs := by omega
            simp [hh, h, h']
  · have hnl : σ.archState.armGicvcpuNumlistregs = x.2.archState.armGicvcpuNumlistregs := by rw [hxa]
    have hkk : x.2.kheap y = σ.kheap y := hrel.1.kheap y hy
    have hva : vcpuAt x.2 y = vcpuAt σ y := by simp [vcpuAt, hkk]
    have c1 : curVcpuOf σ.archState.armCurrentVcpu y = none := by simp [curVcpuOf, hb, hy]
    have c2' : curVcpuOf x.2.archState.armCurrentVcpu y = none := by simp [curVcpuOf, hxa]
    refine ⟨hnl, ?_, ?_⟩
    · rw [hva, ← hnl]
    · rw [c1, c2', hva, ← hnl]
      exact vcpuOfState_none _ _ _ _

end

end

end Fl4ProofsA64.P4
