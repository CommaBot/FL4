/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V2b: restoring, disabling and switching the VCPU** (l4v `vcpu_switch_reads_respects`).
[S] `VTimerSt st`: both runs have the same IRQ state `st` of the virtual timer interrupt (`restore_virt_timer` reads it). Premise: the
VCPUs involved are readable. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuOps
import Fl4ProofsA64.P4.ConfTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L} {vr : ObjRef} {Inv : State DetExt → Prop}

/-- A machine operation that maps the hardware VCPU state by `F` and otherwise touches only the opaque rest. -/
def HwF {α : Type} (F : VcpuState → VcpuState) (m : MachineMonad α) : Prop :=
  ∀ ms, ∀ w ∈ (m ms).1, ∃ mr, w.2 = { ms with vcpuState := F ms.vcpuState, machineStateRest := mr }

/-- `F` keeps two hardware states agreeing. -/
def VPres (F : VcpuState → VcpuState) : Prop := ∀ en n a b, VstAgree en n a b → VstAgree en n (F a) (F b)

theorem HwF.bind {α β : Type} {F G : VcpuState → VcpuState} {a : MachineMonad α} {b : α → MachineMonad β} (ha : HwF F a)
    (hb : ∀ x, HwF G (b x)) : HwF (fun v => G (F v)) (a >>= b) := fun ms w h => by
  obtain ⟨z, h1, h2⟩ := nbind_mem h
  obtain ⟨m1, e1⟩ := ha ms z h1
  obtain ⟨m2, e2⟩ := hb z.1 z.2 w h2
  exact ⟨m2, by rw [e2, e1]⟩

theorem HwF.lift (f : MachineRestMonad Unit) : HwF (fun v => v) (machineOpLift f) := fun ms w h => by
  obtain ⟨mr, e⟩ := machineOpLift_rest f (show (w.1, w.2) ∈ _ from h)
  exact ⟨mr, by rw [e]⟩

theorem HwF.set (F : VcpuState → VcpuState) (f : MachineRestMonad Unit) :
    HwF F (NonDet.modify (fun ms : MachineState => { ms with vcpuState := F ms.vcpuState }) >>= fun _ => machineOpLift f) :=
  fun ms w h => by
    obtain ⟨z, h1, h2⟩ := nbind_mem h
    have e1 : z = ((), { ms with vcpuState := F ms.vcpuState }) := h1
    obtain ⟨mr, e⟩ := machineOpLift_rest f (show (w.1, w.2) ∈ (machineOpLift f z.2).1 from h2)
    exact ⟨mr, by rw [e, e1]⟩

theorem VPres.reg (r : VCPUReg) (g : Word → Word) :
    VPres (fun w => { w with vcpuRegs := Function.update w.vcpuRegs r (g (w.vcpuRegs r)) }) := fun _ _ a b q =>
  ⟨fun r' c => by
    by_cases e : r' = r
    · subst e; simp [q.1 _ c]
    · simp [Function.update_of_ne e]; exact q.1 r' c, q.2⟩

/-- Inv does not look at the machine state. -/
abbrev MachInd (Inv : State DetExt → Prop) : Prop := ∀ σ ms, Inv σ → Inv { σ with machineState := ms }

theorem RrK.hw (hM : MachInd Inv) {F : VcpuState → VcpuState} {m : MachineMonad Unit} (hm : HwF F m) (hF : VPres F) :
    RrK aag l Inv (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨ms, e1, h1⟩ := doMachineOp_mem hx
  obtain ⟨mt, e2, h2⟩ := doMachineOp_mem hy
  obtain ⟨m1, w1⟩ := hm _ _ h1
  obtain ⟨m2, w2⟩ := hm _ _ h2
  dsimp only at w1 w2
  have ex : x.2 = restSet (vstSet F s) m1 := by rw [e1, w1]; rfl
  have ey : y.2 = restSet (vstSet F t) m2 := by rw [e2, w2]; rfl
  have hI' : ReadsEquiv aag (vstSet F s) (vstSet F t) := { hI with states := fun d hd => StatesEquivFor.vstSet (hI.states d hd) hF }
  have hA' : AffectsEquiv aag l (vstSet F s) (vstSet F t) := fun hc => StatesEquivFor.vstSet (hA hc) hF
  refine ⟨rfl, ?_, ?_, e1 ▸ hM s ms hs, e2 ▸ hM t mt ht⟩
  · rw [ex, ey]; exact hI'.restSet m1 m2
  · rw [ex, ey]; exact hA'.restSet m1 m2

theorem getVcpu_rrk (hc : aag.canRead vr) : RrK aag l Inv (getVcpu vr : SMonad DetExt Vcpu) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨ks, es⟩ := getVcpu_mem hx
  obtain ⟨kt, et⟩ := getVcpu_mem hy
  rw [← kheap_eq_of_obs hI hA (Or.inl hc), ks] at kt
  injection kt with kt; injection kt with kt; injection kt with kt
  rw [es, et]; exact ⟨kt, hI, hA, hs, ht⟩

theorem restoreReg_rrk (hM : MachInd Inv) (hc : aag.canRead vr) (reg : VCPUReg) :
    RrK aag l Inv (vcpuRestoreReg vr reg : SMonad DetExt Unit) :=
  RrK.bind (getVcpu_rrk hc) (fun g => RrK.hw hM (HwF.set _ _) (VPres.reg reg (fun _ => g.vcpuRegs reg)))

theorem HwF.pure {α : Type} (x : α) : HwF (fun v => v) (Pure.pure x : MachineMonad α) := fun ms w h => by
  obtain rfl : w = (x, ms) := h
  exact ⟨ms.machineStateRest, rfl⟩

theorem HwF.mapM {α β : Type} {f : α → MachineMonad β} {G : α → VcpuState → VcpuState} (h : ∀ a, HwF (G a) (f a)) :
    ∀ l : List α, HwF (fun v => l.foldl (fun v a => G a v) v) (NonDet.mapM f l)
  | [] => HwF.pure []
  | a :: r => HwF.bind (h a) (fun _ => HwF.bind (HwF.mapM h r) (fun _ => HwF.pure _))

theorem VPres.foldl {α : Type} {G : α → VcpuState → VcpuState} (h : ∀ a, VPres (G a)) :
    ∀ l : List α, VPres (fun v => l.foldl (fun v a => G a v) v)
  | [] => fun _ _ _ _ q => q
  | a :: r => fun en n x y q => VPres.foldl h r en n _ _ (h a en n x y q)

theorem numLr_rrk (hc : aag.canRead vr) : RrK aag l Inv (NonDet.gets fun s : State DetExt => s.archState.armGicvcpuNumlistregs) := by
  intro s t hI hA hs ht x hx y hy
  obtain rfl : x = (s.archState.armGicvcpuNumlistregs, s) := hx
  obtain rfl : y = (t.archState.armGicvcpuNumlistregs, t) := hy
  exact ⟨((hI.states (aag.objAbs vr) hc).hyp vr rfl).1, hI, hA, hs, ht⟩

/-- [S] The IRQ state of the virtual timer interrupt is `st` (the same `st` in both runs). -/
abbrev VTimerSt (st : IrqState) (s : State DetExt) : Prop := s.interruptStates irqVTimerEvent = st

theorem mask_rrk (hM : MachInd Inv) (b : Bool) (irq : Irq) : RrK aag l Inv (doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have r := doMachineOp_mask_rr aag l hI hA b irq hx hy
  obtain ⟨ms, e1, _⟩ := doMachineOp_mem hx
  obtain ⟨mt, e2, _⟩ := doMachineOp_mem hy
  exact ⟨rfl, r.1, r.2, e1 ▸ hM s ms hs, e2 ▸ hM t mt ht⟩

theorem restoreVirtTimer_rrk (hc : aag.canRead vr) (st : IrqState) :
    RrK aag l (VTimerSt st) (restoreVirtTimer vr : SMonad DetExt Unit) := by
  have hM : MachInd (VTimerSt st) := fun _ _ h => h
  have act : RrK aag l (VTimerSt st) (isIrqActive irqVTimerEvent : SMonad DetExt Bool) := fun s t hI hA hs ht x hx y hy => by
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    obtain rfl : a = (s.interruptStates irqVTimerEvent, s) := ha
    obtain rfl : b = (t.interruptStates irqVTimerEvent, t) := hb
    obtain rfl : x = (decide (s.interruptStates irqVTimerEvent ≠ .irqInactive), s) := hx1
    obtain rfl : y = (decide (t.interruptStates irqVTimerEvent ≠ .irqInactive), t) := hy1
    exact ⟨by rw [hs, ht], hI, hA, hs, ht⟩
  exact RrK.bind (restoreReg_rrk hM hc _) (fun _ => RrK.bind (restoreReg_rrk hM hc _) (fun _ =>
    RrK.bind (restoreReg_rrk hM hc _) (fun _ => RrK.bind (getVcpu_rrk hc) (fun _ => RrK.bindPure _
    (RrK.bind act (fun _ => RrK.bind (RrK.when (fun _ => mask_rrk hM _ _)) (fun _ => restoreReg_rrk hM hc _)))))))

abbrev gicHcrSet (w : Word32) (v : VcpuState) : VcpuState := { v with vcpuVgic := { v.vcpuVgic with vgicHcr := w } }
abbrev regSet (r : VCPUReg) (g : Word → Word) (v : VcpuState) : VcpuState :=
  { v with vcpuRegs := Function.update v.vcpuRegs r (g (v.vcpuRegs r)) }

abbrev lrSet (p : Nat × Word) (v : VcpuState) : VcpuState :=
  { v with vcpuVgic := { v.vcpuVgic with vgicLr := Function.update v.vcpuVgic.vgicLr (unat (BitVec.ofNat 64 p.1)) p.2 } }

theorem lrSet_pres (p : Nat × Word) : VPres (lrSet p) := fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => by
  show Function.update _ _ _ r = Function.update _ _ _ r
  simp only [Function.update_apply]; split <;> [rfl; exact h.2.2.2.2 r hr]⟩

theorem hwHcr (w : Word32) : HwF (gicHcrSet w) (setGicVcpuCtrlHcr w) := HwF.set _ _

theorem vcpuEnable_rrk (hc : aag.canRead vr) (st : IrqState) : RrK aag l (VTimerSt st) (vcpuEnable vr : SMonad DetExt Unit) := by
  have hM : MachInd (VTimerSt st) := fun _ _ h => h
  exact RrK.bind (restoreReg_rrk hM hc _) (fun _ => RrK.bind (restoreReg_rrk hM hc _) (fun _ => RrK.bind (getVcpu_rrk hc) (fun _ =>
    RrK.bind (RrK.hw hM (HwF.bind (HwF.lift _) (fun _ => HwF.bind (HwF.lift _) (fun _ => hwHcr _)))
      (fun _ _ _ _ q => ⟨q.1, fun _ => rfl, q.2.2⟩)) (fun _ =>
    RrK.bind (restoreReg_rrk hM hc _) (fun _ => restoreVirtTimer_rrk hc st)))))

/-- **`vcpuRestore`** (GIC interface, registers, enable) of a readable VCPU, up to setting it current. -/
theorem vcpuRestore_rrk (hc : aag.canRead vr) (st : IrqState) : RrK aag l (VTimerSt st) (vcpuRestore vr : SMonad DetExt Unit) := by
  have hM : MachInd (VTimerSt st) := fun _ _ h => h
  refine RrK.bind (RrK.hw hM (hwHcr 0) (fun _ _ _ _ q => ⟨q.1, fun _ => rfl, q.2.2⟩)) (fun _ =>
    RrK.bind (RrK.hw hM (HwF.lift _) (fun _ _ _ _ q => q)) (fun _ => RrK.bind (getVcpu_rrk hc) (fun g =>
    RrK.bindPure _ (RrK.bind (numLr_rrk hc) (fun num => RrK.bindPure _ (RrK.bind (RrK.hw hM
      (HwF.bind (HwF.set (fun v => { v with vcpuVgic := { v.vcpuVgic with vgicVmcr := g.vcpuVgic.vgicVmcr } }) _) (fun _ =>
        HwF.bind (HwF.set (fun v => { v with vcpuVgic := { v.vcpuVgic with vgicApr := g.vcpuVgic.vgicApr } }) _) (fun _ => HwF.bind
        (HwF.mapM (G := lrSet) (fun _ => HwF.set _ _) _)
        (fun _ => HwF.pure ()))))
      (fun en n a b q => VPres.foldl lrSet_pres _ en n _ _
        ⟨q.1, q.2.1, rfl, rfl, q.2.2.2.2⟩))
    (fun _ => RrK.bind (RrK.mapMx _ (fun reg _ => restoreReg_rrk hM hc reg)) (fun _ => vcpuEnable_rrk hc st))))))))

/-- Turning VCPU mode off on the hardware (the compound block of `vcpuDisable`). -/
theorem nativeMode_rrk (hM : MachInd Inv) : RrK aag l Inv (doMachineOp (do
    setGicVcpuCtrlHcr 0; dsb; setSCTLR sctlrDefault; writeTCR tcrEL1Native; setHCR hcrNative; isb; enableFpuEL01) :
    SMonad DetExt Unit) :=
  RrK.hw hM (HwF.bind (hwHcr 0) (fun _ => HwF.bind (HwF.lift _) (fun _ =>
    HwF.bind (HwF.set (regSet .vcpuRegSCTLR (fun _ => setSCTLRVal sctlrDefault)) _) (fun _ =>
    HwF.bind (HwF.set (regSet .vcpuRegTCR (fun _ => writeTCRVal tcrEL1Native)) _) (fun _ =>
    HwF.bind (HwF.lift _) (fun _ => HwF.bind (HwF.lift _) (fun _ => HwF.set (regSet .vcpuRegCPACR enableFpuEL01Val) _)))))))
    (fun en n _ _ q => VPres.reg .vcpuRegCPACR enableFpuEL01Val en n _ _ (VPres.reg .vcpuRegTCR (fun _ => writeTCRVal tcrEL1Native) en n _ _
      (VPres.reg .vcpuRegSCTLR (fun _ => setSCTLRVal sctlrDefault) en n _ _ ⟨q.1, fun _ => rfl, q.2.2⟩)))

theorem vcpuDisable_some_rrk (hc : aag.canRead vr) (n : Nat) :
    RrK aag l (CurVcpu vr true n) (vcpuDisable (some vr) : SMonad DetExt Unit) := by
  have hM : MachInd (CurVcpu vr true n) := fun _ _ h => h
  have sv : ∀ reg, RrK aag l (CurVcpu vr true n) (vcpuSaveReg vr reg : SMonad DetExt Unit) :=
    fun reg => vcpuSaveReg_rrk hc reg (fun h => h.2 rfl)
  exact RrK.bind (RrK.rest _) (fun _ => RrK.bind (RrK.hwGets hc (fun v => v.vcpuVgic.vgicHcr) (fun _ _ q => q.2.1 rfl)) (fun _ =>
    RrK.bind (RrK.update hc _) (fun _ => RrK.bind (sv _) (fun _ => RrK.bind (sv _) (fun _ => RrK.bind (sv _) (fun _ =>
    RrK.bind (nativeMode_rrk hM) (fun _ => RrK.bind (disableVirtTimer_rrk hc) (fun _ => mask_rrk hM _ _))))))))

theorem vcpuDisable_none_rrk (hM : MachInd Inv) : RrK aag l Inv (vcpuDisable none : SMonad DetExt Unit) := by
  have reg : ∀ r v, VPres (regSet r (fun _ => v)) := fun r v => VPres.reg r (fun _ => v)
  have off : RrK aag l Inv (doMachineOp (writeVCPUHardwareReg .vcpuRegCNTV_CTL 0) : SMonad DetExt Unit) :=
    RrK.hw hM (HwF.set (regSet .vcpuRegCNTV_CTL (fun _ => 0)) _) (reg _ _)
  have exp : RrK aag l Inv (doMachineOp checkExportArchTimer : SMonad DetExt Unit) :=
    RrK.hw hM (HwF.set (regSet .vcpuRegCNTKCTL_EL1 (fun _ => checkExportArchTimerVal)) _) (reg _ _)
  have bar : RrK aag l Inv (doMachineOp dsb : SMonad DetExt Unit) := RrK.hw hM (HwF.lift _) (fun _ _ _ _ q => q)
  unfold vcpuDisable disableVirtTimer
  dsimp only
  repeat' first
    | exact mask_rrk hM _ _
    | exact nativeMode_rrk hM
    | exact off
    | exact exp
    | exact bar
    | exact RrK.pure _
    | refine RrK.bindPure _ ?_
    | refine RrK.bind ?_ (fun _ => ?_)

/-- Both runs set the same current VCPU, one that is current already (and not more enabled than before), or none. -/
theorem StatesEquivFor.setCurV {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (c : Option (ObjRef × Bool))
    (hc : ∀ x e', curVcpuOf c x = some e' → ∃ e, curVcpuOf s.archState.armCurrentVcpu x = some e ∧ (e' = true → e = true)) :
    StatesEquivFor P Q R S { s with archState := { s.archState with armCurrentVcpu := c } }
      { t with archState := { t.archState with armCurrentVcpu := c } } :=
  { h with
    kheap := h.kheap
    machine := h.machine
    asids := h.asids
    hyp := fun x hx => by
      obtain ⟨a, b, d⟩ := h.hyp x hx
      refine ⟨a, rfl, ?_⟩
      have ev : vcpuAt t x = vcpuAt s x := by
        have e : s.kheap x = t.kheap x := h.kheap x hx
        simp only [vcpuAt, e]
      show vcpuOfState s.machineState.vcpuState (curVcpuOf c x) s.archState.armGicvcpuNumlistregs (vcpuAt s x) =
        vcpuOfState t.machineState.vcpuState (curVcpuOf c x) t.archState.armGicvcpuNumlistregs (vcpuAt t x)
      unfold hwVcpuOf at d
      rw [← a, ← b, ev] at d
      rw [← a, ev]
      cases hv : vcpuAt s x with
      | none => rfl
      | some v =>
        cases hn : curVcpuOf c x with
        | none => rfl
        | some e' =>
          obtain ⟨e, he, hi⟩ := hc x e' hn
          rw [hv, he] at d
          have q := (vcpuOfState_eq_iff _ _ _ _ v).1 d
          exact (vcpuOfState_eq_iff _ _ _ _ v).2
            ⟨fun r k => q.1 r (fun w => k ⟨w.1, fun z => w.2 (hi z)⟩), fun z => q.2.1 (hi z), q.2.2⟩
    fpu := h.fpu }

/-- A step that keeps the current VCPU, then both runs set `c`. -/
theorem thenSetCur {en : Bool} {c : Option (ObjRef × Bool)} {m : SMonad DetExt Unit}
    (hm : RrK aag l (fun s => s.archState.armCurrentVcpu = some (vr, en)) m)
    (hc : ∀ x e', curVcpuOf c x = some e' → ∃ e, curVcpuOf (some (vr, en)) x = some e ∧ (e' = true → e = true))
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : s.archState.armCurrentVcpu = some (vr, en))
    (ht : t.archState.armCurrentVcpu = some (vr, en)) {x y : Unit × State DetExt}
    (hx : x ∈ ((m >>= fun _ => NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := c } }) s).1)
    (hy : y ∈ ((m >>= fun _ => NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := c } }) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨_, hI', hA', ha2, _⟩ := hm s t hI hA hs ht a ha b hb
  obtain rfl : x = ((), { a.2 with archState := { a.2.archState with armCurrentVcpu := c } }) := hx1
  obtain rfl : y = ((), { b.2 with archState := { b.2.archState with armCurrentVcpu := c } }) := hy1
  have k : ∀ z e', curVcpuOf c z = some e' → ∃ e, curVcpuOf a.2.archState.armCurrentVcpu z = some e ∧ (e' = true → e = true) := by
    rw [ha2]; exact hc
  exact ⟨{ hI' with states := fun d hd => StatesEquivFor.setCurV (hI'.states d hd) c k },
    fun h => StatesEquivFor.setCurV (hA' h) c k⟩

end

end Fl4ProofsA64.P4
