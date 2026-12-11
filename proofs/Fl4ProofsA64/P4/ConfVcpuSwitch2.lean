/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V2c: what `vcpuRestore` / `vcpuEnable` establish** (l4v `vcpu_switch_reads_respects`).
`Est E m`: `m` keeps the VCPU object at `vr` and the list-register count, and maps the hardware VCPU state by `E g n` (`g` the object).
Restoring writes every compared hardware field from the object, so two runs end in agreeing hardware states.
Premise: the list registers are indexed by a 64-bit number (`n ≤ 2^64`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSwitch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {vr : ObjRef}

def Est (vr : ObjRef) (E : Vcpu → Nat → VcpuState → VcpuState) {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ s g, vcpuAt s vr = some g → ∀ x ∈ (m s).1, vcpuAt x.2 vr = some g ∧
    x.2.archState.armGicvcpuNumlistregs = s.archState.armGicvcpuNumlistregs ∧
    x.2.machineState.vcpuState = E g s.archState.armGicvcpuNumlistregs s.machineState.vcpuState

theorem Est.bind {α β : Type} {E1 E2 : Vcpu → Nat → VcpuState → VcpuState} {m : SMonad DetExt α} {f : α → SMonad DetExt β}
    (hm : Est vr E1 m) (hf : ∀ a, Est vr E2 (f a)) : Est vr (fun g n v => E2 g n (E1 g n v)) (m >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨h1, h2, h3⟩ := hm s g hg a ha
  obtain ⟨k1, k2, k3⟩ := hf a.1 a.2 g h1 x hx1
  exact ⟨k1, k2.trans h2, by rw [k3, h2, h3]⟩

theorem Est.getBind {β : Type} {E2 : Vcpu → Vcpu → Nat → VcpuState → VcpuState} {f : Vcpu → SMonad DetExt β}
    (hf : ∀ g', Est vr (E2 g') (f g')) : Est vr (fun g n v => E2 g g n v) (getVcpu vr >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨k, e⟩ := getVcpu_mem ha
  have : a.1 = g := by simp only [vcpuAt, k] at hg; exact Option.some.inj hg
  subst this
  rw [e] at hx1
  exact hf _ s _ hg x hx1

theorem Est.numBind {β : Type} {E2 : Nat → Vcpu → Nat → VcpuState → VcpuState} {f : Nat → SMonad DetExt β}
    (hf : ∀ k, Est vr (E2 k) (f k)) :
    Est vr (fun g n v => E2 n g n v) ((NonDet.gets fun s : State DetExt => s.archState.armGicvcpuNumlistregs) >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain rfl : a = (s.archState.armGicvcpuNumlistregs, s) := ha
  exact hf _ s g hg x hx1

theorem Est.pureBind {α β : Type} {E : Vcpu → Nat → VcpuState → VcpuState} (a : α) {f : α → SMonad DetExt β}
    (h : Est vr E (f a)) : Est vr E (Pure.pure a >>= f) := by
  intro s g hg x hx
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  obtain rfl : u = (a, s) := hu
  exact h s g hg x hx1

theorem Est.pure {α : Type} (a : α) : Est vr (fun _ _ v => v) (Pure.pure a : SMonad DetExt α) := by
  intro s g hg x hx
  obtain rfl : x = (a, s) := hx
  exact ⟨hg, rfl, rfl⟩

theorem Est.when {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (h : Est vr (fun _ _ v => v) m) :
    Est vr (fun _ _ v => v) (NonDet.when c m : SMonad DetExt Unit) := by
  unfold NonDet.when; split
  · exact h
  · exact Est.pure ()

theorem Est.congr {E1 E2 : Vcpu → Nat → VcpuState → VcpuState} {α : Type} {m : SMonad DetExt α}
    (e : ∀ g n v, E1 g n v = E2 g n v) (h : Est vr E1 m) : Est vr E2 m := fun s g hg x hx => by
  obtain ⟨a, b, c⟩ := h s g hg x hx
  exact ⟨a, b, by rw [c, e]⟩

theorem Est.mop {F : VcpuState → VcpuState} {m : MachineMonad Unit}
    (hm : ∀ ms, ∀ w ∈ (m ms).1, w.2.vcpuState = F ms.vcpuState) : Est vr (fun _ _ => F) (doMachineOp m : SMonad DetExt Unit) := by
  intro s g hg x hx
  obtain ⟨ms, e, h⟩ := doMachineOp_mem hx
  rw [e]
  exact ⟨hg, rfl, hm _ _ h⟩

theorem Est.hw {F : VcpuState → VcpuState} {m : MachineMonad Unit} (hm : HwF F m) :
    Est vr (fun _ _ => F) (doMachineOp m : SMonad DetExt Unit) :=
  Est.mop fun ms w h => by obtain ⟨mr, e⟩ := hm ms w h; rw [e]

theorem Est.restoreReg (reg : VCPUReg) :
    Est vr (fun g _ v => regSet reg (fun _ => g.vcpuRegs reg) v) (vcpuRestoreReg vr reg) :=
  Est.getBind fun g' => Est.hw (HwF.set (regSet reg (fun _ => g'.vcpuRegs reg)) _)

theorem Est.mapMx {α : Type} {E : α → Vcpu → Nat → VcpuState → VcpuState} {f : α → SMonad DetExt Unit}
    (h : ∀ u, Est vr (E u) (f u)) : ∀ L : List α, Est vr (fun g n v => L.foldl (fun v u => E u g n v) v) (NonDet.mapMx f L)
  | [] => Est.pure ()
  | a :: r => Est.bind (h a) (fun _ => Est.mapMx h r)

theorem Est.irqActive : Est vr (fun _ _ v => v) (isIrqActive irqVTimerEvent : SMonad DetExt Bool) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain rfl : a = (s.interruptStates irqVTimerEvent, s) := ha
  obtain rfl : x = (decide (s.interruptStates irqVTimerEvent ≠ .irqInactive), s) := hx1
  exact ⟨hg, rfl, rfl⟩

theorem Est.mask (b : Bool) (irq : Irq) : Est vr (fun _ _ v => v) (doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) :=
  Est.mop fun ms w h => by
    have e : w = ((), { ms with irqMasks := Function.update ms.irqMasks irq b }) := h
    rw [e]

abbrev rg (r : VCPUReg) (g : Vcpu) (v : VcpuState) : VcpuState := regSet r (fun _ => g.vcpuRegs r) v

theorem est_restoreVirtTimer : Est vr (fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g v)))) (restoreVirtTimer vr : SMonad DetExt Unit) := by
  unfold restoreVirtTimer
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTV_CVAL g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g v)))
    (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTKCTL_EL1 g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g v))
    (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTVOFF g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) (Est.restoreReg _) fun _ => ?_
  refine Est.getBind (E2 := fun _ g _ v => rg .vcpuRegCNTV_CTL g v) fun g' => ?_
  refine Est.pureBind _ ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) Est.irqActive fun _ => ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) (Est.when (Est.mask _ _)) fun _ => ?_
  exact Est.restoreReg _

/-- What `vcpuEnable` does to the hardware state: the registers saved when disabled and the control register come from the object. -/
def enF (g : Vcpu) (v : VcpuState) : VcpuState :=
  { v with vcpuRegs := fun r => if vcpuRegSavedWhenDisabled r = true then g.vcpuRegs r else v.vcpuRegs r,
           vcpuVgic := { v.vcpuVgic with vgicHcr := g.vcpuVgic.vgicHcr } }

theorem est_vcpuEnable : Est vr (fun g _ v => enF g v) (vcpuEnable vr : SMonad DetExt Unit) := by
  unfold vcpuEnable
  refine Est.congr (E1 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr (rg .vcpuRegSCTLR g (rg .vcpuRegTCR g v)))))))) ?_ ?_
  · intro g n v
    cases v with | mk vgic regs =>
    simp only [enF, rg, regSet, gicHcrSet]
    congr 1
    funext r
    cases r <;> simp [Function.update_apply, vcpuRegSavedWhenDisabled]
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegTCR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr (rg .vcpuRegSCTLR g v))))))) (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegSCTLR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr v)))))) (Est.restoreReg _) fun _ => ?_
  refine Est.getBind (E2 := fun g' g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g'.vcpuVgic.vgicHcr v)))))) fun g' => ?_
  refine Est.bind (E1 := fun _ _ v => gicHcrSet g'.vcpuVgic.vgicHcr v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g
    (rg .vcpuRegCNTKCTL_EL1 g (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g v))))) (Est.hw (HwF.bind (HwF.lift _) (fun _ => HwF.bind (HwF.lift _)
    (fun _ => hwHcr _)))) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCPACR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g
    (rg .vcpuRegCNTKCTL_EL1 g (rg .vcpuRegCNTV_CVAL g v)))) (Est.restoreReg _) fun _ => ?_
  exact est_restoreVirtTimer

def vmcrSet (g : Vcpu) (v : VcpuState) : VcpuState := { v with vcpuVgic := { v.vcpuVgic with vgicVmcr := g.vcpuVgic.vgicVmcr } }
def aprSet (g : Vcpu) (v : VcpuState) : VcpuState := { v with vcpuVgic := { v.vcpuVgic with vgicApr := g.vcpuVgic.vgicApr } }
def lrFold (g : Vcpu) (n : Nat) (v : VcpuState) : VcpuState :=
  ((List.range n).map fun i => (i, g.vcpuVgic.vgicLr i)).foldl (fun v p => lrSet p v) v
def blockF (g : Vcpu) (n : Nat) (v : VcpuState) : VcpuState := lrFold g n (aprSet g (vmcrSet g v))
def rangeF (g : Vcpu) (v : VcpuState) : VcpuState :=
  (VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd).foldl (fun v u => rg u g v) v

theorem HwF.congr {F F' : VcpuState → VcpuState} {α : Type} {m : MachineMonad α} (e : ∀ v, F v = F' v) (h : HwF F m) : HwF F' m :=
  fun ms w hw => by obtain ⟨mr, r⟩ := h ms w hw; exact ⟨mr, by rw [r, e]⟩

theorem est_vcpuRestore : Est vr (fun g n v => enF g (rangeF g (blockF g n (gicHcrSet 0 v)))) (vcpuRestore vr : SMonad DetExt Unit) := by
  unfold vcpuRestore
  refine Est.bind (E1 := fun _ _ => gicHcrSet 0) (E2 := fun g n v => enF g (rangeF g (blockF g n v))) (Est.hw (hwHcr 0)) fun _ => ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g n v => enF g (rangeF g (blockF g n v))) (Est.hw (HwF.lift _)) fun _ => ?_
  refine Est.getBind (E2 := fun g' g n v => enF g (rangeF g (blockF g' n v))) fun g' => ?_
  refine Est.pureBind _ ?_
  refine Est.numBind (E2 := fun k g _ v => enF g (rangeF g (blockF g' k v))) fun num => ?_
  refine Est.pureBind _ ?_
  refine Est.bind (E1 := fun _ _ => blockF g' num) (E2 := fun g _ v => enF g (rangeF g v)) (Est.hw (HwF.bind (F := vmcrSet g') (G := fun v => lrFold g' num (aprSet g' v)) (HwF.set _ _)
    (fun _ => HwF.bind (F := aprSet g') (G := lrFold g' num) (HwF.set _ _)
      (fun _ => HwF.bind (F := lrFold g' num) (G := fun v => v) (HwF.mapM (G := lrSet) (fun _ => HwF.set _ _) _) (fun _ => HwF.pure ()))))) fun _ => ?_
  exact Est.bind (E1 := fun g _ v => rangeF g v) (E2 := fun g _ v => enF g v) (Est.mapMx (fun u => Est.restoreReg u) _) fun _ => est_vcpuEnable

theorem foldl_prop {α : Type} (f : VcpuState → α → VcpuState) (P : VcpuState → Prop) (hf : ∀ v a, P v → P (f v a)) :
    ∀ (L : List α) v, P v → P (L.foldl f v)
  | [], _, h => h
  | a :: L, v, h => foldl_prop f P hf L _ (hf v a h)

theorem fold_reg (g : Vcpu) : ∀ (L : List VCPUReg) (v : VcpuState) (r : VCPUReg),
    (L.foldl (fun v u => rg u g v) v).vcpuRegs r = if r ∈ L then g.vcpuRegs r else v.vcpuRegs r
  | [], v, r => by simp
  | u :: L, v, r => by
    rw [List.foldl_cons, fold_reg g L]
    by_cases e : r = u <;> by_cases h : r ∈ L <;> simp [rg, regSet, Function.update_apply, e, h]

theorem fold_lr (f : Nat → Virq) : ∀ (L : List Nat), (∀ i ∈ L, i < 2 ^ 64) → ∀ (v : VcpuState) (r : Nat),
    ((L.map fun i => (i, f i)).foldl (fun v p => lrSet p v) v).vcpuVgic.vgicLr r = if r ∈ L then f r else v.vcpuVgic.vgicLr r
  | [], _, v, r => by simp
  | i :: L, hL, v, r => by
    have hu : unat (BitVec.ofNat 64 i) = i := by
      show (BitVec.ofNat 64 i).toNat = i
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hL i List.mem_cons_self)
    rw [List.map_cons, List.foldl_cons, fold_lr f L (fun j hj => hL j (List.mem_cons_of_mem _ hj))]
    by_cases e : r = i <;> by_cases h : r ∈ L <;> simp [lrSet, hu, Function.update_apply, e, h]

/-- The hardware state equals the object in every compared field. -/
def Full (g : Vcpu) (n : Nat) (w : VcpuState) : Prop :=
  (∀ r, w.vcpuRegs r = g.vcpuRegs r) ∧ w.vcpuVgic.vgicHcr = g.vcpuVgic.vgicHcr ∧ w.vcpuVgic.vgicVmcr = g.vcpuVgic.vgicVmcr ∧
  w.vcpuVgic.vgicApr = g.vcpuVgic.vgicApr ∧ ∀ r, r < n → w.vcpuVgic.vgicLr r = g.vcpuVgic.vgicLr r

theorem Full.agree {g : Vcpu} {n : Nat} {a b : VcpuState} (ha : Full g n a) (hb : Full g n b) (en : Bool) : VstAgree en n a b :=
  ⟨fun r _ => (ha.1 r).trans (hb.1 r).symm, fun _ => ha.2.1.trans hb.2.1.symm, ha.2.2.1.trans hb.2.2.1.symm,
    ha.2.2.2.1.trans hb.2.2.2.1.symm, fun r hr => (ha.2.2.2.2 r hr).trans (hb.2.2.2.2 r hr).symm⟩

theorem restore_full (g : Vcpu) {n : Nat} (hn : n ≤ 2 ^ 64) (v : VcpuState) : Full g n (enF g (rangeF g (blockF g n (gicHcrSet 0 v)))) := by
  have rng : ∀ r, vcpuRegSavedWhenDisabled r = false → r ∈ VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd := by
    intro r; cases r <;> decide
  have vg : ∀ w, (rangeF g w).vcpuVgic = w.vcpuVgic := fun w => by
    have := foldl_prop (fun v u => rg u g v) (fun x => x.vcpuVgic = w.vcpuVgic) (fun v a h => h) (VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd) w rfl
    exact this
  have vk : ∀ w, (lrFold g n w).vcpuVgic.vgicVmcr = w.vcpuVgic.vgicVmcr ∧ (lrFold g n w).vcpuVgic.vgicApr = w.vcpuVgic.vgicApr := fun w =>
    foldl_prop (fun v p => lrSet p v) (fun x => x.vcpuVgic.vgicVmcr = w.vcpuVgic.vgicVmcr ∧ x.vcpuVgic.vgicApr = w.vcpuVgic.vgicApr)
      (fun v a h => h) _ w ⟨rfl, rfl⟩
  refine ⟨fun r => ?_, rfl, ?_, ?_, fun r hr => ?_⟩
  · simp only [enF]
    by_cases h : vcpuRegSavedWhenDisabled r = true
    · simp [h]
    · simp only [h, if_false]
      show (rangeF g _).vcpuRegs r = _
      unfold rangeF; rw [fold_reg, if_pos (rng r (by simpa using h))]
      -- remaining: registers untouched by the GIC block (not applicable: they are all in the range)
  · show (rangeF g _).vcpuVgic.vgicVmcr = _
    rw [vg]; exact (vk _).1
  · show (rangeF g _).vcpuVgic.vgicApr = _
    rw [vg]; exact (vk _).2
  · show (rangeF g _).vcpuVgic.vgicLr r = _
    rw [vg]; unfold blockF lrFold aprSet vmcrSet
    rw [fold_lr _ _ (fun i hi => lt_of_lt_of_le (List.mem_range.1 hi) hn), if_pos (List.mem_range.2 hr)]

theorem enable_agree {g : Vcpu} {n : Nat} {a b : VcpuState} (h : VstAgree false n a b) : VstAgree true n (enF g a) (enF g b) :=
  ⟨fun r _ => by
    simp only [enF]
    by_cases c : vcpuRegSavedWhenDisabled r = true
    · simp [c]
    · simp only [c, if_false]; exact h.1 r (fun d => c d.1), fun _ => rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Both runs set the current VCPU to `c`; the hardware states agree on what completes it. -/
theorem StatesEquivFor.setCurW {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (c : Option (ObjRef × Bool))
    (hc : ∀ x e', curVcpuOf c x = some e' → VstAgree e' s.archState.armGicvcpuNumlistregs s.machineState.vcpuState t.machineState.vcpuState) :
    StatesEquivFor P Q R S { s with archState := { s.archState with armCurrentVcpu := c } }
      { t with archState := { t.archState with armCurrentVcpu := c } } :=
  { h with
    kheap := h.kheap
    machine := h.machine
    asids := h.asids
    hyp := fun x hx => by
      obtain ⟨a, _, _⟩ := h.hyp x hx
      refine ⟨a, rfl, ?_⟩
      have ev : vcpuAt t x = vcpuAt s x := by
        have e : s.kheap x = t.kheap x := h.kheap x hx
        simp only [vcpuAt, e]
      show vcpuOfState s.machineState.vcpuState (curVcpuOf c x) s.archState.armGicvcpuNumlistregs (vcpuAt s x) =
        vcpuOfState t.machineState.vcpuState (curVcpuOf c x) t.archState.armGicvcpuNumlistregs (vcpuAt t x)
      rw [← a, ev]
      cases hv : vcpuAt s x with
      | none => rfl
      | some v =>
        cases hn : curVcpuOf c x with
        | none => rfl
        | some e' => exact (vcpuOfState_eq_iff _ _ _ _ v).2 (hc x e' hn)
    fpu := h.fpu }

theorem setCur_rr {L : Type} (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (c : Option (ObjRef × Bool))
    (hc : ∀ x e', curVcpuOf c x = some e' → VstAgree e' s.archState.armGicvcpuNumlistregs s.machineState.vcpuState t.machineState.vcpuState) :
    ReadsEquiv aag { s with archState := { s.archState with armCurrentVcpu := c } } { t with archState := { t.archState with armCurrentVcpu := c } } ∧
    AffectsEquiv aag l { s with archState := { s.archState with armCurrentVcpu := c } } { t with archState := { t.archState with armCurrentVcpu := c } } :=
  ⟨{ hI with states := fun d hd => StatesEquivFor.setCurW (hI.states d hd) c hc }, fun h => StatesEquivFor.setCurW (hA h) c hc⟩

/-- `vcpuSwitch` with no current VCPU: restore the new one and make it current. Premises: readable, a VCPU object, `n ≤ 2^64` list registers, [S] `VTimerSt`. -/
theorem restoreSet_rr {L : Type} (aag : PASA L) (l : L) (new : ObjRef) (hc : aag.canRead new) (st : IrqState) (n : Nat) (hn : n ≤ 2 ^ 64)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : VTimerSt st s ∧ s.archState.armGicvcpuNumlistregs = n ∧ ∃ g, vcpuAt s new = some g)
    (ht : VTimerSt st t ∧ t.archState.armGicvcpuNumlistregs = n ∧ ∃ g, vcpuAt t new = some g)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((vcpuRestore new >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }) s).1)
    (hy : y ∈ ((vcpuRestore new >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨_, hI', hA', _, _⟩ := vcpuRestore_rrk hc st s t hI hA hs.1 ht.1 a ha b hb
  obtain ⟨g, hg⟩ := hs.2.2
  have gt : vcpuAt t new = some g := by rw [← hg]; simp only [vcpuAt, kheap_eq_of_obs hI hA (Or.inl hc)]
  obtain ⟨_, na, ea⟩ := est_vcpuRestore (vr := new) s g hg a ha
  obtain ⟨_, nb, eb⟩ := est_vcpuRestore (vr := new) t g gt b hb
  obtain rfl : x = ((), { a.2 with archState := { a.2.archState with armCurrentVcpu := some (new, true) } }) := hx1
  obtain rfl : y = ((), { b.2 with archState := { b.2.archState with armCurrentVcpu := some (new, true) } }) := hy1
  refine setCur_rr aag l hI' hA' _ (fun z e' h => ?_)
  simp only [curVcpuOf] at h
  by_cases e : z = new
  · rw [if_pos e] at h
    obtain rfl := Option.some.inj h
    have fa : Full g n a.2.machineState.vcpuState := by rw [ea, hs.2.1]; exact restore_full g hn _
    have fb : Full g n b.2.machineState.vcpuState := by rw [eb, ht.2.1]; exact restore_full g hn _
    rw [na, hs.2.1]; exact Full.agree fa fb true
  · rw [if_neg e] at h; exact absurd h (by simp)

/-- `vcpuSwitch none` with an active current VCPU: disable it and mark it inactive. -/
theorem disableSet_rr {L : Type} (aag : PASA L) (l : L) (vr : ObjRef) (hc : aag.canRead vr) (n : Nat)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : CurVcpu vr true n s) (ht : CurVcpu vr true n t)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((vcpuDisable (some vr) >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (vr, false) } }) s).1)
    (hy : y ∈ ((vcpuDisable (some vr) >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (vr, false) } }) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨_, hI', hA', ia, ib⟩ := vcpuDisable_some_rrk hc n s t hI hA hs ht a ha b hb
  obtain rfl : x = ((), { a.2 with archState := { a.2.archState with armCurrentVcpu := some (vr, false) } }) := hx1
  obtain rfl : y = ((), { b.2 with archState := { b.2.archState with armCurrentVcpu := some (vr, false) } }) := hy1
  refine setCur_rr aag l hI' hA' _ (fun z e' h => ?_)
  simp only [curVcpuOf] at h
  by_cases e : z = vr
  · rw [if_pos e] at h
    obtain rfl := Option.some.inj h
    have q := vstAgree_of hc hI' hA' ia ib
    rw [ia.2.1]
    exact ⟨fun r _ => q.1 r (fun d => d.2 rfl), fun h => absurd h (by simp), q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
  · rw [if_neg e] at h; exact absurd h (by simp)

end

end Fl4ProofsA64.P4
