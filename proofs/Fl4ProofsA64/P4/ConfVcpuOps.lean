/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V2a: saving the current VCPU** (l4v `vcpu_save_reads_respects`): registers and the
GIC interface go from the hardware into the VCPU object. Premises: the VCPU is readable, current and a VCPU object. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuArms
import Fl4ProofsA64.P4.ConfInvCancelAll

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- `vr` is the current VCPU (`en` = active), the GIC has `n` list registers, and `vr` is a VCPU object. -/
def CurVcpu (vr : ObjRef) (en : Bool) (n : Nat) (s : State DetExt) : Prop :=
  s.archState.armCurrentVcpu = some (vr, en) ∧ s.archState.armGicvcpuNumlistregs = n ∧ ∃ g, vcpuAt s vr = some g

/-- A two-run step under `Inv`: same value, both equivalences, `Inv` kept. -/
def RrK (aag : PASA L) (l : L) (Inv : State DetExt → Prop) {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → Inv s → Inv t → ∀ x ∈ (m s).1, ∀ y ∈ (m t).1,
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ Inv x.2 ∧ Inv y.2

variable {aag : PASA L} {l : L} {vr : ObjRef} {en : Bool} {n : Nat}

theorem RrK.bind {Inv : State DetExt → Prop} {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β}
    (hm : RrK aag l Inv m) (hf : ∀ a, RrK aag l Inv (f a)) : RrK aag l Inv (m >>= f) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨e, hI', hA', is, it⟩ := hm s t hI hA hs ht a ha b hb
  rw [← e] at hy1
  exact hf a.1 a.2 b.2 hI' hA' is it x hx1 y hy1

theorem CurVcpu.mop {α : Type} {m : MachineMonad α} {s : State DetExt} {x : α × State DetExt}
    (h : x ∈ ((doMachineOp m : SMonad DetExt α) s).1) (c : CurVcpu vr en n s) : CurVcpu vr en n x.2 := by
  obtain ⟨ms, e, _⟩ := doMachineOp_mem h
  rw [e]; exact c

theorem RrK.update (hc : aag.canRead vr) (f : Vcpu → Vcpu) : RrK aag l (CurVcpu vr en n) (vcpuUpdate vr f : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have r := vcpuUpdate_rr aag l vr f s t hI hA hc hc x hx y hy
  have keep : ∀ (σ : State DetExt) (w : Unit × State DetExt), w ∈ ((vcpuUpdate vr f : SMonad DetExt Unit) σ).1 →
      CurVcpu vr en n σ → CurVcpu vr en n w.2 := fun σ w hw c => by
    unfold vcpuUpdate setVcpu at hw
    obtain ⟨a, ha, h1⟩ := bind_mem hw
    rw [(getVcpu_mem ha).2] at h1
    obtain ⟨_, _, e⟩ := setObject_memC h1
    rw [e]; exact ⟨c.1, c.2.1, f a.1, by simp [vcpuAt, updHeap]⟩
  exact ⟨r.1, r.2.1, r.2.2, keep s x hx hs, keep t y hy ht⟩

/-- The hardware VCPU values two runs agree on, read from the hardware states. -/
theorem vstAgree_of (hc : aag.canRead vr) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : CurVcpu vr en n s) (ht : CurVcpu vr en n t) : VstAgree en n s.machineState.vcpuState t.machineState.vcpuState := by
  obtain ⟨es, ns, g, hg⟩ := hs
  have gt : vcpuAt t vr = some g := by rw [← hg]; simp only [vcpuAt, kheap_eq_of_obs hI hA (Or.inl hc)]
  have c := ((hI.states (aag.objAbs vr) hc).hyp vr rfl).2.2
  unfold hwVcpuOf at c
  rw [es, ht.1, ns, ht.2.1, hg, gt] at c
  simp only [curVcpuOf, if_true] at c
  exact (vcpuOfState_eq_iff _ _ _ _ g).1 c

theorem RrK.hwRead (hc : aag.canRead vr) {α : Type} {m : MachineMonad α} (val : VcpuState → α)
    (hm : ∀ ms, ∀ w ∈ (m ms).1, w.1 = val ms.vcpuState ∧ w.2.vcpuState = ms.vcpuState ∧ ∃ mr, w.2 = { ms with machineStateRest := mr })
    (hv : ∀ a b, VstAgree en n a b → val a = val b) : RrK aag l (CurVcpu vr en n) (doMachineOp m : SMonad DetExt α) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨ms, e1, h1⟩ := doMachineOp_mem hx
  obtain ⟨mt, e2, h2⟩ := doMachineOp_mem hy
  obtain ⟨v1, _, mr1, w1⟩ := hm _ _ h1
  obtain ⟨v2, _, mr2, w2⟩ := hm _ _ h2
  dsimp only at v1 v2 w1 w2
  have ex : x.2 = restSet s mr1 := by rw [e1, w1]; rfl
  have ey : y.2 = restSet t mr2 := by rw [e2, w2]; rfl
  refine ⟨by rw [v1, v2]; exact hv _ _ (vstAgree_of hc hI hA hs ht), ?_, ?_, hs.mop hx, ht.mop hy⟩
  · rw [ex, ey]; exact hI.restSet mr1 mr2
  · rw [ex, ey]; exact hA.restSet mr1 mr2

theorem RrK.hwWrite {F : VcpuState → VcpuState} (hF : ∀ en n a b, VstAgree en n a b → VstAgree en n (F a) (F b))
    {f : MachineRestMonad Unit} {m : MachineMonad Unit}
    (hm : m = (NonDet.modify (fun ms : MachineState => { ms with vcpuState := F ms.vcpuState }) >>= fun _ => machineOpLift f)) :
    RrK aag l (CurVcpu vr en n) (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have r := hwWrite_rr aag l hF hm s t hI hA trivial trivial x hx y hy
  exact ⟨r.1, r.2.1, r.2.2, hs.mop hx, ht.mop hy⟩

theorem RrK.rest (f : MachineRestMonad Unit) : RrK aag l (CurVcpu vr en n) (doMachineOp (machineOpLift f) : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have r := mop_rest_rr aag l hI hA f f hx hy
  exact ⟨rfl, r.1, r.2, hs.mop hx, ht.mop hy⟩

/-- A plain hardware read. -/
theorem RrK.hwGets (hc : aag.canRead vr) {α : Type} (val : VcpuState → α) (hv : ∀ a b, VstAgree en n a b → val a = val b) :
    RrK aag l (CurVcpu vr en n) (doMachineOp (NonDet.gets fun ms : MachineState => val ms.vcpuState) : SMonad DetExt α) :=
  RrK.hwRead hc val (fun ms w h => by
    obtain rfl : w = (val ms.vcpuState, ms) := h
    exact ⟨rfl, rfl, ms.machineStateRest, rfl⟩) hv

theorem RrK.getVcpu (hc : aag.canRead vr) : RrK aag l (CurVcpu vr en n) (Fl4SpecA64.getVcpu vr : SMonad DetExt Vcpu) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨ks, es⟩ := getVcpu_mem hx
  obtain ⟨kt, et⟩ := getVcpu_mem hy
  rw [← kheap_eq_of_obs hI hA (Or.inl hc), ks] at kt
  injection kt with kt; injection kt with kt; injection kt with kt
  rw [es, et]; exact ⟨kt, hI, hA, hs, ht⟩

theorem RrK.mapMx {Inv : State DetExt → Prop} {α : Type} {f : α → SMonad DetExt Unit} (us : List α)
    (h : ∀ u ∈ us, RrK aag l Inv (f u)) : RrK aag l Inv (NonDet.mapMx f us : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have r := mapMx_rr aag l (f := f) (fun σ rest => Inv σ ∧ ∀ u ∈ rest, u ∈ us) (fun u rest s s' hI hA hi hi' x hx y hy => by
    have q := h u (hi.2 u List.mem_cons_self) s s' hI hA hi.1 hi'.1 x hx y hy
    exact ⟨q.2.1, q.2.2.1, ⟨q.2.2.2.1, fun v hv => hi.2 v (List.mem_cons_of_mem _ hv)⟩,
      ⟨q.2.2.2.2, fun v hv => hi.2 v (List.mem_cons_of_mem _ hv)⟩⟩) us s t hI hA ⟨hs, fun _ h => h⟩ ⟨ht, fun _ h => h⟩ x hx y hy
  exact ⟨rfl, r.1, r.2.1, r.2.2.1.1, r.2.2.2.1⟩

/-- Save one register: the hardware must hold it (active, or not saved on disable). -/
theorem vcpuSaveReg_rrk (hc : aag.canRead vr) (reg : VCPUReg) (h : ¬(vcpuRegSavedWhenDisabled reg = true ∧ ¬en = true)) :
    RrK aag l (CurVcpu vr en n) (vcpuSaveReg vr reg : SMonad DetExt Unit) :=
  RrK.bind (RrK.hwGets hc (fun v => v.vcpuRegs reg) (fun _ _ q => q.1 reg h)) (fun _ => RrK.update hc _)

/-- Restore one register: the same object value goes to the hardware in both runs. -/
theorem vcpuRestoreReg_rrk (hc : aag.canRead vr) (reg : VCPUReg) :
    RrK aag l (CurVcpu vr en n) (vcpuRestoreReg vr reg : SMonad DetExt Unit) :=
  RrK.bind (RrK.getVcpu hc) (fun g => RrK.hwWrite
    (F := fun w => { w with vcpuRegs := Function.update w.vcpuRegs reg (g.vcpuRegs reg) })
    (fun _ _ _ _ q => ⟨fun r c => by by_cases e : r = reg <;> simp [Function.update_apply, e] <;> exact q.1 r c, q.2⟩) rfl)

theorem vcpuRestoreRegRange_rrk (hc : aag.canRead vr) (a b : VCPUReg) :
    RrK aag l (CurVcpu vr en n) (vcpuRestoreRegRange vr a b : SMonad DetExt Unit) :=
  RrK.mapMx _ (fun reg _ => vcpuRestoreReg_rrk hc reg)

theorem RrK.pure {Inv : State DetExt → Prop} {α : Type} (a : α) : RrK aag l Inv (Pure.pure a : SMonad DetExt α) := by
  intro s t hI hA hs ht x hx y hy
  obtain rfl : x = (a, s) := hx
  obtain rfl : y = (a, t) := hy
  exact ⟨rfl, hI, hA, hs, ht⟩

theorem RrK.when {Inv : State DetExt → Prop} {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (h : c → RrK aag l Inv m) :
    RrK aag l Inv (NonDet.when c m : SMonad DetExt Unit) := by
  unfold NonDet.when
  split
  · exact h ‹_›
  · exact RrK.pure ()

theorem RrK.mapM {Inv : State DetExt → Prop} {α β : Type} {f : α → SMonad DetExt β} :
    ∀ us : List α, (∀ u ∈ us, RrK aag l Inv (f u)) → RrK aag l Inv (NonDet.mapM f us : SMonad DetExt (List β))
  | [], _ => RrK.pure []
  | a :: rest, h => RrK.bind (h a List.mem_cons_self)
      (fun _ => RrK.bind (RrK.mapM rest (fun u hu => h u (List.mem_cons_of_mem _ hu))) (fun _ => RrK.pure _))

theorem RrK.bindPure {Inv : State DetExt → Prop} {α β : Type} (a : α) {f : α → SMonad DetExt β} (h : RrK aag l Inv (f a)) :
    RrK aag l Inv (Pure.pure a >>= f) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  obtain ⟨v, hv, hy1⟩ := bind_mem hy
  obtain rfl : u = (a, s) := hu
  obtain rfl : v = (a, t) := hv
  exact h s t hI hA hs ht x hx1 y hy1

/-- Reading the number of list registers gives `n`. -/
theorem RrK.numLr {α : Type} {f : Nat → SMonad DetExt α} (h : RrK aag l (CurVcpu vr en n) (f n)) :
    RrK aag l (CurVcpu vr en n) ((NonDet.gets fun s : State DetExt => s.archState.armGicvcpuNumlistregs) >>= f) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain rfl : a = (s.archState.armGicvcpuNumlistregs, s) := ha
  obtain rfl : b = (t.archState.armGicvcpuNumlistregs, t) := hb
  dsimp only at hx1 hy1
  rw [hs.2.1] at hx1; rw [ht.2.1] at hy1
  exact h s t hI hA hs ht x hx1 y hy1

/-- Save one list register. -/
theorem saveLr_rrk (hc : aag.canRead vr) {i : Nat} (hi : i < n) : RrK aag l (CurVcpu vr en n)
    (doMachineOp (getGicVcpuCtrlLr (BitVec.ofNat 64 i)) >>= fun val => (vgicUpdateLr vr i val : SMonad DetExt Unit)) := by
  have lt : unat (BitVec.ofNat 64 i) < n := by
    show (BitVec.ofNat 64 i).toNat < n
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  refine RrK.bind (RrK.hwRead hc (fun v => v.vcpuVgic.vgicLr (unat (BitVec.ofNat 64 i))) (fun ms w h => ?_)
    (fun _ _ q => q.2.2.2.2 _ lt)) (fun _ => RrK.update hc _)
  unfold getGicVcpuCtrlLr at h
  obtain ⟨z, h1, h2⟩ := nbind_mem h
  obtain ⟨mr, er⟩ := machineOpLift_rest _ (show (z.1, z.2) ∈ _ from h1)
  obtain rfl : w = (z.2.vcpuState.vcpuVgic.vgicLr (unat (BitVec.ofNat 64 i)), z.2) := h2
  rw [er]; exact ⟨rfl, rfl, mr, rfl⟩

/-- Saving and turning off the virtual timer of the active current VCPU. -/
theorem disableVirtTimer_rrk (hc : aag.canRead vr) :
    RrK aag l (CurVcpu vr true n) (disableVirtTimer (some vr) : SMonad DetExt Unit) := by
  have sv : ∀ reg, RrK aag l (CurVcpu vr true n) (vcpuSaveReg vr reg : SMonad DetExt Unit) :=
    fun reg => vcpuSaveReg_rrk hc reg (fun h => h.2 rfl)
  refine RrK.bind (sv _) (fun _ => RrK.bind (sv _) (fun _ => RrK.bind (sv _) (fun _ => RrK.bind (sv _) (fun _ =>
    RrK.bind (RrK.hwWrite (F := fun w => { w with vcpuRegs := Function.update w.vcpuRegs .vcpuRegCNTV_CTL 0 })
      (fun _ _ _ _ q => ⟨fun r c => by
        by_cases e : r = .vcpuRegCNTV_CTL <;> simp [Function.update_apply, e] <;> exact q.1 r c, q.2⟩) rfl) (fun _ =>
    RrK.hwWrite (F := fun w => { w with vcpuRegs := Function.update w.vcpuRegs .vcpuRegCNTKCTL_EL1 checkExportArchTimerVal })
      (fun _ _ _ _ q => ⟨fun r c => by
        by_cases e : r = .vcpuRegCNTKCTL_EL1 <;> simp [Function.update_apply, e] <;> exact q.1 r c, q.2⟩) rfl)))))

/-- The registers `vcpuSave` copies last stay in the hardware while the VCPU is disabled. -/
theorem saveRange_live : ∀ r ∈ VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd, vcpuRegSavedWhenDisabled r = false := by
  decide

theorem vcpuSave_rrk (hc : aag.canRead vr) : RrK aag l (CurVcpu vr en n) (vcpuSave (some (vr, en)) : SMonad DetExt Unit) := by
  have live : en = true → ∀ reg, RrK aag l (CurVcpu vr en n) (vcpuSaveReg vr reg : SMonad DetExt Unit) :=
    fun e reg => vcpuSaveReg_rrk hc reg (fun h => h.2 e)
  refine RrK.bind (RrK.rest _) (fun _ => RrK.bind (RrK.when (fun e => ?_)) (fun _ => ?_))
  · refine RrK.bind (live e _) (fun _ => RrK.bind (RrK.hwGets hc (fun v => v.vcpuVgic.vgicHcr) (fun _ _ q => q.2.1 e))
      (fun _ => RrK.bind (RrK.update hc _) (fun _ => ?_)))
    subst e; exact disableVirtTimer_rrk hc
  refine RrK.bind (RrK.hwGets hc (fun v => v.vcpuVgic.vgicVmcr) (fun _ _ q => q.2.2.1)) (fun _ =>
    RrK.bind (RrK.update hc _) (fun _ =>
    RrK.bind (RrK.hwGets hc (fun v => v.vcpuVgic.vgicApr) (fun _ _ q => q.2.2.2.1)) (fun _ =>
    RrK.bind (RrK.update hc _) (fun _ => RrK.numLr ?_))))
  refine RrK.bindPure (List.range n) ?_
  refine RrK.bind (RrK.mapM _ (fun i hi => saveLr_rrk hc (List.mem_range.1 hi))) (fun _ =>
    RrK.bind (RrK.when (fun e => RrK.bind (live e _) (fun _ => live e _))) (fun _ =>
    RrK.mapMx _ (fun reg hr => vcpuSaveReg_rrk hc reg (fun h => by rw [saveRange_live reg hr] at h; exact Bool.noConfusion h.1))))

/-- **`vcpuSave` of the current VCPU**: hardware registers and GIC state into the object. Premises: readable, current, a VCPU object. -/
theorem vcpuSave_rr (aag : PASA L) (l : L) (vr : ObjRef) (en : Bool) :
    ReadsRespects aag l (fun s : State DetExt => aag.canRead vr ∧ s.archState.armCurrentVcpu = some (vr, en) ∧ ∃ g, vcpuAt s vr = some g)
      (vcpuSave (some (vr, en)) : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have e := ((hI.states (aag.objAbs vr) hs.1).hyp vr rfl).1
  have r := vcpuSave_rrk hs.1 s t hI hA ⟨hs.2.1, rfl, hs.2.2⟩ ⟨ht.2.1, e.symm, ht.2.2⟩ x hx y hy
  exact ⟨r.1, r.2.1, r.2.2.1⟩

end

end Fl4ProofsA64.P4
