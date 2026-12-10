/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V1: four VCPU invocation arms** (l4v `perform_vcpu_invocation_reads_respects`):
read register, write register, inject IRQ, acknowledge VPPI.

`VstAgree` is what `EquivHyp` says about the hardware VCPU state of a current VCPU: it does not depend on the object. Premises: the VCPU is
readable by the subject and is a VCPU object (l4v `vcpu_at`). No hardware premise. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcUtVcpu
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The hardware states agree on what completes a current VCPU (`active` or not, `n` list registers). -/
def VstAgree (active : Bool) (n : Nat) (a b : VcpuState) : Prop :=
  (∀ r, ¬(vcpuRegSavedWhenDisabled r = true ∧ ¬active = true) → a.vcpuRegs r = b.vcpuRegs r) ∧
  (active = true → a.vcpuVgic.vgicHcr = b.vcpuVgic.vgicHcr) ∧ a.vcpuVgic.vgicVmcr = b.vcpuVgic.vgicVmcr ∧
  a.vcpuVgic.vgicApr = b.vcpuVgic.vgicApr ∧ ∀ r, r < n → a.vcpuVgic.vgicLr r = b.vcpuVgic.vgicLr r

theorem vcpuOfState_eq_iff (a b : VcpuState) (en : Bool) (n : Nat) (v : Vcpu) :
    vcpuOfState a (some en) n (some v) = vcpuOfState b (some en) n (some v) ↔ VstAgree en n a b := by
  constructor
  · intro h
    have h' := Option.some.inj h
    refine ⟨fun r c => ?_, fun e => ?_, ?_, ?_, fun r hr => ?_⟩
    · have := congrFun (congrArg (fun w : Vcpu => w.vcpuRegs) h') r
      dsimp only [vcpuMask] at this
      rwa [if_neg c, if_neg c] at this
    · have := congrArg (fun w : Vcpu => w.vcpuVgic.vgicHcr) h'
      dsimp only [vcpuMask] at this
      rwa [if_neg (not_not.2 e), if_neg (not_not.2 e)] at this
    · exact congrArg (fun w : Vcpu => w.vcpuVgic.vgicVmcr) h'
    · exact congrArg (fun w : Vcpu => w.vcpuVgic.vgicApr) h'
    · have := congrFun (congrArg (fun w : Vcpu => w.vcpuVgic.vgicLr) h') r
      dsimp only [vcpuMask] at this
      rwa [if_neg (Nat.not_le.2 hr), if_neg (Nat.not_le.2 hr)] at this
  · intro ⟨h1, h2, h3, h4, h5⟩
    have r : (fun r => if vcpuRegSavedWhenDisabled r = true ∧ ¬en = true then v.vcpuRegs r else a.vcpuRegs r) =
        (fun r => if vcpuRegSavedWhenDisabled r = true ∧ ¬en = true then v.vcpuRegs r else b.vcpuRegs r) := funext fun r => by
      by_cases c : vcpuRegSavedWhenDisabled r = true ∧ ¬en = true
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c, h1 r c]
    have hc : (if ¬en = true then v.vcpuVgic.vgicHcr else a.vcpuVgic.vgicHcr) =
        (if ¬en = true then v.vcpuVgic.vgicHcr else b.vcpuVgic.vgicHcr) := by
      by_cases e : en = true
      · rw [if_neg (not_not.2 e), if_neg (not_not.2 e), h2 e]
      · rw [if_pos e, if_pos e]
    have lr : (fun r => if r ≥ n then 0 else a.vcpuVgic.vgicLr r) = (fun r => if r ≥ n then 0 else b.vcpuVgic.vgicLr r) :=
      funext fun r => by
        by_cases c : r ≥ n
        · rw [if_pos c, if_pos c]
        · rw [if_neg c, if_neg c, h5 r (Nat.lt_of_not_le c)]
    simp only [vcpuOfState, vcpuMask, r, hc, h3, h4, lr]

/-- Both runs write the same VCPU object over a VCPU object that is the same in both. -/
theorem StatesEquivFor.write_same_vcpu {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) {p : ObjRef} {g : Vcpu} (f : Vcpu) (gs : s.kheap p = some (.archObj (.vcpu g)))
    (gt : t.kheap p = some (.archObj (.vcpu g))) :
    StatesEquivFor P Q R S (updK s p (.archObj (.vcpu f))) (updK t p (.archObj (.vcpu f))) :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updK]
      · simp [updK, Function.update_of_ne e, h.kheap x hx]
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · subst e
        have hn : ∀ σ : State DetExt, asidPoolOf (updK σ q (.archObj (.vcpu f))) q = none := fun σ => by simp [asidPoolOf, updK]
        rw [hn, hn]
        exact ⟨Iff.rfl, fun _ _ hx _ => by cases hx⟩
      · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      by_cases e : x = p
      · subst e
        have hn : ∀ (σ : State DetExt), vcpuAt (updK σ x (.archObj (.vcpu f))) x = some f := fun σ => by simp [vcpuAt, updK]
        have vs : vcpuAt s x = some g := by simp [vcpuAt, gs]
        have vt : vcpuAt t x = some g := by simp [vcpuAt, gt]
        unfold hwVcpuOf at c ⊢
        rw [vs, vt, ← b, ← a] at c
        rw [hn, hn]
        show vcpuOfState s.machineState.vcpuState (curVcpuOf s.archState.armCurrentVcpu x) s.archState.armGicvcpuNumlistregs (some f) =
          vcpuOfState t.machineState.vcpuState (curVcpuOf t.archState.armCurrentVcpu x) t.archState.armGicvcpuNumlistregs (some f)
        rw [← b, ← a]
        cases hc : curVcpuOf s.archState.armCurrentVcpu x with
        | none => rfl
        | some en =>
          rw [hc] at c
          exact (vcpuOfState_eq_iff _ _ _ _ f).2 ((vcpuOfState_eq_iff _ _ _ _ g).1 c)
      · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
    fpu := h.fpu }

/-- The state with its hardware VCPU state mapped by `F`. -/
abbrev vstSet (F : VcpuState → VcpuState) (s : State DetExt) : State DetExt :=
  { s with machineState := { s.machineState with vcpuState := F s.machineState.vcpuState } }

theorem StatesEquivFor.vstSet {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) {F : VcpuState → VcpuState} (hF : ∀ en n a b, VstAgree en n a b → VstAgree en n (F a) (F b)) :
    StatesEquivFor P Q R S (vstSet F s) (vstSet F t) :=
  { h with
    kheap := h.kheap
    machine := h.machine
    asids := h.asids
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      have ev : vcpuAt t x = vcpuAt s x := by
        have e : s.kheap x = t.kheap x := h.kheap x hx
        simp only [vcpuAt, e]
      show vcpuOfState (F s.machineState.vcpuState) (curVcpuOf s.archState.armCurrentVcpu x) s.archState.armGicvcpuNumlistregs (vcpuAt s x) =
        vcpuOfState (F t.machineState.vcpuState) (curVcpuOf t.archState.armCurrentVcpu x) t.archState.armGicvcpuNumlistregs (vcpuAt t x)
      unfold hwVcpuOf at c
      rw [← b, ← a, ev] at c ⊢
      cases hv : vcpuAt s x with
      | none => rfl
      | some v =>
        rw [hv] at c
        cases hc : curVcpuOf s.archState.armCurrentVcpu x with
        | none => rfl
        | some en =>
          rw [hc] at c
          exact (vcpuOfState_eq_iff _ _ _ _ v).2 (hF _ _ _ _ ((vcpuOfState_eq_iff _ _ _ _ v).1 c))
    fpu := h.fpu }

/-- A hardware VCPU write: the same function `F` of the VCPU state in both runs, then the opaque rest. -/
theorem hwWrite_rr (aag : PASA L) (l : L) {F : VcpuState → VcpuState} (hF : ∀ en n a b, VstAgree en n a b → VstAgree en n (F a) (F b))
    {f : MachineRestMonad Unit} {m : MachineMonad Unit}
    (hm : m = (NonDet.modify (fun ms : MachineState => { ms with vcpuState := F ms.vcpuState }) >>= fun _ => machineOpLift f)) :
    ReadsRespects aag l (fun _ : State DetExt => True) (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  have key : ∀ (σ : State DetExt) (w : Unit × State DetExt), w ∈ ((doMachineOp m : SMonad DetExt Unit) σ).1 →
      ∃ mr, w.2 = restSet (vstSet F σ) mr := fun σ w hw => by
    obtain ⟨ms, e, hz⟩ := doMachineOp_mem hw
    rw [hm] at hz
    obtain ⟨z, hz1, hz2⟩ := nbind_mem hz
    have e1 : z = ((), { σ.machineState with vcpuState := F σ.machineState.vcpuState }) := hz1
    obtain ⟨mr, er⟩ := machineOpLift_rest f hz2
    exact ⟨mr, by rw [e, er, e1]; rfl⟩
  obtain ⟨a, ex⟩ := key s x hx
  obtain ⟨b, ey⟩ := key t y hy
  have hI' : ReadsEquiv aag (vstSet F s) (vstSet F t) := { hI with states := fun d hd => StatesEquivFor.vstSet (hI.states d hd) hF }
  have hA' : AffectsEquiv aag l (vstSet F s) (vstSet F t) := fun hc => StatesEquivFor.vstSet (hA hc) hF
  refine ⟨rfl, ?_⟩
  rw [ex, ey]
  exact ⟨hI'.restSet a b, hA'.restSet a b⟩

/-- `vcpuUpdate` of a readable VCPU: both runs read the same object and write the same one. -/
theorem vcpuUpdate_rr (aag : PASA L) (l : L) (vr : ObjRef) (f : Vcpu → Vcpu) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead vr) (vcpuUpdate vr f : SMonad DetExt Unit) := by
  intro s t hI hA hc _ x hx y hy
  unfold vcpuUpdate setVcpu at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨ks, es⟩ := getVcpu_mem ha
  obtain ⟨kt, et⟩ := getVcpu_mem hb
  have e : b.1 = a.1 := by
    rw [← kheap_eq_of_obs hI hA (Or.inl hc), ks] at kt
    injection kt with kt; injection kt with kt; injection kt with kt; exact kt.symm
  rw [es] at hx1; rw [et, e] at hy1; rw [e] at kt
  obtain ⟨_, _, ex⟩ := setObject_memC hx1
  obtain ⟨_, _, ey⟩ := setObject_memC hy1
  rw [ex, ey]
  exact ⟨rfl, { hI with states := fun d hd => StatesEquivFor.write_same_vcpu (hI.states d hd) _ ks kt },
    fun h => StatesEquivFor.write_same_vcpu (hA h) _ ks kt⟩

/-- A step that goes to the object (`A`) unless the VCPU is current and the hardware holds the value (`B`). -/
theorem onCur_rr (aag : PASA L) (l : L) {α : Type} (vr : ObjRef) (c : Bool → Prop) [DecidablePred c] {m A B : SMonad DetExt α}
    (hm : ∀ σ, m σ = match curVcpuOf σ.archState.armCurrentVcpu vr with
      | none => A σ
      | some en => if c en then A σ else B σ)
    (hA : ReadsRespects aag l (fun _ : State DetExt => aag.canRead vr) A)
    (hB : ∀ en, ¬c en → ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → aag.canRead vr → (∃ g, vcpuAt s vr = some g) →
      curVcpuOf s.archState.armCurrentVcpu vr = some en →
      curVcpuOf t.archState.armCurrentVcpu vr = some en → ∀ x ∈ (B s).1, ∀ y ∈ (B t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ReadsRespects aag l (fun s : State DetExt => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g) m := by
  intro s t hI hAf hs ht x hx y hy
  have e := ((hI.states (aag.objAbs vr) hs.1).hyp vr rfl).2.1
  rw [hm] at hx hy
  rw [← e] at hy
  cases h : curVcpuOf s.archState.armCurrentVcpu vr with
  | none => simp only [h] at hx hy; exact hA s t hI hAf hs.1 ht.1 x hx y hy
  | some en =>
    simp only [h] at hx hy
    by_cases hc : c en
    · rw [if_pos hc] at hx hy; exact hA s t hI hAf hs.1 ht.1 x hx y hy
    · rw [if_neg hc] at hx hy; exact hB en hc s t hI hAf hs.1 hs.2 h (e ▸ h) x hx y hy

/-- Read register. The hardware path needs `vr` to be a VCPU object (l4v `vcpu_at`): else `hyp` says nothing about the hardware. -/
theorem readVcpuRegister_rr (aag : PASA L) (l : L) (vr : ObjRef) (reg : VCPUReg) :
    ReadsRespects aag l (fun s : State DetExt => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g)
      (readVcpuRegister vr reg : SMonad DetExt Word) := by
  have rd : ReadsRespects aag l (fun _ : State DetExt => aag.canRead vr) (vcpuReadReg vr reg : SMonad DetExt Word) := by
    intro s t hI hA hc _ x hx y hy
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    obtain ⟨ks, es⟩ := getVcpu_mem ha
    obtain ⟨kt, et⟩ := getVcpu_mem hb
    rw [← kheap_eq_of_obs hI hA (Or.inl hc), ks] at kt
    injection kt with kt; injection kt with kt; injection kt with kt
    obtain rfl : x = (a.1.vcpuRegs reg, a.2) := hx1
    obtain rfl : y = (b.1.vcpuRegs reg, b.2) := hy1
    exact ⟨by rw [kt], es.symm ▸ et.symm ▸ ⟨hI, hA⟩⟩
  refine onCur_rr aag l vr (fun en => vcpuRegSavedWhenDisabled reg = true ∧ ¬en = true)
    (B := doMachineOp (readVCPUHardwareReg reg)) (fun σ => ?_) rd (fun en hc s t hI hA hs ⟨g, hg⟩ es et x hx y hy => ?_)
  · unfold readVcpuRegister
    show (NonDet.gets _ >>= _) σ = _
    rw [nd_bind_one (rfl : NonDet.gets (fun s : State DetExt => s.archState.armCurrentVcpu) σ = ({(_, σ)}, False))]
    rcases e : σ.archState.armCurrentVcpu with _ | ⟨q, a⟩
    · simp [e, curVcpuOf] <;> (try split) <;> rfl
    · by_cases h : vr = q
      · subst h; cases a <;> simp [e, curVcpuOf] <;> (try split) <;> rfl
      · simp [e, curVcpuOf, h, Ne.symm h] <;> (try split) <;> rfl
  · obtain ⟨m1, e1, h1⟩ := doMachineOp_mem hx
    obtain ⟨m2, e2, h2⟩ := doMachineOp_mem hy
    have k1 : (x.1, m1) = (s.machineState.vcpuState.vcpuRegs reg, s.machineState) := h1
    have k2 : (y.1, m2) = (t.machineState.vcpuState.vcpuRegs reg, t.machineState) := h2
    injection k1 with v1 w1; injection k2 with v2 w2
    rw [e1, e2, w1, w2, v1, v2]
    obtain ⟨n, _, c⟩ := (hI.states (aag.objAbs vr) hs).hyp vr rfl
    have gt : vcpuAt t vr = some g := by rw [← hg]; simp only [vcpuAt, kheap_eq_of_obs hI hA (Or.inl hs)]
    unfold hwVcpuOf at c
    rw [es, et, ← n, hg, gt] at c
    exact ⟨((vcpuOfState_eq_iff _ _ _ _ g).1 c).1 reg hc, hI, hA⟩

/-- **The four VCPU invocation arms** other than `setTCB`: read register, write register, inject IRQ, acknowledge VPPI.
Premises: the invoked VCPU is readable and is a VCPU object. -/
theorem performVcpuInvocation_rr (aag : PASA L) (l : L) (vr : ObjRef) (iv : VcpuInvocation)
    (hiv : (∃ r, iv = .vcpuReadRegister vr r) ∨ (∃ r v, iv = .vcpuWriteRegister vr r v) ∨
      (∃ i v, iv = .vcpuInjectIRQ vr i v) ∨ ∃ p, iv = .vcpuAckVPPI vr p) :
    ReadsRespects aag l (fun s : State DetExt => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g)
      (performVcpuInvocation iv : SMonad DetExt (List Data)) := by
  have ret : ∀ {α β : Type} {m : SMonad DetExt α} (g : α → β),
      ReadsRespects aag l (fun s => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g) m →
      ReadsRespects aag l (fun s => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g) (m >>= fun a => pure (g a)) :=
    fun g h s t hI hA hs ht x hx y hy => by
      obtain ⟨a, ha, hx1⟩ := bind_mem hx
      obtain ⟨b, hb, hy1⟩ := bind_mem hy
      have r := h s t hI hA hs ht a ha b hb
      obtain rfl : x = (g a.1, a.2) := hx1
      obtain rfl : y = (g b.1, b.2) := hy1
      exact ⟨congrArg g r.1, r.2⟩
  have upd : ∀ f, ReadsRespects aag l (fun s : State DetExt => aag.canRead vr ∧ ∃ g, vcpuAt s vr = some g)
      (vcpuUpdate vr f : SMonad DetExt Unit) :=
    fun f s t hI hA hs ht => vcpuUpdate_rr aag l vr f s t hI hA hs.1 ht.1
  rcases hiv with ⟨reg, rfl⟩ | ⟨reg, val, rfl⟩ | ⟨i, v, rfl⟩ | ⟨p, rfl⟩
  · exact ret (fun w => [w]) (readVcpuRegister_rr aag l vr reg)
  · refine ret (fun _ => []) (onCur_rr aag l vr (fun en => vcpuRegSavedWhenDisabled reg = true ∧ ¬en = true)
      (B := doMachineOp (writeVCPUHardwareReg reg val)) (A := vcpuWriteReg vr reg val) (fun σ => ?_) (vcpuUpdate_rr aag l vr _)
      (fun en _ s t hI hA _ _ _ _ => hwWrite_rr aag l (F := fun w => { w with vcpuRegs := Function.update w.vcpuRegs reg val })
        (fun en n a b h => ⟨fun r c => by by_cases e : r = reg <;> simp [Function.update_apply, e] <;> exact h.1 r c, h.2⟩) rfl
        s t hI hA trivial trivial))
    unfold invokeVcpuWriteRegister writeVcpuRegister
    show (NonDet.gets _ >>= _) σ = _
    rw [nd_bind_one (rfl : NonDet.gets (fun s : State DetExt => s.archState.armCurrentVcpu) σ = ({(_, σ)}, False))]
    rcases e : σ.archState.armCurrentVcpu with _ | ⟨q, a⟩
    · simp [e, curVcpuOf] <;> (try split) <;> rfl
    · by_cases h : vr = q
      · subst h; cases a <;> simp [e, curVcpuOf] <;> (try split) <;> rfl
      · simp [e, curVcpuOf, h, Ne.symm h] <;> (try split) <;> rfl
  · refine ret (fun _ => []) (onCur_rr aag l vr (fun _ => False) (B := doMachineOp (setGicVcpuCtrlLr (BitVec.ofNat 64 i) v))
      (A := vgicUpdateLr vr i v) (fun σ => ?_) (vcpuUpdate_rr aag l vr _) (fun en _ s t hI hA _ _ _ _ =>
        hwWrite_rr aag l (F := fun w => { w with vcpuVgic := { w.vcpuVgic with
            vgicLr := Function.update w.vcpuVgic.vgicLr (unat (BitVec.ofNat 64 i)) v } })
          (fun en n a b h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => by
            simp only [Function.update_apply]; split <;> [rfl; exact h.2.2.2.2 r hr]⟩) rfl
          s t hI hA trivial trivial))
    unfold invokeVcpuInjectIrq
    show (NonDet.gets _ >>= _) σ = _
    rw [nd_bind_one (rfl : NonDet.gets (fun s : State DetExt => s.archState.armCurrentVcpu) σ = ({(_, σ)}, False))]
    rcases e : σ.archState.armCurrentVcpu with _ | ⟨q, a⟩
    · simp [e, curVcpuOf, the] <;> (try split) <;> rfl
    · by_cases h : vr = q
      · subst h; cases a <;> simp [e, curVcpuOf, the] <;> (try split) <;> rfl
      · simp [e, curVcpuOf, the, h, Ne.symm h] <;> (try split) <;> rfl
  · exact ret (fun _ => []) (upd _)

end

end Fl4ProofsA64.P4
