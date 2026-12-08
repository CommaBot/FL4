/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V1** (l4v `perform_vcpu_invocation_reads_respects`), shared part:
VCPU object and hardware VCPU writes, and the current-VCPU case split. The invocation arms themselves are not here yet.

`VstAgree` is what `EquivHyp` says about the hardware VCPU state of a current VCPU: it does not depend on the object. Premise: the VCPU is
readable by the subject. No hardware premise. No [J]/[P]/[W].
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
    (hB : ∀ en, ¬c en → ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → curVcpuOf s.archState.armCurrentVcpu vr = some en →
      curVcpuOf t.archState.armCurrentVcpu vr = some en → ∀ x ∈ (B s).1, ∀ y ∈ (B t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ReadsRespects aag l (fun _ : State DetExt => aag.canRead vr) m := by
  intro s t hI hAf hs ht x hx y hy
  have e := ((hI.states (aag.objAbs vr) hs).hyp vr rfl).2.1
  rw [hm] at hx hy
  rw [← e] at hy
  cases h : curVcpuOf s.archState.armCurrentVcpu vr with
  | none => simp only [h] at hx hy; exact hA s t hI hAf hs ht x hx y hy
  | some en =>
    simp only [h] at hx hy
    by_cases hc : c en
    · rw [if_pos hc] at hx hy; exact hA s t hI hAf hs ht x hx y hy
    · rw [if_neg hc] at hx hy; exact hB en hc s t hI hAf h (e ▸ h) x hx y hy

end

end Fl4ProofsA64.P4
