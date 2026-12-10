/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V2d: the top of `vcpuSwitch`** (l4v `vcpu_switch_reads_respects`, `vcpu_flush`).
Premises: the VCPUs involved are readable VCPU objects, `n ≤ 2^64` list registers, [S] `VTimerSt` (the virtual-timer IRQ state is the same in both runs). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSwitch2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- `P` is kept by every run of `m`. -/
def Kp (P : State DetExt → Prop) {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ, P σ → ∀ y ∈ (m σ).1, P y.2

variable {P : State DetExt → Prop} {α β : Type}

theorem Kp.bind {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Kp P m) (hf : ∀ a, Kp P (f a)) : Kp P (m >>= f) :=
  fun σ h y hy => by obtain ⟨z, hz, h2⟩ := bind_mem hy; exact hf z.1 z.2 (hm σ h z hz) y h2

theorem Kp.pure (a : α) : Kp P (Pure.pure a : SMonad DetExt α) := fun σ h y hy => by obtain rfl : y = (a, σ) := hy; exact h

theorem Kp.gets (f : State DetExt → α) : Kp P (NonDet.gets f : SMonad DetExt α) := fun σ h y hy => by obtain rfl : y = (f σ, σ) := hy; exact h

theorem Kp.when {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (h : Kp P m) : Kp P (NonDet.when c m : SMonad DetExt Unit) := by
  unfold NonDet.when; split
  · exact h
  · exact Kp.pure ()

theorem Kp.mop (hP : ∀ σ ms, P σ → P { σ with machineState := ms }) {m : MachineMonad α} : Kp P (doMachineOp m : SMonad DetExt α) :=
  fun σ h y hy => by obtain ⟨ms, e, _⟩ := doMachineOp_mem hy; rw [e]; exact hP _ _ h

theorem Kp.upd {vr : ObjRef} {f : Vcpu → Vcpu} (hP : ∀ σ ko, P σ → P (updHeap σ vr ko)) : Kp P (vcpuUpdate vr f : SMonad DetExt Unit) :=
  fun σ h y hy => by
    unfold vcpuUpdate setVcpu at hy
    obtain ⟨a, ha, h1⟩ := bind_mem hy
    rw [(getVcpu_mem ha).2] at h1
    obtain ⟨_, _, e⟩ := setObject_memC h1
    rw [e]; exact hP _ _ h

theorem Kp.mapM {f : α → SMonad DetExt β} : ∀ us : List α, (∀ u ∈ us, Kp P (f u)) → Kp P (NonDet.mapM f us : SMonad DetExt (List β))
  | [], _ => Kp.pure []
  | _ :: rest, h => Kp.bind (h _ List.mem_cons_self) fun _ => Kp.bind (Kp.mapM rest fun u hu => h u (List.mem_cons_of_mem _ hu)) fun _ => Kp.pure _

theorem Kp.mapMx {f : α → SMonad DetExt Unit} : ∀ us : List α, (∀ u ∈ us, Kp P (f u)) → Kp P (NonDet.mapMx f us : SMonad DetExt Unit)
  | [], _ => Kp.pure ()
  | _ :: rest, h => Kp.bind (h _ List.mem_cons_self) fun _ => Kp.mapMx rest fun u hu => h u (List.mem_cons_of_mem _ hu)

def KpS (st : IrqState) (new : ObjRef) (g : Vcpu) (σ : State DetExt) : Prop := VTimerSt st σ ∧ vcpuAt σ new = some g

/-- Saving `vr` keeps [S] `VTimerSt` and every other VCPU object. -/
theorem saveKp {vr new : ObjRef} (hne : vr ≠ new) (st : IrqState) (g : Vcpu) (en : Bool) : Kp (KpS st new g) (vcpuSave (some (vr, en)) : SMonad DetExt Unit) := by
  have hm : ∀ {γ : Type} (m : MachineMonad γ), Kp (KpS st new g) (doMachineOp m : SMonad DetExt γ) := fun _ => Kp.mop fun _ _ h => h
  have up : ∀ f, Kp (KpS st new g) (vcpuUpdate vr f : SMonad DetExt Unit) := fun f => Kp.upd fun σ ko h =>
    ⟨h.1, by simpa [vcpuAt, updHeap, Function.update_apply, hne.symm] using h.2⟩
  have sv : ∀ reg, Kp (KpS st new g) (vcpuSaveReg vr reg : SMonad DetExt Unit) := fun _ => Kp.bind (hm _) fun _ => up _
  unfold vcpuSave disableVirtTimer
  dsimp only
  repeat' first | exact hm _ | exact up _ | exact sv _ | exact Kp.pure _ | exact Kp.gets _ | apply Kp.bind | apply Kp.when | apply Kp.mapMx | apply Kp.mapM | intro _

theorem diffSet_rr {L : Type} (aag : PASA L) (l : L) (vr new : ObjRef) (en : Bool) (hc : aag.canRead vr) (hn : aag.canRead new) (hne : vr ≠ new)
    (st : IrqState) (n : Nat) (h64 : n ≤ 2 ^ 64) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : CurVcpu vr en n s ∧ VTimerSt st s ∧ ∃ g, vcpuAt s new = some g) (ht : CurVcpu vr en n t ∧ VTimerSt st t ∧ ∃ g, vcpuAt t new = some g)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((vcpuSave (some (vr, en)) >>= fun _ => vcpuRestore new >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }) s).1)
    (hy : y ∈ ((vcpuSave (some (vr, en)) >>= fun _ => vcpuRestore new >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨_, hI', hA', ia, ib⟩ := vcpuSave_rrk hc s t hI hA hs.1 ht.1 a ha b hb
  obtain ⟨g, hg⟩ := hs.2.2
  obtain ⟨g', hg'⟩ := ht.2.2
  have ka := saveKp hne st g en s ⟨hs.2.1, hg⟩ a ha
  have kb := saveKp hne st g' en t ⟨ht.2.1, hg'⟩ b hb
  exact restoreSet_rr aag l new hn st n h64 hI' hA' ⟨ka.1, ia.2.1, g, ka.2⟩ ⟨kb.1, ib.2.1, g', kb.2⟩ hx1 hy1

/-- `vcpuInvalidateActive` from the same current VCPU in both runs: disable it if active, then no current VCPU. -/
theorem inval_rr {L : Type} (aag : PASA L) (l : L) (c : Option (ObjRef × Bool)) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : s.archState.armCurrentVcpu = c) (ht : t.archState.armCurrentVcpu = c)
    {x y : Unit × State DetExt} (hx : x ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) s).1) (hy : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have step : RrK aag l (fun _ => True) (match c with | some (_, true) => vcpuDisable none | _ => (pure () : SMonad DetExt Unit)) := by
    split
    · exact vcpuDisable_none_rrk fun _ _ _ => trivial
    · exact RrK.pure ()
  rcases c with _ | ⟨_, _ | _⟩
  all_goals
    unfold vcpuInvalidateActive at hx hy
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    obtain rfl : a = (s.archState.armCurrentVcpu, s) := ha
    obtain rfl : b = (t.archState.armCurrentVcpu, t) := hb
    rw [hs] at hx1; rw [ht] at hy1
    dsimp only at hx1 hy1
    first
      | obtain ⟨u, hu, hx2⟩ := bind_mem hx1
        obtain ⟨v, hv, hy2⟩ := bind_mem hy1
        obtain ⟨_, hI', hA', _⟩ := step s t hI hA trivial trivial u hu v hv
        obtain rfl : x = ((), { u.2 with archState := { u.2.archState with armCurrentVcpu := none } }) := hx2
        obtain rfl : y = ((), { v.2 with archState := { v.2.archState with armCurrentVcpu := none } }) := hy2
        exact setCur_rr aag l hI' hA' none (fun z e' h => by simp [curVcpuOf] at h)
      | obtain rfl : x = ((), { s with archState := { s.archState with armCurrentVcpu := none } }) := hx1
        obtain rfl : y = ((), { t with archState := { t.archState with armCurrentVcpu := none } }) := hy1
        exact setCur_rr aag l hI hA none (fun z e' h => by simp [curVcpuOf] at h)

/-- Same VCPU, inactive: `isb`, enable it, mark it active. -/
theorem sameSet_rr {L : Type} (aag : PASA L) (l : L) (vr : ObjRef) (hc : aag.canRead vr) (st : IrqState) (n : Nat) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : CurVcpu vr false n s ∧ VTimerSt st s) (ht : CurVcpu vr false n t ∧ VTimerSt st t)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((doMachineOp isb >>= fun _ => vcpuEnable vr >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (vr, true) } }) s).1)
    (hy : y ∈ ((doMachineOp isb >>= fun _ => vcpuEnable vr >>= fun _ => NonDet.modify fun s : State DetExt =>
      { s with archState := { s.archState with armCurrentVcpu := some (vr, true) } }) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨_, hI1, hA1, i1, i2⟩ := RrK.hw (Inv := fun σ => CurVcpu vr false n σ ∧ VTimerSt st σ) (fun _ _ h => h) (HwF.lift _) (fun _ _ _ _ q => q) s t hI hA hs ht a ha b hb
  obtain ⟨c, hc1, hx2⟩ := bind_mem hx1
  obtain ⟨d, hd1, hy2⟩ := bind_mem hy1
  obtain ⟨_, hI2, hA2, _⟩ := vcpuEnable_rrk hc st a.2 b.2 hI1 hA1 i1.2 i2.2 c hc1 d hd1
  have q := vstAgree_of hc hI1 hA1 i1.1 i2.1
  obtain ⟨g, hg⟩ := i1.1.2.2
  have gb : vcpuAt b.2 vr = some g := by rw [← hg]; simp only [vcpuAt, kheap_eq_of_obs hI1 hA1 (Or.inl hc)]
  obtain ⟨_, nc, ec⟩ := est_vcpuEnable (vr := vr) a.2 g hg c hc1
  obtain ⟨_, nd, ed⟩ := est_vcpuEnable (vr := vr) b.2 g gb d hd1
  obtain rfl : x = ((), { c.2 with archState := { c.2.archState with armCurrentVcpu := some (vr, true) } }) := hx2
  obtain rfl : y = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (vr, true) } }) := hy2
  refine setCur_rr aag l hI2 hA2 _ (fun z e' h => ?_)
  simp only [curVcpuOf] at h
  by_cases e : z = vr
  · rw [if_pos e] at h
    obtain rfl := Option.some.inj h
    rw [nc, i1.1.2.1, ec, ed]; exact enable_agree q
  · rw [if_neg e] at h; exact absurd h (by simp)

/-- `vcpuFlush` with a current VCPU: save it, then invalidate. -/
theorem flush_rr {L : Type} (aag : PASA L) (l : L) (vr : ObjRef) (en : Bool) (hc : aag.canRead vr) (n : Nat) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : CurVcpu vr en n s) (ht : CurVcpu vr en n t)
    {x y : Unit × State DetExt} (hx : x ∈ ((vcpuFlush : SMonad DetExt Unit) s).1) (hy : y ∈ ((vcpuFlush : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hne : (some (vr, en) : Option (ObjRef × Bool)) ≠ none := by simp
  unfold vcpuFlush at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain rfl : a = (s.archState.armCurrentVcpu, s) := ha
  obtain rfl : b = (t.archState.armCurrentVcpu, t) := hb
  rw [hs.1] at hx1; rw [ht.1] at hy1
  unfold NonDet.when at hx1 hy1
  rw [if_pos hne] at hx1 hy1
  obtain ⟨u, hu, hx2⟩ := bind_mem hx1
  obtain ⟨v, hv, hy2⟩ := bind_mem hy1
  obtain ⟨_, hI', hA', ia, ib⟩ := vcpuSave_rrk hc s t hI hA hs ht u hu v hv
  exact inval_rr aag l (some (vr, en)) hI' hA' ia.1 ib.1 hx2 hy2

/-- State premises of `vcpuSwitch v`: the current VCPU is `c`, [S] `VTimerSt`, `n` list registers, the VCPUs involved are VCPU objects. -/
def SwP (st : IrqState) (n : Nat) (v : Option ObjRef) (c : Option (ObjRef × Bool)) (σ : State DetExt) : Prop :=
  σ.archState.armCurrentVcpu = c ∧ VTimerSt st σ ∧ σ.archState.armGicvcpuNumlistregs = n ∧
    (∀ vr en, c = some (vr, en) → ∃ g, vcpuAt σ vr = some g) ∧ ∀ new, v = some new → ∃ g, vcpuAt σ new = some g

/-- **`vcpuSwitch`** respects `ReadsEquiv`/`AffectsEquiv`: both runs start with the same current VCPU `c`; the VCPUs involved are readable. -/
theorem vcpuSwitch_rr {L : Type} (aag : PASA L) (l : L) (v : Option ObjRef) (c : Option (ObjRef × Bool)) (st : IrqState) (n : Nat) (h64 : n ≤ 2 ^ 64)
    (hr : ∀ vr en, c = some (vr, en) → aag.canRead vr) (hn : ∀ new, v = some new → aag.canRead new) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : SwP st n v c s) (ht : SwP st n v c t)
    {x y : Unit × State DetExt} (hx : x ∈ ((vcpuSwitch v : SMonad DetExt Unit) s).1) (hy : y ∈ ((vcpuSwitch v : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold vcpuSwitch at hx hy
  rcases v with _ | new <;> rcases c with _ | ⟨vr, en⟩
  all_goals
    dsimp only at hx hy
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain ⟨b, hb, hy1⟩ := bind_mem hy
    obtain rfl : a = (s.archState.armCurrentVcpu, s) := ha
    obtain rfl : b = (t.archState.armCurrentVcpu, t) := hb
    rw [hs.1] at hx1; rw [ht.1] at hy1
    dsimp only at hx1 hy1
  · obtain rfl : x = ((), s) := hx1
    obtain rfl : y = ((), t) := hy1
    exact ⟨hI, hA⟩
  · by_cases e : en = true
    · subst e; unfold NonDet.when at hx1 hy1; rw [if_pos rfl] at hx1 hy1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1; obtain ⟨w, hw, hy2⟩ := bind_mem hy1
      obtain rfl : x = ((), u.2) := hx2; obtain rfl : y = ((), w.2) := hy2
      exact disableSet_rr aag l vr (hr vr true rfl) n hI hA ⟨hs.1, hs.2.2.1, hs.2.2.2.1 vr true rfl⟩ ⟨ht.1, ht.2.2.1, ht.2.2.2.1 vr true rfl⟩ hu hw
    · unfold NonDet.when at hx1 hy1; rw [if_neg e] at hx1 hy1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1; obtain ⟨w, hw, hy2⟩ := bind_mem hy1
      obtain rfl : u = ((), s) := hu; obtain rfl : w = ((), t) := hw
      obtain rfl : x = ((), s) := hx2; obtain rfl : y = ((), t) := hy2
      exact ⟨hI, hA⟩
  · exact restoreSet_rr aag l new (hn new rfl) st n h64 hI hA ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2 new rfl⟩ ⟨ht.2.1, ht.2.2.1, ht.2.2.2.2 new rfl⟩ hx1 hy1
  · by_cases e : vr = new
    · subst e; rw [if_neg (by simp)] at hx1 hy1
      by_cases b : en = true
      · unfold NonDet.when at hx1 hy1; rw [if_neg (by simp [b])] at hx1 hy1
        obtain rfl : x = ((), s) := hx1
        obtain rfl : y = ((), t) := hy1
        exact ⟨hI, hA⟩
      · obtain rfl : en = false := by simpa using b
        unfold NonDet.when at hx1 hy1; rw [if_pos (by simp)] at hx1 hy1
        exact sameSet_rr aag l vr (hr vr false rfl) st n hI hA ⟨⟨hs.1, hs.2.2.1, hs.2.2.2.1 vr false rfl⟩, hs.2.1⟩ ⟨⟨ht.1, ht.2.2.1, ht.2.2.2.1 vr false rfl⟩, ht.2.1⟩ hx1 hy1
    · rw [if_pos e] at hx1 hy1
      exact diffSet_rr aag l vr new en (hr vr en rfl) (hn new rfl) e st n h64 hI hA ⟨⟨hs.1, hs.2.2.1, hs.2.2.2.1 vr en rfl⟩, hs.2.1, hs.2.2.2.2 new rfl⟩ ⟨⟨ht.1, ht.2.2.1, ht.2.2.2.1 vr en rfl⟩, ht.2.1, ht.2.2.2.2 new rfl⟩ hx1 hy1

end

end Fl4ProofsA64.P4
