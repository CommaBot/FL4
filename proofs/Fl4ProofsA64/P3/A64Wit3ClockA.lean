/-
P3 (aarch64, A64-P4 non-vacuity witness for the VM-exit tops, part 1): **the clock and arch premises of
`VcpuExitInA` at the model arch.**

* `WClock'`: the clock relation of the VM-exit witness. `Wit2.WClock` (`a.ms = ms`) is too strong for `VcpuExitInA.hClFr`
  (a relation that forgets everything but `timeState` / `lastMachineTime`); `WClock'` keeps exactly those two fields,
  and `ar1_now'` is `NowAgreeA` at it. The Send witness keeps `WClock`.
* `ArchKeepPi` / `set_vm_root_pi`: **`set_vm_root` keeps a projection of the arch state** when the three arch writes
  (`set_vspace`, `set_high_vspace`, `set_stage2_vspace`) do, for *every* store and thread pointer (no record guard), and
  leaves the store alone. Generalises `P1/QueueSwitch.set_vm_root_same`.
* `ar1_clVm` (`hClVm`), `ar1_clFlushState`, `ar1_clMask`, `ar1_vcpuPlat` (`VcpuPlatAgreeA`), `ar1_vcpuKeeps`
  (`VcpuArchKeepsA`), `ar1_vcpuVmRoot` (`VcpuVmRootA`): the [P] premises of the exit tops, at `AR := True`.

Named premises: [P] `OpaqueWA` (only for `VcpuPlatAgreeA.gic`: GICv2). New module.
-/
import Fl4ProofsA64.P3.A64Wit2ArchA
import Fl4ProofsA64.P3.VcpuPremisesA
import Fl4ProofsA64.P1.QueueSwitch
import Fl4ProofsA64.P1.QueueVsFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Wit2 Fl4SpecA64

noncomputable section

section generic
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {π : A → MachineState}

/-- The three arch writes `set_vm_root` makes keep the projection `π`. -/
structure ArchKeepPi (ar : machine.Arch A) (π : A → MachineState) : Prop where
  set_vspace : ∀ a r i, ar.set_vspace a r i ⦃ a' => π a' = π a ⦄
  set_high_vspace : ∀ a r i, ar.set_high_vspace a r i ⦃ a' => π a' = π a ⦄
  set_stage2_vspace : ∀ a r i, ar.set_stage2_vspace a r i ⦃ a' => π a' = π a ⦄

theorem one_of_two {m : Result (S × A)} {s : S} (h : m ⦃ s' _ => s' = s ⦄) : m ⦃ r => r.1 = s ⦄ :=
  WP.spec_mono h fun r e => by
    obtain ⟨s', a'⟩ := r
    simpa only [WP.uncurry'_pair] using e

/-- Sequencing: a first step that keeps the store and `π`, then a continuation that does so at every arch state. -/
theorem bind_both {m : Result (S × A)} {f : S × A → Result (S × A)} {s : S} {a : A}
    (hm : m ⦃ r => r.1 = s ∧ π r.2 = π a ⦄)
    (hf : ∀ a1, f (s, a1) ⦃ r => r.1 = s ∧ π r.2 = π a1 ⦄) :
    (m >>= f) ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ := by
  refine WP.spec_bind hm ?_
  rintro ⟨s1, a1⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1
  exact WP.spec_mono (hf a1) fun r h => ⟨h.1, h.2.trans e2⟩

include L in
theorem set_kernel_vm_root_both (K : ArchKeepPi ar π) (hA : P0.ArchTotal ar) (s : S) (a : A) :
    vspace.set_kernel_vm_root st ar s a ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.set_kernel_vm_root
  refine WP.spec_bind (P0.vspace.kernel_root.p0 st s hS) fun k _ => ?_
  refine WP.spec_bind (K.set_high_vspace a 0#u64 0#u64) fun a1 e1 => ?_
  refine WP.spec_bind (K.set_vspace a1 k 0#u64) fun a2 e2 => ?_
  exact (WP.spec_ok _).2 ⟨rfl, e2.trans e1⟩

theorem stage2_leaf (K : ArchKeepPi ar π) (s : S) (a : A) (x y : U64) :
    (do let a1 ← ar.set_stage2_vspace a x y; ok (s, a1) : Result (S × A)) ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ :=
  WP.spec_bind (K.set_stage2_vspace a x y) fun _ h => (WP.spec_ok _).2 ⟨rfl, h⟩

include L in
theorem set_stage2_root_both (K : ArchKeepPi ar π) (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb) :
    vspace.set_stage2_root st ar s a t ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ := by
  have := L.total
  unfold vspace.set_stage2_root
  refine WP.spec_bind (P0.obj.Tcb.slot.p0 t layout.tcb.SLOT_VTABLE) fun s1 _ => ?_
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st s1 s this) fun c _ => ?_
  cases c <;> first | exact stage2_leaf K s a _ _ | skip
  all_goals (dsimp only; repeat' (first | exact stage2_leaf K s a _ _ | step | split))
  all_goals (trace_state; fail "arm")

include L in
theorem set_vm_root_pml4_both (K : ArchKeepPi ar π) (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (ptr asid : U64) :
    (do
      let i1 ← obj.Tcb.state st t s
      let high ←
        if i1 = sched.TS_RUNNING_VM
        then ok 0#u64
        else vspace.high_root_of st s t
      let t1 ←
        if high = 0#u64
        then
          do
          let a2 ← ar.set_high_vspace a 0#u64 asid
          ar.set_vspace a2 ptr asid
        else
          do
          let a2 ← ar.set_vspace a ptr asid
          ar.set_high_vspace a2 high asid
      ok (s, t1)) ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ := by
  refine WP.spec_bind (P0.obj.Tcb.state.p0 st t s L.total) fun i1 _ => ?_
  refine WP.spec_bind (show (if i1 = sched.TS_RUNNING_VM then ok 0#u64 else vspace.high_root_of st s t)
      ⦃ _ => True ⦄ from ?_) fun high _ => ?_
  · by_cases hi : i1 = sched.TS_RUNNING_VM
    · rw [if_pos hi]; exact (WP.spec_ok _).2 trivial
    · rw [if_neg hi]; exact high_root_of_ro s t
  · refine WP.spec_bind ?_ fun t1 (e : π t1 = π a) => (WP.spec_ok _).2 ⟨rfl, e⟩
    by_cases hh : high = 0#u64
    · rw [if_pos hh]
      refine WP.spec_bind (K.set_high_vspace _ _ _) fun a2 e1 => ?_
      exact WP.spec_mono (K.set_vspace a2 ptr asid) fun a3 e2 => e2.trans e1
    · rw [if_neg hh]
      refine WP.spec_bind (K.set_vspace _ _ _) fun a2 e1 => ?_
      exact WP.spec_mono (K.set_high_vspace a2 high asid) fun a3 e2 => e2.trans e1

set_option maxHeartbeats 4000000 in
include L in
/-- **`set_vm_root` keeps the store and a projection of the arch state, at every store and thread pointer.** -/
theorem set_vm_root_pi (K : ArchKeepPi ar π) (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb) :
    vspace.set_vm_root st ar s a t ⦃ r => r.1 = s ∧ π r.2 = π a ⦄ := by
  have := L.total
  unfold vspace.set_vm_root
  refine WP.spec_bind (P0.vcpu.bound.p0 st s t this) fun i _ => ?_
  by_cases hi : (i != 0#u64) = true
  · rw [if_pos hi]
    exact bind_both (set_kernel_vm_root_both K hA s a) fun a1 => set_stage2_root_both K hA s a1 t
  · rw [if_neg hi]
    refine WP.spec_bind (P0.obj.Tcb.slot.p0 t layout.tcb.SLOT_VTABLE) fun s1 _ => ?_
    refine WP.spec_bind (P0.obj.Slot.cap.p0 st s1 s this) fun c _ => ?_
    refine bind_both ?_ ?_
    · repeat' (first
        | exact set_kernel_vm_root_both K hA s a
        | exact set_vm_root_pml4_both K hA s a t _ _
        | step
        | split)
    · intro a1
      try dsimp only
      repeat' (first
        | exact set_stage2_root_both K hA s a1 _
        | exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
        | step
        | split)

end generic

/-! ## The model arch -/

/-- **The clock relation of the VM-exit witness**: the arch state's clock agrees with the spec's on the two fields the
raw counter reads and writes. -/
def WClock' (a : WA) (ms : MachineState) : Prop :=
  a.ms.timeState = ms.timeState ∧ a.ms.lastMachineTime = ms.lastMachineTime

theorem WClock'.of_eq {a : WA} {ms : MachineState} (h : WClock a ms) : WClock' a ms :=
  ⟨by rw [h], by rw [h]⟩

/-- **`NowAgreeA` at `WClock'`.** -/
theorem ar1_now' : NowAgreeA AR1 WClock' := by
  intro a ms h
  obtain ⟨h1, h2⟩ := h
  refine (WP.spec_ok _).2 ⟨?_, ?_, ?_⟩
  · show fl4RawCounterOracle (a.ms.timeState + 1) = rawNextA ms
    simp only [rawNextA, h1]
  · show a.ms.timeState + 1 = ms.timeState + 1
    rw [h1]
  · show rawNextA a.ms = rawNextA ms
    simp only [rawNextA, h1]

/-- The model arch's three root writes leave the machine state alone. -/
theorem ar1_keepPi : ArchKeepPi AR1 (fun a : WA => a.ms) where
  set_vspace a r i := by
    show (ok (if r = a.s1.1 ∧ i = a.s1.2 then a else { a with s1 := (r, i), hi := (0#u64, 0#u64) }) : Result WA)
      ⦃ a' => a'.ms = a.ms ⦄
    rw [WP.spec_ok]
    split <;> rfl
  set_high_vspace a r i := by
    show (ok { a with hi := (r, i) } : Result WA) ⦃ a' => a'.ms = a.ms ⦄
    exact (WP.spec_ok _).2 rfl
  set_stage2_vspace a r i := by
    show (ok { a with s2 := (r, i) } : Result WA) ⦃ a' => a'.ms = a.ms ⦄
    exact (WP.spec_ok _).2 rfl

/-- **`VcpuExitInA.hClVm` at the model arch** (every store, every thread pointer). -/
theorem ar1_clVm {S : Type} {st : machine.Store S} [LawfulStore st] :
    ∀ (s' : S) (a' : WA) (ms : MachineState) (u : U64), WClock' a' ms →
      vspace.set_vm_root st AR1 s' a' u ⦃ r => WClock' r.2 ms ⦄ := by
  intro s a ms u h
  refine WP.spec_mono (set_vm_root_pi (π := fun a : WA => a.ms) ar1_keepPi ar1_total s a u) ?_
  intro r e
  have e' : r.2.ms = a.ms := e.2
  exact ⟨by rw [e']; exact h.1, by rw [e']; exact h.2⟩

/-- **`VcpuExitInA.hClFlushState`.** -/
theorem ar1_clFlushState : ∀ (a' : WA) (ms : MachineState) (vc om : U64), WClock' a' ms →
    AR1.vcpu_flush_state a' vc om ⦃ a'' => WClock' a'' ms ⦄ :=
  fun _ _ _ _ h => (WP.spec_ok _).2 h

/-- **`kernelEntry_runVppiA.hClMask`.** -/
theorem ar1_clMask : ∀ (a' : WA) (ms : MachineState) (irq : U64) (b : Bool), WClock' a' ms →
    AR1.mask_irq a' irq b ⦃ a'' => WClock' a'' ms ⦄ :=
  fun _ _ _ _ h => (WP.spec_ok _).2 h

/-- **`VcpuExitInA.hClFr`**: `WClock'` forgets everything but the two clock fields. -/
theorem wclock'_fr : ∀ (a' : WA) (ms ms' : MachineState), WClock' a' ms → ms'.timeState = ms.timeState →
    ms'.lastMachineTime = ms.lastMachineTime → WClock' a' ms' :=
  fun _ _ _ h h1 h2 => ⟨h.1.trans h1.symm, h.2.trans h2.symm⟩

/-- **`VcpuPlatAgreeA` at the model arch** (GICv2). -/
theorem ar1_vcpuPlat (O : OpaqueWA) : VcpuPlatAgreeA AR1 where
  midr _ := rfl
  vtr _ := rfl
  gic _ := ⟨0#u64, rfl, by rw [O.v2]; decide⟩

/-- **`VcpuArchKeepsA` at the model arch** (the trivial root relation). -/
theorem ar1_vcpuKeeps : VcpuArchKeepsA AR1 (fun (_ : WA) (_ : HwRootA) => True) where
  vcpu_flush := by intros; exact (WP.spec_ok _).2 trivial
  vcpu_flush_state := by intros; exact (WP.spec_ok _).2 trivial
  fpu_flush := by intros; exact (WP.spec_ok _).2 trivial
  fpu_release := by intros; exact (WP.spec_ok _).2 trivial
  mask_irq := by intros; exact (WP.spec_ok _).2 trivial

/-- **`VcpuVmRootA` at the model arch.** -/
theorem ar1_vcpuVmRoot {S : Type} {st : machine.Store S} [LawfulStore st] :
    VcpuVmRootA st AR1 (fun (_ : WA) (_ : HwRootA) => True) where
  set_vm_root s a h t _ :=
    WP.spec_mono (vspace.set_vm_root.same ar1_total s a t) fun r e => ⟨e, h, trivial⟩

/-- **`VcpuExitInA.hNowAR`** at the trivial root relation. -/
theorem ar1_nowAR : ∀ (a0 : WA) (h : HwRootA), True → AR1.now a0 ⦃ r => True ⦄ :=
  fun _ _ _ => (WP.spec_ok _).2 trivial

end

end Fl4ProofsA64.P3.Wit3
