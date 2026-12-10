/-
P3 (aarch64, A64 P6 guest-A, Wave-11 slot 3, E4/E11 stage 4): **the VM-exit tops at a `runningVM` current thread: whole-record witnesses (E4, E11).**

`rwvm3_enter` (`P3/A64WitRichVm3A`) puts `w1r` at the guest-run state `rwvm4S`: the root TCB is current and `TS_RUNNING_VM` with
`RUN_VCPU = vb`, `vb.RUN_CALLER = root`, the scheduler action `resumeCurThread`, a live SC `SCb`. This module derives the guest entry
facts there (`rwvm4_en : VcpuEntryA`, from `rich_J`'s `JSyscallA` fields, as the spec step changes only the root TCB and `vb`), and
instantiates `ExitEntryHyps.ofVmExit` / `VppiEntryHyps.ofVmExit` (`P3/A64WitVmHypsA`) at the record `J` of `rwvm3_enter`:

* **E4**: `rich_runExitVm_hyps`: every premise of `kernelEntry_runExitA` at the guest-run record, `ExitEntryHyps` (`stop = 0`, `.interrupt`);
* **E11**: `rich_runVppiVm_hyps`: every premise of `kernelEntry_runVppiA` there, `VppiEntryHyps` (`irq = 27`);
* their conclusions: `rich_runExitVm_top`, `rich_runVppiVm_top` (`ExitEntryHyps.concl`, `VppiEntryHyps.concl`).

Hypotheses: those of `rich_J` (`hsl`, `hr`), the arch clock at the entry. Named premises: [P] `OpaqueWA`. New module; no existing statement
changed. The root-as-guest state is a witness of binder satisfiability at a `runningVM` current thread, not reachability from `w1r`.
-/
import Fl4ProofsA64.P3.A64WitRichVm3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.OuterEntry

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA)

set_option quotPrecheck false
local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw
local notation "IA" => (IB : U64).val
local notation "IE" => (IB : U64).val + 1 * 8192
local notation "κr" => w1SchedScCoreA IB
local notation "Mr" => richMA IB 1
local notation "ipa" => Wit2.ar1_plat.ipa

/-- **The guest-run spec state** (`rwvm3_enter`'s). -/
def rwvm4S (c0 : WitMsg) (mt sl : U64) (uw : U64 → U64) (a0 a2 : U64) : Fl4SpecA64.State Unit :=
  rwvm3S10 (rwvm2S (richWSA c0 KB IB 1 wNow mt sl uw) (witTcbRA c0) vcpuBA) (bwv VBn) (bwv RTb)
    { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } } { vcpuBA with vcpuTcb := none } a0 a2

theorem rwvm4_ko {a0 a2 : U64} {p : Fl4SpecA64.ObjRef} (h1 : p ≠ specPtr (bwv VBn)) (h2 : p ≠ specPtr (bwv RTb)) :
    (rwvm4S c0 mt sl uw a0 a2).kheap p = (σ2).kheap p := by
  unfold rwvm4S rwvm3S10 rwvm2S
  rw [Fl4ProofsA64.P3.Vcpu.updKSc_other _ h2, Fl4ProofsA64.P3.Vcpu.updKSc_other _ h1,
    Fl4ProofsA64.P3.Vcpu.updKSc_other _ h1, Fl4ProofsA64.P3.Vcpu.updKSc_other _ h2]

theorem rwvm4_kt {a0 a2 : U64} : (rwvm4S c0 mt sl uw a0 a2).kheap (specPtr (bwv RTb)) =
    some (.tcb { { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } } with
      tcbState := .ext .runningVM,
      tcbExt := { (witTcbRA c0).tcbExt with tcbRunVcpu := some (specPtr (bwv VBn)) } }) :=
  updKSc_same _ _ _

/-- **The guest entry facts at the guest-run state** (`VcpuEntryA`): from `rich_J`'s fields; the spec step changes only the root
TCB (`runningVM`, `RUN_VCPU`) and `vb`. -/
theorem rwvm4_en (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (a0 a2 : U64) : VcpuEntryA (rwvm4S c0 mt sl uw a0 a2) Mr := by
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have hkt0 := rwvm3_hkt0 (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have hkv0 := rwvm3_hkv0 (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have offSc : ∀ p y n, (σ2).kheap p = some (.schedContext y n) → p ≠ specPtr (bwv VBn) ∧ p ≠ specPtr (bwv RTb) :=
    fun p y n h => ⟨fun e => (by rw [e, hkv0] at h; cases h), fun e => (by rw [e, hkt0] at h; cases h)⟩
  have kt := rwvm4_kt (c0 := c0) (mt := mt) (sl := sl) (uw := uw) (a0 := a0) (a2 := a2)
  refine { curInv := ?_, offReady := ?_, actIdle := ?_, curScNotIdle := J0.curScNotIdle, ctAct := ?_, act := rfl, ctRun := ?_ }
  · refine { tcb := ?_, sc := ?_, active := ?_, notRel := J0.curInv.notRel }
    · obtain ⟨t, ht, hsc, hq⟩ := J0.curInv.tcb
      have ht' : (σ2).kheap (specPtr (bwv RTb)) = some (.tcb t) := ht
      rw [hkt0] at ht'; cases ht'
      exact ⟨_, kt, hsc, rfl⟩
    · obtain ⟨y, n, h⟩ := J0.curInv.sc
      obtain ⟨o1, o2⟩ := offSc _ _ _ h
      exact ⟨y, n, (rwvm4_ko (p := (σ2).curSc) o1 o2).trans h⟩
    · obtain ⟨y0, n0, h0⟩ := J0.curInv.sc
      obtain ⟨o1, o2⟩ := offSc _ _ _ h0
      intro hne y n h
      exact J0.curInv.active hne y n ((rwvm4_ko (p := (σ2).curSc) o1 o2).symm.trans h)
  · intro y n h
    obtain ⟨y0, n0, h0⟩ := J0.curInv.sc
    obtain ⟨o1, o2⟩ := offSc _ _ _ h0
    exact J0.offReady y n ((rwvm4_ko (p := (σ2).curSc) o1 o2).symm.trans h)
  · refine ⟨fun t h => ?_, ?_⟩
    · have e : (rwvm4S c0 mt sl uw a0 a2).schedulerAction = .resumeCurThread := rfl
      rw [e] at h; cases h
    · obtain ⟨t, ht, hsc, hst, hrel⟩ := J0.actIdle.2
      have h1 : (σ2).idleThread ≠ specPtr (bwv VBn) := fun e => by rw [e, hkv0] at ht; cases ht
      have h2 : (σ2).idleThread ≠ specPtr (bwv RTb) := fun e => by
        rw [e, hkt0] at ht; cases ht
        exact absurd hst (by simp [witTcbRA, rootTcbBA, rootTcbA])
      exact ⟨t, (rwvm4_ko (p := (σ2).idleThread) h1 h2).trans ht, hsc, hst, hrel⟩
  · intro x hx
    have hx' : (rwvm4S c0 mt sl uw a0 a2).kheap (specPtr (bwv RTb)) = some (.tcb x) := hx
    rw [kt] at hx'; cases hx'
    exact Or.inr (Or.inr (Or.inr rfl))
  · intro x hx
    have hx' : (rwvm4S c0 mt sl uw a0 a2).kheap (specPtr (bwv RTb)) = some (.tcb x) := hx
    rw [kt] at hx'; cases hx'
    exact Or.inr (Or.inr ⟨rfl, by simp⟩)

/-- **E4: every premise of `kernelEntry_runExitA` at a `runningVM` current thread**, whole-record (`J` is `JStage3A` at the guest-run
state `rwvm4S`). `stop = 0` (`.interrupt`). [P] `OpaqueWA`. -/
theorem rich_runExitVm_hyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA), Nonempty (ExitEntryHyps bst AR1 (fun _ _ => True) (richWZA KB IB 1)
      (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr Mr Wit3.WClock' s' a' (rwvm4S c0 mt sl uw a0 a2) (richWZA KB IB 1).Cs Wit2.witTm
      (gapViewA bst AR1 (kBodyA bst AR1 s' a' (kRunExitE 0#u64 0#u64 0#u64 0#u64 .interrupt)))
      0#u64 .interrupt 0#u64 0#u64 0#u64) := by
  have ha' : Wit3.WClock' a (σ2).machineState := by unfold Wit3.WClock'; exact ⟨by rw [ha], by rw [ha]⟩
  obtain ⟨s', a', J2, hCl⟩ := rwvm3_enter (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha' a0 a2 ha2
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have I := rich_entryIn (c0 := c0) (mt := mt) (uw := uw) O hsl hr a ha
  exact ⟨s', a', ⟨ExitEntryHyps.ofVmExit O J2 (rich_hCs O) (rwvm4_en O hsl hr a a0 a2) hCl J0.validTime I.C I.hNow
    (stop := 0#u64) (stopSpec := .interrupt) (by unfold Fl4SpecA64.RunStop.word; rfl) (by decide) 0#u64 0#u64 0#u64⟩⟩

/-- **E11: every premise of `kernelEntry_runVppiA` at a `runningVM` current thread**, whole-record. `irq = 27`. -/
theorem rich_runVppiVm_hyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA), Nonempty (VppiEntryHyps bst AR1 (fun _ _ => True) (richWZA KB IB 1)
      (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr Mr Wit3.WClock' s' a' (rwvm4S c0 mt sl uw a0 a2) (richWZA KB IB 1).Cs Wit2.witTm
      (gapViewA bst AR1 (kBodyA bst AR1 s' a' (kRunVppiE 27#u64))) 27#u64) := by
  have ha' : Wit3.WClock' a (σ2).machineState := by unfold Wit3.WClock'; exact ⟨by rw [ha], by rw [ha]⟩
  obtain ⟨s', a', J2, hCl⟩ := rwvm3_enter (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha' a0 a2 ha2
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have I := rich_entryIn (c0 := c0) (mt := mt) (uw := uw) O hsl hr a ha
  exact ⟨s', a', ⟨VppiEntryHyps.ofVmExit O J2 (rich_hCs O) (rwvm4_en O hsl hr a a0 a2) hCl J0.validTime I.C I.hNow 27#u64⟩⟩

/-- **E4, the conclusion of `kernelEntry_runExitA` at the guest-run record** (`ExitEntryHyps.concl`). -/
theorem rich_runExitVm_top (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA), kCodeA bst AR1 s' a' (kRunExitE 0#u64 0#u64 0#u64 0#u64 .interrupt) ⦃ out =>
      StepPostA (KExitA bst AR1 (fun _ _ => True) ipa Mr)
        (kOpA (kRunExitE 0#u64 0#u64 0#u64 0#u64 .interrupt) >>= fun _ =>
          Fl4SpecA64.fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 s' a' (kRunExitE 0#u64 0#u64 0#u64 0#u64 .interrupt))))
        (rwvm4S c0 mt sl uw a0 a2) out ⦄ := by
  obtain ⟨s', a', ⟨H⟩⟩ := rich_runExitVm_hyps (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha a0 a2 ha2
  exact ⟨s', a', H.concl⟩

/-- **E11, the conclusion of `kernelEntry_runVppiA` at the guest-run record** (`VppiEntryHyps.concl`). -/
theorem rich_runVppiVm_top (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA), kCodeA bst AR1 s' a' (kRunVppiE 27#u64) ⦃ out =>
      StepPostA (KExitA bst AR1 (fun _ _ => True) ipa Mr)
        (kOpA (kRunVppiE 27#u64) >>= fun _ =>
          Fl4SpecA64.fl4Finish kLimitA (gapViewA bst AR1 (kBodyA bst AR1 s' a' (kRunVppiE 27#u64))))
        (rwvm4S c0 mt sl uw a0 a2) out ⦄ := by
  obtain ⟨s', a', ⟨H⟩⟩ := rich_runVppiVm_hyps (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha a0 a2 ha2
  exact ⟨s', a', H.concl⟩

end

end Fl4ProofsA64.P3.Wit.RE
