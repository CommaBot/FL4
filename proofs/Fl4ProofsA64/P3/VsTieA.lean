/-
P3 (aarch64, A64-P3 S3 gen 12, from VS gens 1–4's `P3/VsRelA`): **the parts of the VSpace relation that read the
joint relation's vocabulary** — split off `P3/VsRelA` when `VsRelA` became a field of `JAtZA` (Architect ruling
15:08Z: `P3/JointA` imports `P3/VsRelA`, so `VsRelA` itself cannot import `P3/FrameA` / `P3/JointA`).

* (`VsRelA.of_specSlot`, VS gen 1, moved to `P3/FrameA`: `JAtZAX.of_slot` uses it.)
* **The hardware-root tie** (VS gen 1–2, unchanged): `vtCapA`, `vmRootA` (l4v `set_vm_root`'s choice), `HwS1TieA Z σ`
  (`Z.hw = vmRootA σ σ.curThread`), `vcpuOfA`, `vmS2RootA` (FL4's `set_stage2_root` choice), `HwS2TieA s2 σ`,
  **`HwTieA Z s2 σ`** (a flat predicate beside `JAtZA`, `s2` a parameter: ruling 14:12Z / 15:01Z item 3) and their
  spec-side frames.

No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.FrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## The hardware-root tie -/

/-- The cap in a thread's slot 1 (`tcb_vtable`), if the thread is a TCB. -/
def vtCapA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option Fl4SpecA64.Cap :=
  match σ.kheap t with
  | some (.tcb x) => Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex 1)
  | _ => none

/-- **The root `set_vm_root t` installs** (module docstring; l4v `set_vm_root`: `arm_context_switch pt asid` for a
mapped `VSRootPT_T` cap whose ASID's `vspace_for_asid` is its table, else `set_global_user_vspace`). -/
def vmRootA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : HwRootA :=
  match vtCapA σ t with
  | some (.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, _)))) =>
      if Fl4SpecA64.vspaceForAsid asid σ = some pt then ⟨pt, some asid⟩
      else ⟨σ.archState.armUsGlobalVspace, none⟩
  | _ => ⟨σ.archState.armUsGlobalVspace, none⟩

/-- **The Stage-1 tie** (module docstring; x86 `x64_current_cr3`): the ghost root is what `set_vm_root` of the
current thread installs. -/
def HwS1TieA (Z : XSetsA) (σ : Fl4SpecA64.State Unit) : Prop := Z.hw = vmRootA σ σ.curThread

/-- The VCPU bound to a thread (l4v `tcb_vcpu`), if the thread is a TCB. -/
def vcpuOfA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option Fl4SpecA64.ObjRef :=
  match σ.kheap t with
  | some (.tcb x) => x.tcbArch.tcbVcpu
  | _ => none

/-- **The Stage-2 root `set_vm_root t` installs for a VCPU thread** (gen 2, ruling Q4; FL4 `set_stage2_root`,
`vspace.rs` 345–353): the thread's slot-1 cap an assigned Stage-2 VSpace cap whose ASID still names it as a
Stage-2 root (`ept::find`, `Ext/Stage2` `findExtRoot .stage2`): that root and ASID; else `none` (VTTBR_EL2 `0`,
VMID `0`). -/
def vmS2RootA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option HwRootA :=
  match vtCapA σ t with
  | some (.archObjectCap (.ext (.stage2VSpaceCap r (some asid)))) =>
      if Fl4SpecA64.vspaceForAsid asid σ = some r ∧ Fl4SpecA64.rootKindAt σ r = .stage2 then some ⟨r, some asid⟩
      else none
  | _ => none

/-- **The Stage-2 tie** (gen 2, ruling Q4): when the current thread has a bound VCPU, the ghost Stage-2 root `s2`
(VTTBR_EL2: `none` for `0`) is what FL4's `set_vm_root` installs (`set_kernel_vm_root` + `set_stage2_root`); vacuous
for a thread with no VCPU (every thread at `w0` / `w1`, where `Z.V = ∅`). The ghost `s2` is not a field of
`XSetsA` (JointA is not edited): a parameter until the merge (handoff). The `TS_RUNNING_VM` case (a native thread
running a guest's Stage-2 root, `vspace.rs` 394–402) is not covered: no Stage-2 operation yet. -/
def HwS2TieA (s2 : Option HwRootA) (σ : Fl4SpecA64.State Unit) : Prop :=
  vcpuOfA σ σ.curThread ≠ none → s2 = vmS2RootA σ σ.curThread

/-- **The hardware-root tie** (module docstring; gen 2: the Stage-1 / Stage-2 split of ruling Q4). -/
def HwTieA (Z : XSetsA) (s2 : Option HwRootA) (σ : Fl4SpecA64.State Unit) : Prop :=
  HwS1TieA Z σ ∧ HwS2TieA s2 σ

/-- A thread without a VCPU makes the Stage-2 tie vacuous. -/
theorem HwS2TieA.of_none {s2 : Option HwRootA} {σ : Fl4SpecA64.State Unit} (h : vcpuOfA σ σ.curThread = none) :
    HwS2TieA s2 σ := fun h' => absurd h h'

/-- A thread whose slot 1 holds no mapped `VSRootPT_T` cap runs on the global user VSpace. -/
theorem vmRootA_global {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef}
    (h : ∀ pt asid v, vtCapA σ t ≠ some (.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, v))))) :
    vmRootA σ t = ⟨σ.archState.armUsGlobalVspace, none⟩ := by
  unfold vmRootA
  split
  next pt asid v heq => exact absurd heq (h pt asid v)
  next => rfl

/-- The Stage-1 tie across a spec step that keeps the current thread's TCB, the global VSpace, and
`vspace_for_asid`. -/
theorem HwS1TieA.of_spec {Z : XSetsA} {σ σ' : Fl4SpecA64.State Unit} (h : HwS1TieA Z σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hg : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ) : HwS1TieA Z σ' := by
  unfold HwS1TieA at h ⊢
  rw [h, hc]
  have e : vtCapA σ' σ.curThread = vtCapA σ σ.curThread := by unfold vtCapA; rw [hk]
  unfold vmRootA
  rw [e, hg]
  simp only [hv]

/-- The Stage-2 tie across the same steps, the root kinds kept. -/
theorem HwS2TieA.of_spec {s2 : Option HwRootA} {σ σ' : Fl4SpecA64.State Unit} (h : HwS2TieA s2 σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ)
    (hr : ∀ r, Fl4SpecA64.rootKindAt σ' r = Fl4SpecA64.rootKindAt σ r) : HwS2TieA s2 σ' := by
  unfold HwS2TieA at h ⊢
  have e : vtCapA σ' σ.curThread = vtCapA σ σ.curThread := by unfold vtCapA; rw [hk]
  have ev : vcpuOfA σ' σ.curThread = vcpuOfA σ σ.curThread := by unfold vcpuOfA; rw [hk]
  rw [hc, ev]
  intro hn
  rw [h hn]
  unfold vmS2RootA
  rw [e]
  simp only [hv, hr]

/-- **The tie across a spec step** keeping the current thread's TCB, the global VSpace, `vspace_for_asid` and the
root kinds. -/
theorem HwTieA.of_spec {Z : XSetsA} {s2 : Option HwRootA} {σ σ' : Fl4SpecA64.State Unit} (h : HwTieA Z s2 σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hg : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ)
    (hr : ∀ r, Fl4SpecA64.rootKindAt σ' r = Fl4SpecA64.rootKindAt σ r) : HwTieA Z s2 σ' :=
  ⟨h.1.of_spec hc hk hg hv, h.2.of_spec hc hk hv hr⟩

end

end Fl4ProofsA64.P3
