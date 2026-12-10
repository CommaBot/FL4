/-
P3 (aarch64, A64-P3 VS gen 1): **the VSpace boot witness at A64-Boot's `w0`** — `VsRelA`, the spec invariant
`SpecVsA` and the hardware-root tie `HwTieA` at the pair `jbootA_w0` relates (implementation `bootS kb ib nc r now
mt`, abstract `bootSA kb ib nc now mt`, ghosts `bootZA kb ib nc`).

* **`boot_asidW`**: every ASID-table word of `w0` is `0` (the block's words past the nodes that `ksW` does not set);
* **`boot_vsRelA`**: `VsRelA ∅ ∅ Lv ∅ ∅` at `w0` (no pool, table or window; the spec's ASID table is
  `init_arch_state`'s empty one), for any `Lv` (as `boot_sysInvA`'s `Lv`); `Stage2CoreA` / `HighVSpaceCoreA` already
  have `X = Y = ∅` there (`bootZA`);
* **`boot_specVsA`**: `SpecVsA` at `bootSA` (no pool, page table or FL4 root in the boot heap);
* **`boot_hwTieA`** (gen 2: for every Stage-2 ghost `s2`, the Stage-2 part vacuous, `boot_vcpuOfA`):
  `HwTieA (bootZA kb ib nc) s2 (bootSA kb ib nc now mt)`: the boot ghost root `bootHwA` (l4v's global
  user VSpace, no ASID) is what `set_vm_root` of core 0's idle thread installs (its slot 1 is null);
* **`boot_vsA_ex`**: all three at A64-Boot's concrete layout (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores).

Not covered: `w1` (A64-Boot's `BootW1`: the root task's ASID pool, VSpace root and the 0 → 0 → 2 → L3 walk); sized
in the handoff. No named premise; the layout facts are A64-Boot's `BootLay` (`BootLayA` for the idle area).
-/
import Fl4ProofsA64.P3.VsInvA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.JBootW0A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

section
variable {kb ib r now mt : U64} {nc : Nat}

/-- **`VsRelA` at `w0`** (module docstring; gen 12: `JBootA.boot_vsRelA_of` at `boot_asidW`, both moved upstream for
`JAtZA.vs`). -/
theorem boot_vsRelA (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    VsRelA ∅ ∅ Lv ∅ ∅ (bootM kb ib nc r now mt) kb (bootSA kb ib nc now mt) :=
  boot_vsRelA_of (fun _ hh => boot_asidW P hh) Lv

/-- **`VsRelA` at the store state `bootS`** (its memory and kernel base are `bootM` and `kb`). -/
theorem boot_vsRelA_s (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    VsRelA ∅ ∅ Lv ∅ ∅ (bL.mem (bootS kb ib nc r now mt)) (bL.ksb (bootS kb ib nc r now mt))
      (bootSA kb ib nc now mt) :=
  by
    have e : bL.mem (bootS kb ib nc r now mt) = bootM kb ib nc r now mt := funext (bootS_mem P)
    rw [e]; exact boot_vsRelA P Lv

/-- **`SpecVsA` at the abstract boot state** (module docstring). -/
theorem boot_specVsA (hL : BootLayA ib nc) : SpecVsA (bootSA kb ib nc now mt) where
  tab hi p h := by
    have e : (bootSA kb ib nc now mt).archState.armAsidTable hi = none := rfl
    rw [e] at h; cases h
  tabInj hi hi' p h := by
    have e : (bootSA kb ib nc now mt).archState.armAsidTable hi = none := rfl
    rw [e] at h; cases h
  asid0 p f h := by
    have e : (bootSA kb ib nc now mt).archState.armAsidTable 0 = none := rfl
    rw [e] at h; cases h
  pool p f lo e hk := by
    rcases bootSA_cases hL hk with ⟨c, -, -, sc, e'⟩ | ⟨t, e'⟩ | e' <;> cases e'
  pte p t i ppn hk := by
    rcases bootSA_cases hL hk with ⟨c, -, -, sc, e'⟩ | ⟨t, e'⟩ | e' <;> cases e'
  hpte p l1 i ppn hk := by
    rcases bootSA_cases hL hk with ⟨c, -, -, sc, e'⟩ | ⟨t, e'⟩ | e' <;> cases e'

/-- Core `c`'s idle TCB in the boot state. -/
theorem bootSA_tcbA (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    (bootSA kb ib nc now mt).kheap (specPtr (idleTA ib c)) =
      some (.tcb (idleTcbA (scRenA (bootMA ib nc) (idleSA ib c)))) := by
  rw [bootSA_kheap]; exact bootKA_tcb hL hc

theorem vtCapA_of {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap t = some (.tcb x)) : vtCapA σ t = Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex 1) := by
  unfold vtCapA; rw [h]

theorem vcpuOfA_of {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap t = some (.tcb x)) : vcpuOfA σ t = x.tcbArch.tcbVcpu := by
  unfold vcpuOfA; rw [h]

theorem idleTcbA_vcpu (sc : Fl4SpecA64.ObjRef) : (idleTcbA sc).tcbArch.tcbVcpu = none := rfl

/-- Core `c`'s idle thread holds a null cap in slot 1. -/
theorem boot_vtCapA_c (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    vtCapA (bootSA kb ib nc now mt) (specPtr (idleTA ib c)) = some .nullCap :=
  (vtCapA_of (bootSA_tcbA hL hc)).trans (idleTcbA_slot _ (by decide))

/-- Core 0's idle thread holds a null cap in slot 1. -/
theorem boot_vtCapA (hL : BootLayA ib nc) :
    vtCapA (bootSA kb ib nc now mt) (specPtr (idleTA ib 0)) = some .nullCap := boot_vtCapA_c hL hL.nc0

/-- **The hardware-root tie at boot** (module docstring). -/
theorem boot_hwS1TieA (hL : BootLayA ib nc) : HwS1TieA (bootZA kb ib nc) (bootSA kb ib nc now mt) := by
  unfold HwS1TieA
  show bootHwA = vmRootA (bootSA kb ib nc now mt) (specPtr (idleTA ib 0))
  exact (vmRootA_global (σ := bootSA kb ib nc now mt) (t := (specPtr (idleTA ib 0)))
    (fun pt asid v => by rw [boot_vtCapA hL]; exact fun e => by cases e)).symm

/-- Core 0's idle thread has no VCPU. -/
theorem boot_vcpuOfA_c (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    vcpuOfA (bootSA kb ib nc now mt) (specPtr (idleTA ib c)) = none :=
  (vcpuOfA_of (bootSA_tcbA hL hc)).trans (idleTcbA_vcpu _)

theorem boot_vcpuOfA (hL : BootLayA ib nc) : vcpuOfA (bootSA kb ib nc now mt) (specPtr (idleTA ib 0)) = none :=
  boot_vcpuOfA_c hL hL.nc0

/-- **The hardware-root tie at boot** (module docstring; gen 2: Stage-1 and the vacuous Stage-2 part, any `s2`). -/
theorem boot_hwTieA (hL : BootLayA ib nc) (s2 : Option HwRootA) :
    HwTieA (bootZA kb ib nc) s2 (bootSA kb ib nc now mt) :=
  ⟨boot_hwS1TieA hL, HwS2TieA.of_none (boot_vcpuOfA hL)⟩

end

/-- **The VSpace witness at A64-Boot's concrete `w0`** (module docstring; the layout of `jbootA_w0_ex`). -/
theorem boot_vsA_ex (r now mt : U64) (Lv : U64 → Nat) (s2 : Option HwRootA) :
    VsRelA ∅ ∅ Lv ∅ ∅ (bL.mem (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt))
      (bL.ksb (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)) (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) ∧
    SpecVsA (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) ∧
    HwTieA (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) s2 (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) :=
  ⟨boot_vsRelA_s bootLayC_ex Lv, boot_specVsA bootLayA_ex, boot_hwTieA bootLayA_ex s2⟩

end

end Fl4ProofsA64.P3
