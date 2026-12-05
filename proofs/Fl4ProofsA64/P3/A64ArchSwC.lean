/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 3): **`ArchSwFA.execThread` at core 0 for the easy arms.**

`set_vm_root t` of a thread `t ∈ Z.T` against the spec's `threadRootWritesA σ (specPtr t)`, from `P3/A64ArchSwB`:

* `execThread_bound`: a bound VCPU, a VTABLE cap that is no `Ept`: the writes are the kernel root and no Stage-2 root;
* `execThread_global`: no bound VCPU, a VTABLE cap that is no mapped `Pml4`, not running a guest: the kernel root.
* `native_global_view`: the spec's write list in that case folds to the global root.

Not here (CP2): a mapped `Pml4` cap (`find_vspace_for_asid`, `high_root_of`), an `Ept` cap (`ept::find`), a thread running
a guest (`set_stage2_root` of the guest).

Named premises: [J] `hk` (the kernel-root tie, F4; a parameter). New module.
-/
import Fl4ProofsA64.P3.A64ArchSwB
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

/-- The spec's write list of a thread with no VCPU, the global root and no guest folds to the global root. -/
theorem native_global_view {σ : State Unit} {t : ObjRef} (h : vcpuOfA σ t = none)
    (hr : vmRootA σ t = ⟨σ.archState.armUsGlobalVspace, none⟩) (hnr : ¬ runningVmA σ t) (before : RootViewA) :
    (threadRootWritesA σ t).foldl RootViewA.write before =
      ⟨⟨σ.archState.armUsGlobalVspace, none⟩, none, before.stage2⟩ := by
  simp [threadRootWritesA, h, hr, hnr, RootViewA.write]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : WA → HwRootA → Prop} {Z : XSetsA} {s : S} {a : WA} {σ : State Unit} {m : McState} {t : U64}

/-- **`execThread` at core 0, a bound VCPU, no `Ept` VTABLE cap.** -/
theorem execThread_bound (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hb : vcpuOfA σ (specPtr t) ≠ none)
    (hne : ∀ p i b asid x, capA st s (vtA t) ≠ .Ept p i b asid x)
    (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace) :
    vspace.set_vm_root st AR1 s a t ⦃ r => r.1 = s ∧ witRootWrites a r.2 0 (threadRootWritesA σ (specPtr t)) ⦄ := by
  have hb' : L.mem s (vcA t) ≠ 0#u64 := fun h => hb ((J_vcpu J ht).2 h)
  rw [svr_bound s a t hb' hne]
  refine (WP.spec_ok _).2 ⟨rfl, witRootWrites_of ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, vcpuOfA σ (specPtr t) = some v := Option.ne_none_iff_exists'.1 hb
  rw [boundRoot_viewA hv]
  obtain ⟨ac, hvt, hce⟩ := J_vtcap J ht
  rw [nonEpt_s2Root hce.2 hne σ _ hvt]
  simp [witView, decRoot, decAsid, decHigh, decS2, globalRootA, hk]

/-- **`execThread` at core 0, no bound VCPU, a VTABLE cap that is no mapped `Pml4`, not running a guest.** -/
theorem execThread_global (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hb : vcpuOfA σ (specPtr t) = none)
    (hnr : ∀ p asid, capA st s (vtA t) ≠ .Pml4 p true asid) (hrun : ¬ runningVmA σ (specPtr t))
    (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace) :
    vspace.set_vm_root st AR1 s a t ⦃ r => r.1 = s ∧ witRootWrites a r.2 0 (threadRootWritesA σ (specPtr t)) ⦄ := by
  have hb' : L.mem s (vcA t) = 0#u64 := (J_vcpu J ht).1 hb
  have hrun' : L.mem s (stA t) ≠ 8#u64 := fun h => hrun ((J_state J ht).2 h)
  rw [svr_global s a t hb' hnr hrun']
  refine (WP.spec_ok _).2 ⟨rfl, witRootWrites_of ?_⟩
  obtain ⟨ac, hvt, hce⟩ := J_vtcap J ht
  rw [native_global_view hb (nonRoot_vmRoot hce.2 hnr σ _ hvt) hrun]
  simp [witView, decRoot, decAsid, decHigh, decS2, globalRootA, hk]

/-! ## The `ArchSwFA` record of the model -/

/-- **`ArchSwFA` for the model arch**, from the two refinement facts (`execIdle` / `execThread`, at every core as the
structure states them): the logging `roots` / `rootWrites` / `rootFrame` of `P3/A64ArchSwA`, the FPU / VCPU views of the
arch state, and `returnStep := False` (the model never reports a return, so `returnFrame` is vacuous). -/
def witArchSw
    (hIdle : ∀ (s : S) (a : WA) (c : Nat) (σ : State Unit) (Z : XSetsA) (m : McState) (AR : WA → HwRootA → Prop),
      JAtZAX (L := L) AR Z s a σ m → (L.cpu s).val = c → IdleVtA σ →
      specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace → (L.cpu s).val = 0 →
      vspace.set_kernel_vm_root st AR1 s a ⦃ r => r.1 = s ∧ witRootWrites a r.2 c (kernelRootWritesA σ) ⦄)
    (hThread : ∀ (s : S) (a : WA) (c : Nat) (σ : State Unit) (t : U64) (Z : XSetsA) (m : McState)
      (AR : WA → HwRootA → Prop), JAtZAX (L := L) AR Z s a σ m → (L.cpu s).val = c → t ∈ Z.T → VsRootOKA σ →
      (∀ y ∈ Z.Y, y ≠ 0#u64) → specPtr (L.mem s (krA (L := L) s)) = σ.archState.armUsGlobalVspace →
      RunLinkA (L := L) Z s t → (L.cpu s).val = 0 →
      vspace.set_vm_root st AR1 s a t ⦃ r => r.1 = s ∧ witRootWrites a r.2 c (threadRootWritesA σ (specPtr t)) ⦄) :
    ArchSwFA st AR1 where
  roots := witRoots
  rootWrites := witRootWrites
  rootFrame := witRootFrame
  execIdle := hIdle
  execThread := hThread
  fpu := fun a c => a.fpu c
  vcpu := fun a c => a.vcpu c
  returnStep := fun _ _ _ _ _ => False
  returnFrame := fun _ _ _ _ _ _ h => h.elim

end

end

end Fl4ProofsA64.P3.Wit2
