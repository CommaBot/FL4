/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 7): **`ArchSwFA.execThread` at core 0, every arm.**

`head_any` dispatches `vmHead` over the VTABLE cap (a mapped `Pml4` is `head_pml4`, every other cap the kernel root);
`execThread_full` composes it with the guest tail (`tail_view`) for a thread with no VCPU, and with the kernel root plus
`set_stage2_root` (`s2root_view`) for a thread with a bound VCPU, against `threadRootWritesA` (`threadRootWritesA_unbound`,
`boundRoot_viewA`).

Named premises: [J] `hk` (F4: `specPtr (mem (krA s)) = armUsGlobalVspace`), [J] `hY0` (a high root is not at address 0),
[J] `hRL` (`RunLinkA`: a running thread's run VCPU and its guest TCB are record members); the last two are gaps of the
record, reported. New module.
-/
import Fl4ProofsA64.P3.A64ArchSwF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : WA → HwRootA → Prop} {Z : XSetsA} {s : S} {a : WA} {σ : State Unit} {m : McState} {t : U64}

/-- The head of `set_vm_root` (no bound VCPU) writes `headWritesA`, for every VTABLE cap. -/
theorem head_any (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hVS : VsRootOKA σ)
    (hY0 : ∀ y ∈ Z.Y, y ≠ 0#u64) (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace) :
    ∃ a1, vmHead (st := st) AR1 s a t (capA st s (vtA t)) = ok (s, a1) ∧
      witView a1 = (headWritesA σ (specPtr t)).foldl RootViewA.write (witView a) := by
  by_cases hP : ∃ ptr asid, capA st s (vtA t) = .Pml4 ptr true asid
  · obtain ⟨ptr, asid, hc⟩ := hP
    rw [hc]
    exact head_pml4 J ht hVS hY0 hk hc
  · push_neg at hP
    obtain ⟨ac, hvt, hrel⟩ := J_vtcap J ht
    rw [vmHead_nonRoot s a t _ hP, skvr_res]
    refine ⟨_, rfl, ?_⟩
    rw [fold_global (nonRoot_vmRoot hrel.2 hP σ _ hvt)]
    simp [witView, decRoot, decAsid, decHigh, decS2, hk]

/-- **`ArchSwFA.execThread` at core 0** (module docstring). -/
theorem execThread_full (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hVS : VsRootOKA σ)
    (hY0 : ∀ y ∈ Z.Y, y ≠ 0#u64) (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace)
    (hRL : RunLinkA (L := L) Z s t) :
    vspace.set_vm_root st AR1 s a t ⦃ r => r.1 = s ∧ witRootWrites a r.2 0 (threadRootWritesA σ (specPtr t)) ⦄ := by
  by_cases hb : vcpuOfA σ (specPtr t) = none
  · obtain ⟨a1, h1, h2⟩ := head_any J ht hVS hY0 hk
    obtain ⟨a2, h3, h4⟩ := tail_view J ht hRL a1
    have hbz : L.mem s (vcA t) = 0#u64 := (J_vcpu J ht).1 hb
    have e : vspace.set_vm_root st AR1 s a t = ok (s, a2) := by
      rw [set_vm_root_split, eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
      simp only [bind_ok]
      rw [if_neg (by unfold vcA at hbz; simp [hbz]), capA_eq, bind_ok, h1]
      simp only [bind_ok]
      exact h3
    rw [e]
    refine (WP.spec_ok _).2 ⟨rfl, witRootWrites_of ?_⟩
    rw [h4, h2, threadRootWritesA_unbound σ _ hb, List.foldl_append]
  · have hb' : L.mem s (vcA t) ≠ 0#u64 := fun h => hb ((J_vcpu J ht).2 h)
    obtain ⟨v, hv⟩ : ∃ v, vcpuOfA σ (specPtr t) = some v := Option.ne_none_iff_exists'.1 hb
    obtain ⟨a2, h1, h2, h3, h4⟩ := s2root_view J ht
      ({ a with hi := (0#u64, 0#u64), s1 := (L.mem s (krA (st := st) s), 0#u64) } : WA)
    have e : vspace.set_vm_root st AR1 s a t = ok (s, a2) := by
      rw [set_vm_root_split, eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
      simp only [bind_ok]
      rw [if_pos (by simpa [vcA] using hb'), skvr_res]
      simp only [bind_ok]
      show vspace.set_stage2_root st AR1 s _ t = _
      rw [h1]
    rw [e]
    refine (WP.spec_ok _).2 ⟨rfl, witRootWrites_of ?_⟩
    rw [boundRoot_viewA hv]
    simp [witView, decRoot, decAsid, decHigh, h2, h3, h4, hk, globalRootA]

end

end

end Fl4ProofsA64.P3.Wit2
