/-
P3 (aarch64, A64 P6 guest-A, E1): **`vcpu::check` of the guest-resume `finish`, at the record**.

`JStage3A.vcpuCheckVmA`: `vcpu.check` of the current thread, in `TS_RUNNING_VM`, from the record and the entry facts
at the activated state. Three cases by the run link and the bound notification: no run link (`vcpu_check_missing_stage3A`)
and a pending signal that ends the run (`complete_run`; `fl4VcpuCheck_liveA`) leave a `Running` caller (an ordinary kernel
exit, `KExitAt`); no pending signal leaves the guest running (`KExitVmAt`).

Named premises: [P] `VcpuPlatAgreeA`, `VcpuArchKeepsA`, `VcpuVmRootA` (`FinPlatA`'s new fields). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryVmCheckA
import Fl4ProofsA64.P3.Stage3T3ArmsVcpuRunA
import Fl4ProofsA64.P3.VcpuDelHookA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **`vcpu::check` of a `TS_RUNNING_VM` current thread at the record** (module docstring). -/
theorem JStage3A.vcpuCheckVmA
    {AR : A → HwRootA → Prop} {nA : U64} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {m : McState}
    (hP : Vcpu.VcpuPlatAgreeA ar) (hAK : Vcpu.VcpuArchKeepsA ar AR) (hVR : Vcpu.VcpuVmRootA st ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (CI : CurInvA σ) (hOff : OffOKA σ) (R : OffReadyA σ) (AI : ActIdleA σ)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (V : ValidMachineTimeA σ)
    (hres : σ.schedulerAction = .resumeCurThread)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = specPtr t)
    (hvm : L.mem s (stA t) = sched.TS_RUNNING_VM) :
    vcpu.check st ar s a t ⦃ res => ∃ σ' : State Unit,
      fl4VcpuCheck (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      (KExitAt st ar AR nA m res.1 res.2 σ' ∨ KExitVmAt st ar AR nA m res.1 res.2 σ') ⦄ := by
  have hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u := fun u => by rw [hres]; intro e; cases e
  obtain ⟨xct, hkc, -, hrv_spec⟩ := J.j.2.1.tcb t ht
  have hct_st_spec : xct.tcbState = .ext .runningVM := by
    have hcode := (J.ep.at_tcb ht hkc).st
    rw [hvm] at hcode
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at hcode
    cases hs : xct.tcbState with
    | ext e => cases e; rfl
    | _ => rw [hs] at hcode; simp [tsCode] at hcode
  have hcur' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkc
  have hne_idle : σ.curThread ≠ σ.idleThread := fun e => by
    obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
    rw [e, hz] at hcur'
    have hzx := KernelObject.tcb.inj (Option.some.inj hcur')
    rw [hzx, hct_st_spec] at hs
    cases hs
  have hsc : xct.tcbSchedContext = some σ.curSc := by
    obtain ⟨t0, ht0, hts0, -⟩ := CI.tcb
    rw [ht0] at hcur'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hcur')
    exact hts0
  have hactSc : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k) ∧ scActive y = true := by
    obtain ⟨⟨x0, sc, hx0, es, ha⟩, -⟩ := J.schedValid.act hres hne_idle
    rw [hcur'] at hx0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx0)
    have hsc' : sc = σ.curSc := Option.some.inj (es.symm.trans hsc)
    rw [hsc'] at ha
    exact ha
  have hidleOf : ∀ {s2 : S} {a2 : A} {σ2 : State Unit} {Z2 : XSetsA},
      JStage3A st AR Z2 H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s2 a2 σ2 m → σ2.idleThread = σ.idleThread := fun {s2 a2 σ2 Z2} J2 => by
    rw [show σ2.idleThread = m.idleThreadOf m.curCore from J2.sinv.view,
      show σ.idleThread = m.idleThreadOf m.curCore from J.sinv.view]
  have hdr : ∀ {σ' : State Unit}, fl4VcpuCheck (Z := Unit) (specPtr t) σ = ({((), σ')}, False) → DrA σ σ' :=
    fun {σ'} hsp => fl4VcpuCheck_drC (specPtr t) σ hcur.symm ((), σ') (by rw [hsp]; exact Set.mem_singleton _)
  by_cases hrv0 : L.mem s (runVcpuA t) = 0#u64
  · refine WP.spec_mono (vcpu_check_missing_stage3A J hNoSw ht hcur hvm hrv0) ?_
    rintro res ⟨σ', hsp, J', hNoSw', hact', hcur'', x', hx', hrun', hsc'⟩
    have K := hdr hsp
    refine ⟨σ', hsp, Or.inl ?_⟩
    exact KExitAt.ofRunning J' CI hOff R AI hni V K (hact'.trans hres) (hidleOf J') (x' := x')
      (by rw [K.cur, hcur]; exact hx') (Or.inl hrun') (fun y hy => hsc' y (by rw [hcur] at hy; exact hy))
  · obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
    have hl : xct.tcbExt.tcbRunVcpu ≠ none := by
      rw [hrv_spec]; unfold optRefA; rw [if_neg hrv0]; exact fun h => nomatch h
    refine WP.spec_mono (vcpu_check_running_vm_stage3A J hNoSw J.vcpuRec6A (J.vcPlacedA W) hP hAK hVR ht hvm hrv0) ?_
    rintro res ⟨hw', σ', hsp, J', -⟩
    have K := hdr hsp
    rcases fl4VcpuCheck_liveA hkc hct_st_spec hl hsc hactSc (by rw [← hcur]; exact CI.notRel)
      (by rw [hsp]; exact Set.mem_singleton _) with hσ | ⟨hact', x2, hx2, hsc2, hst2⟩
    · rw [hσ] at J' hsp
      refine ⟨σ, hsp, Or.inr ?_⟩
      exact ⟨{ Z with hw := hw' }, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, J', CI, hOff, R, AI, hni, V,
        ⟨fun u h => absurd h (hNoSw u), xct, hcur', Or.inr (Or.inr (Or.inr (Or.inr hct_st_spec)))⟩,
        ⟨xct, hcur', hct_st_spec, hl⟩, hres⟩
    · refine ⟨σ', hsp, Or.inl ?_⟩
      exact KExitAt.ofRunning J' CI hOff R AI hni V K (hact'.trans hres) (hidleOf J') (x' := x2)
        (by rw [K.cur, hcur]; exact hx2) hst2
        (fun y hy => by
          rw [hcur'] at hy
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
          rw [hsc2, hsc])

end

end

end Fl4ProofsA64.P3
