/-
P3 (line mmuAD, gen 42b52, the Architect's ruling item 1): **the deletion loop's record `VmEptDelSt` across the
preemption point** (P3/VmDelRec's record; FL4's `preemption_point` against the spec's `preemptionPoint`).

* **`VmEptDelSt.ppStep`**: P3/P3JDelMT's `JAtZB.ppJDMC_ws` for the base and `PPR0`; when not preempted,
  P3/EptCore's `VmEptState.ofB` over the step's write set (the `WORK_UNITS` word: a kernel-state word, `OObj`, not the
  VCPU-list head (`ksb + 40` vs `ksb + 80`), no TCB's VCPU word; `update_timestamp`'s `TFoot`: `tfoot_oobj`,
  `JAtZB.tfoot_nh`, `tfoot_nv`), the spec's heap and arch state kept; `NoSwitch` and `SpecGlob` from the spec's
  outcome (`ake_preemptionPoint'`, `SpecGlob.pp`). The preempted exit carries nothing here: the loop's preempted state
  is the native `WJP` shape (a record state before and the preemption point returning `Err`), built where the bundle
  is (`DelHypsWRZG`'s `pp`).

No named premise. Platform premises as `JAtZB.ppJDMC`: `ARKeep`, `P0.ArchTotal`, `numDomains = 1`, `MachPlatC`,
`PPPlatA` [P].
-/
import Fl4Proofs.P3.VmDelRec
import Fl4Proofs.P3.P3JDelMT
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}
  {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **The record across the loop's preemption point** (module docstring): P3/P3JDelMT's `JAtZB.ppJDMC_ws` for the
base and `PPR0`; when not preempted, `VmEptState.ofB` over its write set (the `WORK_UNITS` word and `TFoot`, the
spec's heap and arch state kept), `NoSwitch` and `SpecGlob` from the spec's outcome. -/
theorem VmEptDelSt.ppStep (J : VmEptDelSt (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hAK : ARKeep arI AR)
    (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR)
    (hR : MR a σ.machineState) (hV : ValidMachineTime σ) :
    sched.preemption_point st arI s a ⦃ r => ∃ σ',
      ((r.1 = .Ok () ∧ (.ok (), σ') ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1) ∨
        (r.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1)) ∧
      XTopAt (L := L) AR Z r.2.1 r.2.2 σ' ∧
      (r.1 = .Ok () → ∃ (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptDelSt (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.2.1 r.2.2 σ') ∧
      MR r.2.2 σ'.machineState ∧ ValidMachineTime σ' ⦄ := by
  obtain ⟨E, hns, hsg, hp0⟩ := J
  have B := E.1.1
  refine WP.spec_mono (B.ppJDMC_ws hAK hA hnd hM hPA hR hV hp0) ?_
  rintro r ⟨σ', hc, hX', hok, hR', hV', hws⟩
  refine ⟨σ', hc, hX', fun h => ?_, hR', hV'⟩
  obtain ⟨⟨Ac', Lst', B', -⟩, hp'⟩ := hok h
  obtain ⟨hw, hke, har⟩ := hws h
  have hm : (.ok (), σ') ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1 := by
    rcases hc with ⟨-, hm⟩ | ⟨h', -⟩
    · exact hm
    · rw [h] at h'; cases h'
  have hS := B.xtop.fin.1.1.1
  have hf := B.kern.ksbFit
  have hwu := workUnits_val hf
  have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val hf
  refine ⟨Ac', Lst', E.ofB B' hw (fun b hb => ?_) (fun b hb => ?_) (B.vkeep_of hw fun b hb => ?_) hke
    (by rw [har]), Vs.ake_preemptionPoint'.noSwitch hm hns, SpecGlob.pp hm hsg, hp'⟩
  · rcases hb with rfl | hb
    · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
    · exact Sched.tfoot_oobj hS hb
  · rcases hb with rfl | hb
    · intro e; have := congrArg UScalar.val e; omega
    · exact B.tfoot_nh hb
  · rcases hb with rfl | hb
    · exact B.ks_nv (by omega) (by omega)
    · exact tfoot_nv hS hb

end

end

end Fl4Proofs.P3
