/-
P3 (line mmuAD, gen 42b34): **the reset chunk loop at `VmEptState`, and `VmEptPre`** — the Architect's ruling
(2026-11-29 01:28Z) items 3 and 4, the parts not blocked by the drop's findings (handoff/mmuAD.md `# gen 42b34`).

* **`VmEptPre`** (item 4, the ∃-pre-state form, the `JAtPreMV` pattern without `JAtPre`'s `ext.nat`): some
  `VmEptState` pre-state with `VxE`, `NoSwitch`, `PPR0`, `MR`, `ValidMachineTime` and `ValidIrqMasks`, from which
  FL4's preemption point returns `Preempted` at the state and the spec's has an `error` outcome there.
* **`ResetPostQ.vmPre`**: P3/UtResetLoopJM's `ResetPostQ` for `Q = VcpuCore ∧ EptCore`, preempted, gives `VmEptPre`
  at the sets the reset runs at (the dropped ones, `X'` / `XL` / `V` as the caller's).
* **`VmQ.zero`**: the chunk clear's obligation of `ResetQObl` for `VcpuCore ∧ EptCore` (P3/EptStep1's
  `VcpuCore.ofW`, P3/EptCore's `EptCore.frame`): the cleared words lie in a region `RgClear` keeps clear of `H`'s
  objects, so of the VCPUs of `V` (`.other 15`, `JVm.heap`) and the tables of `X` (`.other 12`,
  `JAtZB.eptHeap`), and of the kernel-state block, so of the VCPU list head.

Not here (handoff `# gen 42b34`, What remains): the free-index write's and the preemption point's obligations, the
drop at `VmEptState` (blocked: the gen 42b34 findings), the retype with a reset and the decode composition.

Gen 42b36: **`VmQ.ofSS`** (`VcpuCore ∧ EptCore` across writes off the VCPUs, the list head and `X`, slots, spec
objects and arch state kept), `VmQ.zero` its corollary (statement unchanged); P3/RetVmResetQ uses it for the
preemption point.

No named premise. No `sorry`; only the three standard axioms.
-/
import Fl4Proofs.P3.RetVmDec
import Fl4Proofs.P3.UtRetResetJM
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **The preempted outcome at `VmEptState`** (module docstring; the Architect's ruling item 4). -/
def VmEptPre (V X : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop)
    (MR : A → Fl4Spec.MachineState → Prop) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  ∃ (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64) (D : Set U64) (s0 : S) (a0 : A)
    (σ0 : Fl4Spec.State Unit),
    (VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s0 a0 σ0 ∧ VxE Z ∧ Vs.NoSwitch σ0 ∧ PPR0 σ0 ∧
      MR a0 σ0.machineState ∧ ValidMachineTime σ0 ∧ ValidIrqMasks σ0) ∧
    sched.preemption_point st arI s0 a0 = ok (.Err .Preempted, s, a) ∧
    (.error (), σ) ∈ ((Fl4Spec.preemptionPoint (Z := Unit)).run σ0).1

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop} {Z : XSets} {H : P1.Heap}
  {Cs : Set U64} {V X : Set U64} {XL : U64 → Nat}

/-- **`ResetPostQ` for `VcpuCore ∧ EptCore`, preempted, is `VmEptPre`** (module docstring). -/
theorem ResetPostQ.vmPre [VxE Z] {kb : U64} {σ0 : Fl4Spec.State Unit} {m0 : U64 → U64} {pp : U64}
    {idx : List Bool} {p sb : U64} {res : core.result.Result Unit error.Exc × S × A}
    (h : ResetPostQ (L := L) arI AR MR
      (fun s _ σ => VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) Z H Cs kb σ0 m0 pp idx p sb res)
    (hp : res.1 = .Err .Preempted) :
    ∃ σ', (.error (), σ') ∈ ((Fl4Spec.resetUntypedCap (Z := Unit) (pp.bv, idx)).run σ0).1 ∧
      VmEptPre (L := L) arI V X XL AR MR res.2.1 res.2.2 σ' := by
  rcases h with ⟨h1, -⟩ | ⟨-, σ', hm, ⟨s0, a0, σ1, Ac, Lst, D, ⟨B, ⟨C, E⟩, hR, hMR, hVT, hVI⟩, hpp, hy⟩, -⟩
  · rw [hp] at h1; cases h1
  · exact ⟨σ', hm, Z, H, Cs, Ac, Lst, D, s0, a0, σ1, ⟨⟨⟨B, C⟩, E⟩, inferInstance, hR.1.2.1, hR, hMR, hVT, hVI⟩,
      hpp, hy⟩

/-- **`VcpuCore ∧ EptCore` across writes off the VCPUs, the list head and the tables of `X`, slots kept, the spec's
objects and arch state kept** (gen 42b36: the common step of the chunk clear's and the preemption point's
`ResetQObl` obligations; P3/EptStep1's `VcpuCore.ofW`, P3/EptCore's `EptCore.frame`). -/
theorem VmQ.ofSS {s s' : S} {a a' : A} {σ σ' : Fl4Spec.State Unit} {Ac Ac' : Set U64} {Lst Lst' : U64 → List U64}
    {D D' : Set U64} (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s')) (hv : VKeep (L := L) Z.th s s')
    (nV : ∀ u ∈ V, ∀ b, W b → b.val < u.val ∨ u.val + 32768 ≤ b.val) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (nX : ∀ b, W b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hk : σ'.kheap = σ.kheap) (har : σ'.archState = σ.archState)
    (hQ : VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) :
    VcpuCore (L := L) V Z H s' σ' ∧ EptCore (L := L) X XL Z.th s' σ' := by
  obtain ⟨C, E⟩ := hQ
  refine ⟨C.ofW B B' hw hSS nV hh hv (fun u _ => by rw [hk]) (fun o ko h => ⟨ko, by rw [← hk]; exact h, rfl⟩)
      (fun o x h hx => ⟨x, by rw [← hk]; exact h, hx⟩) (fun _ _ h => by rw [← hk]; exact h),
    E.frame hw nX (fun y hy p l a v mm hc => ⟨hy, by rw [← hSS.capV hy]; exact hc⟩)
      (E.exte.of_eq fun y hy => hSS.capV hy) (fun _ _ => by rw [hk])
      (fun r l es h => ⟨l, es, by rw [← hk]; exact h⟩)
      (fun _ ⟨hi, q, f, lo, h1, h2, h3⟩ => ⟨hi, q, f, lo, by rw [← har]; exact h1, by rw [← hk]; exact h2, h3⟩)
      (fun o ko h => ⟨ko, by rw [← hk]; exact h, rfl⟩) (EptSlotStep.ofSS hSS)
      (E.named.ofSS hSS (by rw [har]) fun _ _ h => by rw [← hk]; exact h)⟩

open Classical Fl4Proofs.P3.Sched in
/-- **The chunk clear's `ResetQObl` obligation for `VcpuCore ∧ EptCore`** (module docstring). -/
theorem VmQ.zero {p sb : U64} (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64) {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {q n : U64}
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (B' : JAtZB (L := L) arI AR Z H Cs Ac Lst D (L.zr s q n) a σ)
    (hRC : RgClear Z H Cs (L.ksb s) p sb) (hSS : SlotsSame Z.th (L.mem s) (L.mem (L.zr s q n)))
    (hv : VKeep (L := L) Z.th s (L.zr s q n)) (hal : P1.Aligned q) (hn8 : n.val % 8 = 0) (h1 : p.val ≤ q.val)
    (h2 : q.val + n.val ≤ p.val + 2 ^ sb.val)
    (hQ : VcpuCore (L := L) V Z H s σ ∧ EptCore (L := L) X XL Z.th s σ) :
    VcpuCore (L := L) V Z H (L.zr s q n) σ ∧ EptCore (L := L) X XL Z.th (L.zr s q n) σ := by
  have hw := P1.writesIn_zr (st := st) (s := s) hal hn8 (by omega)
  have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  refine VmQ.ofSS B B' hw hSS hv (fun u hu b hb => ?_) (fun b hb e => ?_) (fun b hb t ht => ?_) rfl rfl hQ
  · have := hRC.h u _ (hQ.1.vm.heap u hu)
    simp only [P1.HKind.bits, Nat.reducePow] at this
    obtain ⟨g1, g2⟩ := hb
    omega
  · rw [e, hvh] at hb
    obtain ⟨g1, g2⟩ := hb
    rcases hRC.ks with h | h <;> omega
  · have := hRC.h t _ (B.eptHeap hQ.2 ht)
    simp only [P1.HKind.bits, Nat.reducePow] at this
    obtain ⟨g1, g2⟩ := hb
    omega

end

end

end Fl4Proofs.P3
