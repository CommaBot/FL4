/-
P3 (aarch64, A64-P3 Lift 1; Architect ruling on record edit #8): **the arch-to-spec machine relation stays outside
`JStage3A`**, as in x86's `Fl4Proofs/P3/MachKeep`. The record is polymorphic in `AR`; an arm that does not touch the
clock or the IRQ masks is instantiated at `AR := withMRA AR0 MR ms` (`ms` the entry's machine state).

* **`MRKeepA arI AR`** [P] (x86 `MRKeep`): the state-returning arch operations other than the clock (`now`) and the
  IRQ-controller ones (`irq_pending`, `take_pending_irq`, `mask_irq`, `ack_irq`, `irq_free`, `configure_irq`) keep
  `AR` at every second argument. Use it at `AR := MR`.
* **`withMRA AR0 MR ms`**: `AR0` and `MR` at the fixed spec machine state `ms`.
* **`ArchKeepsA.withMR`**: `ArchKeepsA` at `withMRA`, from `ArchKeepsA` at `AR0` and `MRKeepA` of `MR`.
* **`JStage3A.arStateA`**: the record at another arch state the relation holds of.
* **`JStage3A.arSwapA`**: the record at another arch relation that holds of the arch state. Arms that step the clock or
  the masks (IRQ, Yield, timer / interrupt / fault entries) step `MR` directly and use it.

Named premises: [P] `MRKeepA`, `MsiKeepA`.
-/
import Fl4ProofsA64.P3.VsMapJA
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.CnodeCapsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section
variable {A C : Type} (arI : machine.Arch A)

/-- **[P] The state-returning arch operations other than the clock and the IRQ controller keep `AR`** (module
docstring). -/
structure MRKeepA (AR : A → C → Prop) : Prop where
  set_deadline : ∀ a d c, AR a c → arI.set_deadline a d ⦃ a' => AR a' c ⦄
  send_reschedule : ∀ a x c, AR a c → arI.send_reschedule a x ⦃ a' => AR a' c ⦄
  remote_stall : ∀ a cpu c, AR a c → arI.remote_stall a cpu ⦃ a' => AR a' c ⦄
  fpu_flush : ∀ a t c, AR a c → arI.fpu_flush a t ⦃ a' => AR a' c ⦄
  fpu_release : ∀ a t c, AR a c → arI.fpu_release a t ⦃ a' => AR a' c ⦄
  fpu_sanitise : ∀ a t c, AR a c → arI.fpu_sanitise a t ⦃ a' => AR a' c ⦄
  fpu_reload : ∀ a t c, AR a c → arI.fpu_reload a t ⦃ a' => AR a' c ⦄
  vcpu_barrier : ∀ a c, AR a c → arI.vcpu_barrier a ⦃ a' => AR a' c ⦄
  vcpu_sync : ∀ a x y c, AR a c → arI.vcpu_sync a x y ⦃ a' => AR a' c ⦄
  vcpu_release : ∀ a x c, AR a c → arI.vcpu_release a x ⦃ a' => AR a' c ⦄
  vcpu_flush : ∀ a x c, AR a c → arI.vcpu_flush a x ⦃ a' => AR a' c ⦄
  vcpu_flush_state : ∀ a x y c, AR a c → arI.vcpu_flush_state a x y ⦃ a' => AR a' c ⦄
  cache_op : ∀ a op root asid va n pa c, AR a c → arI.cache_op a op root asid va n pa ⦃ a' => AR a' c ⦄
  invalidate_page : ∀ a x y c, AR a c → arI.invalidate_page a x y ⦃ a' => AR a' c ⦄
  invalidate_asid : ∀ a x c, AR a c → arI.invalidate_asid a x ⦃ a' => AR a' c ⦄
  invalidate_stage2_page : ∀ a x y c, AR a c → arI.invalidate_stage2_page a x y ⦃ a' => AR a' c ⦄
  invalidate_stage2_vmid : ∀ a x c, AR a c → arI.invalidate_stage2_vmid a x ⦃ a' => AR a' c ⦄
  invalidate_high_page : ∀ a x c, AR a c → arI.invalidate_high_page a x ⦃ a' => AR a' c ⦄
  invalidate_high_vspace : ∀ a x c, AR a c → arI.invalidate_high_vspace a x ⦃ a' => AR a' c ⦄
  set_vspace : ∀ a x y c, AR a c → arI.set_vspace a x y ⦃ a' => AR a' c ⦄
  set_stage2_vspace : ∀ a x y c, AR a c → arI.set_stage2_vspace a x y ⦃ a' => AR a' c ⦄
  set_high_vspace : ∀ a x y c, AR a c → arI.set_high_vspace a x y ⦃ a' => AR a' c ⦄

end

/-- **[P] `msi_map` keeps `AR`** at every second argument: the IRQ control decoder's `msi_map` changes the arch
state before it may return an `Err` (`P3/Stage3ErrIrqA`). -/
structure MsiKeepA {A C : Type} (arI : machine.Arch A) (AR : A → C → Prop) : Prop where
  msi_map : ∀ a irq dev ev cpu c, AR a c → arI.msi_map a irq dev ev cpu ⦃ r => AR r.2 c ⦄

/-- `AR0` together with `MR` at the fixed spec machine state `ms`. -/
def withMRA {A C : Type} (AR0 : A → C → Prop) (MR : A → Fl4SpecA64.MachineState → Prop)
    (ms : Fl4SpecA64.MachineState) : A → C → Prop := fun a c => AR0 a c ∧ MR a ms

theorem ArchKeepsA.withMR {A : Type} {ar : machine.Arch A} {AR0 : A → HwRootA → Prop}
    {MR : A → Fl4SpecA64.MachineState → Prop} (K : ArchKeepsA ar AR0) (M : MRKeepA ar MR)
    (ms : Fl4SpecA64.MachineState) : ArchKeepsA ar (withMRA AR0 MR ms) := by
  have both : ∀ {r : Result A} {c : HwRootA}, r ⦃ a' => AR0 a' c ⦄ → r ⦃ a' => MR a' ms ⦄ →
      r ⦃ a' => withMRA AR0 MR ms a' c ⦄ := by
    intro r c h1 h2
    obtain ⟨x, e, p⟩ := spec_existsA h1
    rw [e, WP.spec_ok] at h2 ⊢
    exact ⟨p, h2⟩
  exact
    { invPage := fun a h x y ha => both (K.invPage a h x y ha.1) (M.invalidate_page a x y ms ha.2)
      invAsid := fun a h x ha => both (K.invAsid a h x ha.1) (M.invalidate_asid a x ms ha.2)
      cacheOp := fun a h o r s v n p ha =>
        both (K.cacheOp a h o r s v n p ha.1) (M.cache_op a o r s v n p ms ha.2)
      invS2Page := fun a h x y ha => both (K.invS2Page a h x y ha.1) (M.invalidate_stage2_page a x y ms ha.2)
      invS2Vmid := fun a h x ha => both (K.invS2Vmid a h x ha.1) (M.invalidate_stage2_vmid a x ms ha.2)
      invHiPage := fun a h x ha => both (K.invHiPage a h x ha.1) (M.invalidate_high_page a x ms ha.2)
      invHiVs := fun a h x ha => both (K.invHiVs a h x ha.1) (M.invalidate_high_vspace a x ms ha.2)
      hwAccessFlag := K.hwAccessFlag }

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The record at another arch relation** (module docstring). -/
theorem JStage3A.arSwapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (h : AR' a Z.hw) :
    JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m :=
  by
  have j := J.j.1
  have x : JAtZA (L := L) AR' Z s a σ m :=
    { st := j.st, cdt := j.cdt, sch := j.sch, ar := h, place := j.place, irq := j.irq, rest := j.rest
      thT := j.thT, csN := j.csN, idleT := j.idleT, idleC := j.idleC, curT := j.curT, cscC := j.cscC
      ksFit := j.ksFit, scOffD := j.scOffD, cv := j.cv, pml := j.pml, vs := j.vs, ext := j.ext, vsu := j.vsu }
  exact { J with j := ⟨x, J.j.2⟩ }

/-- **The record at another arch state** that the arch relation holds of. -/
theorem JStage3A.arStateA {a' : A}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (h : AR a' Z.hw) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a' σ m :=
  by
  have j := J.j.1
  have x : JAtZA (L := L) AR Z s a' σ m :=
    { st := j.st, cdt := j.cdt, sch := j.sch, ar := h, place := j.place, irq := j.irq, rest := j.rest
      thT := j.thT, csN := j.csN, idleT := j.idleT, idleC := j.idleC, curT := j.curT, cscC := j.cscC
      ksFit := j.ksFit, scOffD := j.scOffD, cv := j.cv, pml := j.pml, vs := j.vs, ext := j.ext, vsu := j.vsu }
  exact { J with j := ⟨x, J.j.2⟩ }

end

end

end Fl4ProofsA64.P3
