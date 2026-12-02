/-
P3 (line mmuAD, gen 33): **`PENDING := 0` with the paired spec update `VcpuState.reported`** at `JAtZV3` — the VCPU
write of FL4's `vcpu::report` on a pending exit (`set(s, v, PENDING, 0)`), against `vmReportF`'s `vcpuUpdate v
VcpuState.reported` (Ext/VirtReport; `reported` clears `exit.pending`, Ext/VirtState).

* **`v3_pendR`**: the VCPU relation (either backend) across a change of the `PENDING` word only, the new word 0,
  with the spec VCPU `reported` (gen 31's `v3_gprR` pattern: every other related word is at another offset).
* **`JAtZV3.pendClr`**: FL4's write of 0 at `p + PENDING` (`p ∈ V`) paired with the spec's `updK p (vcpu
  vs.reported)` keeps `JAtZV3` (via gen 30's `JAtZV3.vcpuStep`).

VM entry also clears `VALID`. Both flags use the same frame proof.
No named premise. No existing statement changed.

(mmuAD gen 42b42, the Architect's ruling (B)) Every `JAtZV3.*` lemma here is stated over `VmBaseF` (P3/JAtZV3: the shared record `VmBase` with the run footprint) as `VmBaseF.*`, with the proof; the `JAtZV3.*` statement is unchanged and its corollary (`JAtZV3.toF` / `ofF`).
-/
import Fl4Proofs.P3.JAtZV3Gpr
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
open Fl4Spec

theorem v3_ne_pend {o : Word} (h : o.toNat ≠ 20520) : o ≠ VcpuLay.PENDING := fun e => h (by rw [e]; rfl)

/-- Changes to either exit flag preserve the rest of the VCPU image. -/
private theorem v3_exitFlagsR {k : VirtKind} {mem mem' : Word → Word} {v : Word} {vs : VcpuState}
    {valid pending : Bool}
    (hm : ∀ o, o < VcpuLay.SIZE → o ≠ VcpuLay.PENDING → o ≠ VcpuLay.VALID →
      mem' (v + o) = mem (v + o))
    (hV : valid = decide (mem' (v + VcpuLay.VALID) ≠ 0))
    (hP : pending = decide (mem' (v + VcpuLay.PENDING) ≠ 0))
    (h : VcpuRel k mem v vs) :
    VcpuRel k mem' v { vs with exit := { vs.exit with valid := valid, pending := pending } } := by
  let vs' : VcpuState := { vs with exit := { vs.exit with valid := valid, pending := pending } }
  change VcpuRel k mem' v vs'
  have neqV {o : Word} (hn : o.toNat ≠ 20528) : o ≠ VcpuLay.VALID := fun e => hn (by rw [e]; rfl)
  obtain ⟨f0, f1, f2, f3, f4, f6⟩ := v3_fix_vals
  have hc : VcpuRelCommon mem v vs → VcpuRelCommon mem' v vs' := fun h => {
    tcb := by rw [hm _ VirtVcpuRel.tcb_lt (v3_ne_pend (by omega)) (neqV (by omega))]; exact h.tcb
    valid := hV
    pending := hP
    mrs := fun j => by
      rw [hm _ (VirtVcpuRel.exitOff_lt j) (v3_ne_pend (by have := v3_exit_ge j; omega)) (neqV (by have := v3_exit_ge j; omega))]; exact h.mrs j
    gpr := fun j => by
      rw [hm _ (VirtVcpuRel.gprOff_lt j) (v3_ne_pend (by have := v3_gpr_ge j; omega)) (neqV (by have := v3_gpr_ge j; omega))]; exact h.gpr j
    xcr0 := by rw [hm _ VirtVcpuRel.xcr0_lt (v3_ne_pend (by omega)) (neqV (by omega))]; exact h.xcr0
    ibpb := by rw [hm _ VirtVcpuRel.ibpb_lt (v3_ne_pend (by omega)) (neqV (by omega))]; exact h.ibpb }
  cases k with
  | vmx =>
    have h : VcpuRelVmx mem v vs := h
    exact show VcpuRelVmx mem' v vs' from { hc h.toVcpuRelCommon with
      vmcs := fun f hf => by
        rw [hm _ (VirtVcpuRel.vmcsOff_lt hf) (v3_ne_pend (by have := v3_vmcs_lt f; omega)) (neqV (by have := v3_vmcs_lt f; omega))]; exact h.vmcs f hf
      msr := fun m j hj => by
        rw [hm _ (VirtVcpuRel.msrOff_lt hj) (v3_ne_pend (by have := v3_msr_ge hj; omega)) (neqV (by have := v3_msr_ge hj; omega))]; exact h.msr m j hj
      cr2 := by rw [hm _ VirtVcpuRel.cr2_lt (v3_ne_pend (by omega)) (neqV (by omega))]; exact h.cr2
      io := fun p => by
        rw [hm _ (VirtVcpuRel.ioOff_lt p) (v3_ne_pend (by have := v3_io_ge p; omega)) (neqV (by have := v3_io_ge p; omega))]; exact h.io p }
  | svm =>
    have h : VcpuRelSvm mem v vs := h
    exact show VcpuRelSvm mem' v vs' from { hc h.toVcpuRelCommon with
      vmcb := fun off hr hh hx => by
        rw [hm _ (VirtVcpuRel.svmOff_lt hr) (v3_ne_pend (by have := v3_vmcb_lt hr; omega)) (neqV (by have := v3_vmcb_lt hr; omega))]
        exact h.vmcb off hr hh hx }
  | none => exact h.elim
  | armEl2 => exact h.elim

/-- Clear the pending-exit flag and keep the remaining VCPU fields. -/
theorem v3_pendR {k : VirtKind} {mem mem' : Word → Word} {v : Word} {vs : VcpuState}
    (hm : ∀ o, o < VcpuLay.SIZE → o ≠ VcpuLay.PENDING → mem' (v + o) = mem (v + o))
    (h0 : mem' (v + VcpuLay.PENDING) = 0) (h : VcpuRel k mem v vs) :
    VcpuRel k mem' v vs.reported := by
  have hc : VcpuRelCommon mem v vs := by
    cases k
    · exact h.elim
    · exact (show VcpuRelVmx mem v vs from h).toVcpuRelCommon
    · exact (show VcpuRelSvm mem v vs from h).toVcpuRelCommon
    · exact h.elim
  have hV := hc.valid
  rw [← hm _ VirtVcpuRel.valid_lt (v3_ne_pend (by decide))] at hV
  exact v3_exitFlagsR (fun _ ho hp _ => hm _ ho hp) hV (by rw [h0]; rfl) h

/-- Clear the valid-exit flag and keep the remaining VCPU fields. -/
theorem v3_validR {k : VirtKind} {mem mem' : Word → Word} {v : Word} {vs : VcpuState}
    (hm : ∀ o, o < VcpuLay.SIZE → o ≠ VcpuLay.VALID → mem' (v + o) = mem (v + o))
    (h0 : mem' (v + VcpuLay.VALID) = 0) (h : VcpuRel k mem v vs) :
    VcpuRel k mem' v { vs with exit := { vs.exit with valid := false } } := by
  have hc : VcpuRelCommon mem v vs := by
    cases k
    · exact h.elim
    · exact (show VcpuRelVmx mem v vs from h).toVcpuRelCommon
    · exact (show VcpuRelSvm mem v vs from h).toVcpuRelCommon
    · exact h.elim
  have hP := hc.pending
  rw [← hm _ VirtVcpuRel.pending_lt (by decide)] at hP
  exact v3_exitFlagsR (fun _ ho _ hv => hm _ ho hv) (by rw [h0]; rfl) hP h

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64}
  {sA : S} {σA : Fl4Spec.State Unit}

private theorem VmBaseF.clearExitWord
    (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ) {p w : U64}
    (hp : p ∈ V) {o : Fl4Spec.Word} (hoff : o.toNat = 20520 ∨ o.toNat = 20528)
    (hwp : w.val = p.val + o.toNat)
    {vs vs' : Fl4Spec.VcpuState} (hk : σ.kheap p.bv = some (.archObj (.vcpu vs)))
    (ht : vs'.tcb = vs.tcb)
    (hClear : ∀ {m m' : Fl4Spec.Word → Fl4Spec.Word},
      (∀ o', o' < Fl4Spec.VcpuLay.SIZE → o' ≠ o → m' (p.bv + o') = m (p.bv + o')) →
      m' (p.bv + o) = 0 → Fl4Spec.VcpuRel Fl4Spec.virtKind m p.bv vs →
      Fl4Spec.VcpuRel Fl4Spec.virtKind m' p.bv vs') :
    VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D (L.wr s w 0#u64) a
      (Notif.updK σ p.bv (.archObj (.vcpu vs'))) := by
  obtain ⟨hAlignment, hFit⟩ := (J.base.jvLay J.vm).vfit p hp
  have hNat : o.toNat < 32768 := by omega
  have hl : o < Fl4Spec.VcpuLay.SIZE := by
    rw [BitVec.lt_def]
    exact hNat
  have hal : P1.Aligned w := by unfold P1.Aligned; omega
  have hw := P1.writesIn_wr (st := st) (s := s) (v := 0#u64) hal
  have eAdd := v3_toNat_add hFit hl
  have h0 : vmemW (L.mem (L.wr s w 0#u64)) (p.bv + o) = 0 := by
    have hAlign : (p.bv + o).toNat % 8 = 0 := by rw [eAdd]; omega
    unfold vmemW
    rw [if_pos hAlign]
    have hAddr : (⟨p.bv + o⟩ : U64) = w := UScalar.eq_of_val_eq (eAdd.trans hwp.symm)
    rw [hAddr, L.mem_wr s w 0#u64 w hal hal, if_pos rfl]
    rfl
  have hAgree := v3_agree (o0 := o) hFit
    (m := L.mem s) (m' := L.mem (L.wr s w 0#u64))
    (fun b hb _ _ hne => hw.mem_eq hb (fun e => hne (by rw [e, hwp])))
  exact J.vcpuStep hp hal (by omega) (by omega) ⟨by omega, by omega, by omega⟩ 0#u64 hk vs' ht
    (hClear hAgree h0 (J.vr p hp vs hk))

/-- The report clears a pending exit. -/
theorem VmBaseF.pendClr (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ) {p w : U64} (hp : p ∈ V)
    (hwp : w.val = p.val + 20520)
    {vs : Fl4Spec.VcpuState} (hk : σ.kheap p.bv = some (.archObj (.vcpu vs))) :
    VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D (L.wr s w 0#u64) a
      (Notif.updK σ p.bv (.archObj (.vcpu vs.reported))) :=
  J.clearExitWord hp (Or.inl v3_fix_vals.2.2.1)
    (by rw [v3_fix_vals.2.2.1]; exact hwp) hk rfl fun hm h0 h => v3_pendR hm h0 h

/-- Clear the saved-exit flag at VM entry. -/
theorem VmBaseF.validClr (J : VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D s a σ) {p w : U64} (hp : p ∈ V)
    (hwp : w.val = p.val + 20528)
    {vs : Fl4Spec.VcpuState} (hk : σ.kheap p.bv = some (.archObj (.vcpu vs))) :
    VmBaseF (L := L) arI sA σA V AR Z H Cs Ac Lst D (L.wr s w 0#u64) a
      (Notif.updK σ p.bv (.archObj (.vcpu { vs with exit := { vs.exit with valid := false } }))) :=
  J.clearExitWord hp (Or.inr v3_fix_vals.2.1)
    (by rw [v3_fix_vals.2.1]; exact hwp) hk rfl fun hm h0 h => v3_validR hm h0 h

/-- **FL4's `PENDING := 0` paired with the spec's `VcpuState.reported`** (module docstring). -/
theorem JAtZV3.pendClr (J : JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D s a σ) {p w : U64} (hp : p ∈ V)
    (hwp : w.val = p.val + 20520)
    {vs : Fl4Spec.VcpuState} (hk : σ.kheap p.bv = some (.archObj (.vcpu vs))) :
    JAtZV3 (L := L) arI V X AR Z H Cs Ac Lst D (L.wr s w 0#u64) a
      (Notif.updK σ p.bv (.archObj (.vcpu vs.reported))) :=
  J.ofF (J.toF.pendClr hp hwp hk)

end

end

end Fl4Proofs.P3
