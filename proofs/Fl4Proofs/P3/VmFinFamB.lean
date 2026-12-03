/-
P3 (line mmuAD, Wave 3 finish-fact families): the `B L E K C` bundle (SpecInvFaultTcbsN: `FaultTcbsS` up to `E`,
`NQB`, …; `B [] [] [] ⊤ ↔ FaultTcbsS ∧ NQB`) across the VM hooks of `finaliseCapVF` (spec only): an architecture
object write, the VCPU update, `vmReportF` and `vcpuDetachF`. A `runningVM` thread has no fault under `B` (its state is
neither a fault state nor active), so the report's `Running` keeps the bundle. No named premise.
-/
import Fl4Proofs.P3.VmFinFamA
import Fl4Proofs.P3.SpecInvFaultTcbsH7
import Fl4Proofs.P3.SpecInvNtfnQP2
import Fl4Proofs.P3.SpecInvNtfnQC2
import Fl4Proofs.P3.SpecInvUtZK3
import Fl4Proofs.P3.VmFinGenPj
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec

noncomputable section

set_option maxHeartbeats 1000000

open Fl4Proofs.P3

variable {L E K : List ObjRef} {C : ObjRef → Prop}

theorem b_setArchV (p : ObjRef) (a : ArchKernelObj) : BK L E K C (setObject (Z := Unit) p (.archObj a)) :=
  b_of_gf fun _ _ => fg_setObject p _ trivial

theorem b_getVcpuV (v : ObjRef) : BK L E K C (getVcpu (Z := Unit) v) :=
  ik_of_keepSt (keepSt_getVcpu v) _
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_getVcpuV _)

theorem b_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : BK L E K C (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  refine ik_bind (b_getVcpuV v) fun _ => b_setArchV v _
macro_rules | `(tactic| b_leaf) => `(tactic| with_reducible exact b_vcpuUpdateV _ _)

theorem b_vmReportF (t : ObjRef) (b : Word) (h : t ∈ L) : BK L E K C (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  b_auto

/-- Under `B`, a `runningVM` thread has no fault: it joins `L`. -/
theorem b_cons_runningVM {σ : State Unit} (hσ : B L E K C σ) {t : ObjRef} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .runningVM) : B (t :: L) E K C σ := by
  obtain ⟨⟨h1, h1c⟩, h2, h3⟩ := hσ
  refine ⟨⟨fun p o hp => ?_, h1c⟩, h2, h3⟩
  have := h1 p o hp
  cases o with
  | tcb x' =>
    refine ⟨this.1, fun hl => ?_, this.2.2⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [hx] at hp
      cases hp
      by_contra hf
      rcases this.1 hf with h | ⟨-, h⟩ <;> rw [hs] at h <;> exact h
    · exact this.2.1 hl
  | _ => exact this

/-- **`B` across `vcpuDetachF`.** -/
theorem b_vcpuDetachF (t : ObjRef) : BK L E K C (vcpuDetachF (Z := Unit) t) := by
  refine ik_vcpuDetachF_gen t (fun v g => b_vcpuUpdateV v g) fun σ hσ ⟨x, hx, hs⟩ y hy => ?_
  exact b_mono (b_vmReportF (L := t :: L) t 0 (List.mem_cons_self ..) σ (b_cons_runningVM hσ hx hs) y hy)
    (fun u hu => List.mem_cons_of_mem _ hu) (fun u hu => hu) id

/-! ## `PJ` (the threads of `L` not IPC-blocked) -/

variable {Lp : List ObjRef}

theorem pj_setArchV (p : ObjRef) (a : ArchKernelObj) : PJK Lp (setObject (Z := Unit) p (.archObj a)) :=
  tp_setObject p _ fun _ h => by cases h

theorem pj_getVcpuV (v : ObjRef) : PJK Lp (getVcpu (Z := Unit) v) :=
  ik_of_keepSt (keepSt_getVcpu v) _
macro_rules | `(tactic| pj_leaf) => `(tactic| with_reducible exact pj_getVcpuV _)

theorem pj_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : PJK Lp (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  exact ik_bind (pj_getVcpuV v) fun _ => pj_setArchV v _
macro_rules | `(tactic| pj_leaf) => `(tactic| with_reducible exact pj_vcpuUpdateV _ _)

theorem pj_vmReportF (t : ObjRef) (b : Word) : PJK Lp (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  pj_auto

theorem pj_vcpuDetachF (t : ObjRef) : PJK Lp (vcpuDetachF (Z := Unit) t) :=
  ik_vcpuDetachF_gen t (fun v g => pj_vcpuUpdateV v g) fun σ hσ _ y hy => pj_vmReportF t 0 σ hσ y hy

/-- `cap_revoke` over a deletion `capDeleteG Fn` (the native family has no revoke lemma). -/
theorem pj_capRevokeFG {Fn : FinFn} (hFn : ∀ c b, PJK Lp (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, PJK Lp (f k)) (sl : CslotPtr) : PJKE Lp (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, PJKE Lp (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  pj_auto
  all_goals first | exact hrec' _ | exact pj_capDeleteG hFn _ | apply pj_capDeleteG hFn

theorem pj_capRevokeG {Fn : FinFn} (hFn : ∀ c b, PJK Lp (Fn c b))
    (sl : CslotPtr) : PJKE Lp (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => pj_capRevokeFG hFn hf k) sl

/-! ## `CTK` (the current thread) -/

variable {cq : ObjRef}

theorem ct_getVcpuV (v : ObjRef) : CTK cq (getVcpu (Z := Unit) v) :=
  ik_of_keepSt (keepSt_getVcpu v) _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_getVcpuV _)

theorem ct_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : CTK cq (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  exact ik_bind (ct_getVcpuV v) fun _ => ct_setObject v _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_vcpuUpdateV _ _)

theorem ct_vmReportF (t : ObjRef) (b : Word) : CTK cq (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  ct_auto

theorem ct_vcpuDetachF (t : ObjRef) : CTK cq (vcpuDetachF (Z := Unit) t) :=
  ik_vcpuDetachF_gen t (fun v g => ct_vcpuUpdateV v g) fun σ hσ _ y hy => ct_vmReportF t 0 σ hσ y hy

end

end Fl4Proofs.P3.SInv

/-! ## `YP` (data pages and zeroed memory) -/

namespace Fl4Proofs.P3.SInvUZ
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 1000000

variable {PD : PgSet} {FS : Set Nat}

open Lean in
/-- SpecInvUtZK1's `yk_auto` (P3/IpcYK, imported here, defines another). -/
macro "ykz_auto" : tactic => pure ⟨(mkNode ``Fl4Proofs.P3.SInvUZ.tacticYk_auto #[mkAtom "yk_auto"]).raw⟩

theorem yk_getVcpuV (v : ObjRef) : YK PD FS (getVcpu (Z := Unit) v) :=
  ik_of_keepSt (keepSt_getVcpu v) _
macro_rules (kind := Fl4Proofs.P3.SInvUZ.tacticYk_leaf) | `(tactic| yk_leaf) => `(tactic| with_reducible exact yk_getVcpuV _)

theorem yk_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : YK PD FS (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu
  exact ik_bind (yk_getVcpuV v) fun _ => yk_setObject v _
macro_rules (kind := Fl4Proofs.P3.SInvUZ.tacticYk_leaf) | `(tactic| yk_leaf) => `(tactic| with_reducible exact yk_vcpuUpdateV _ _)

theorem yk_vmReportF (t : ObjRef) (b : Word) : YK PD FS (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  ykz_auto

theorem yk_vcpuDetachF (t : ObjRef) : YK PD FS (vcpuDetachF (Z := Unit) t) :=
  ik_vcpuDetachF_gen t (fun v g => yk_vcpuUpdateV v g) fun σ hσ _ y hy => yk_vmReportF t 0 σ hσ y hy

end

end Fl4Proofs.P3.SInvUZ
