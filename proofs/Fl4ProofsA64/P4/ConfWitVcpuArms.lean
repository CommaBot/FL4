/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuArms`**: concrete witnesses of the four arms of `performVcpuInvocation_rr` (`ConfVcpuArms`): read register, write register, inject IRQ, acknowledge VPPI.

`wvcS o` is `sT maxTime o` (`ConfWitTopSys`) with an unassociated VCPU of the subject at `6`; no VCPU is current, so all four arms take the object path. The runs differ only in the hidden notification `3`.
`PolicyWfNI`, `PasRefined` of both entry states, `s ≠ t`, both outcomes, related and different. Not covered: the current-VCPU (hardware register) paths. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfVcpuArms
import Fl4ProofsA64.P4.ConfWitTopSys
import Fl4ProofsA64.P4.AcUtBase

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

def wvcV : Vcpu := default
def wvcS (o : Notification) : State DetExt := updK (sT maxTime o) 6 (.archObj (.vcpu wvcV))

theorem wvc_lo : wAagS.objAbs 6 = ExL.lo := by
  show (if (6 : ObjRef) = 3 ∨ (6 : ObjRef) = 8 ∨ (6 : ObjRef) = idleThreadPtr ∨ (6 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
  exact if_neg (by decide)
theorem wvc_read : wAagS.canRead 6 := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs 6)
  rw [wvc_lo]; exact SubjectReads.lrefl

theorem wvc_k6 (o : Notification) : (wvcS o).kheap 6 = some (.archObj (.vcpu wvcV)) := by simp [wvcS, updK_kheap]
theorem wvc_k3 (o : Notification) : (wvcS o).kheap 3 = some (.notification o) := by simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
theorem wvc_at (o : Notification) : vcpuAt (wvcS o) 6 = some wvcV := by
  unfold vcpuAt; rw [wvc_k6]

/-- The same state with the hidden object written last. -/
theorem wvc_swap (o : Notification) : wvcS o = tmF (updK (updK (u0 maxTime) 6 (.archObj (.vcpu wvcV))) 3 (.notification o)) := by
  show _ = ({ tmF (u0 maxTime) with kheap := Function.update (Function.update (u0 maxTime).kheap 6 (some (.archObj (.vcpu wvcV)))) 3 (some (.notification o)) } : State DetExt)
  rw [Function.update_comm (show (6 : ObjRef) ≠ 3 by decide)]
  rfl

theorem wvc_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (wvcS o) (wvcS o') ∧ AffectsEquiv wAagS ExL.lo (wvcS o) (wvcS o') ∧ wvcS o ≠ wvcS o' := by
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · rw [wvc_swap, wvc_swap]
    exact ((ReadsEquiv.refl wAagS _).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF
  · rw [wvc_swap, wvc_swap]
    exact ((AffectsEquiv.refl wAagS ExL.lo _).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  · have e := wvc_k3 o; rw [h, wvc_k3] at e; cases e; rfl

theorem wvc_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (wvcS o) := by
  have ne : ∀ x, (wvcS o).kheap x ≠ (sT maxTime o).kheap x → x = 6 := fun x h => by
    by_contra hx
    exact h (by rw [wvcS, updK_kheap, Function.update_of_ne hx])
  refine PasRefined.of_noEdgeHeap (sT_refined maxTime o ho) (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
  · rw [ne x h, wvc_k6]
    simp only [NoEdgeObj]
    refine ⟨fun _ _ h => ?_, fun t h => ?_, fun vc h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ h => ?_, fun e h => ?_, fun r h => ?_⟩
    · simp [capOf] at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · simp [PteIn] at h
    · simp [PoolEnt] at h
  · rw [ne x h, wvc_k6] at hk; cases hk

theorem wvc_get (o : Notification) : getVcpu (Z := DetExt) 6 (wvcS o) = ({(wvcV, wvcS o)}, False) := by
  have h : vcpusOf (wvcS o) 6 = some wvcV := by
    have hk := wvc_k6 o
    unfold vcpusOf aobjsOf aobjOf vcpuOf optMap
    first | (simp only [optMap, hk]; done) | (simp only [optMap, hk]; rfl) | (simp [optMap, hk])
  simp [getVcpu, NonDet.getsMap, NonDet.bind, NonDet.gets, h, NonDet.assertOpt]
  rfl

def wvcU (f : Vcpu → Vcpu) (o : Notification) : State DetExt := updKScD (wvcS o) 6 (.archObj (.vcpu (f wvcV)))

theorem wvc_upd (f : Vcpu → Vcpu) (o : Notification) : vcpuUpdate (Z := DetExt) 6 f (wvcS o) = ({((), wvcU f o)}, False) := by
  unfold vcpuUpdate setVcpu
  rw [nd_bind_one (wvc_get o)]
  exact setObject_eqScD (wvc_k6 o) rfl

theorem wvc_u3 (f : Vcpu → Vcpu) (o : Notification) : (wvcU f o).kheap 3 = some (.notification o) := by
  show Function.update (wvcS o).kheap 6 (some (.archObj (.vcpu (f wvcV)))) 3 = _
  rw [Function.update_of_ne (by decide)]; exact wvc_k3 o

/-- The witness statement for one arm. -/
def WvcWit (iv : VcpuInvocation) (o o' : Notification) : Prop :=
  PolicyWfNI wAagS ∧ PasRefined wAagS (wvcS o) ∧ PasRefined wAagS (wvcS o') ∧ wvcS o ≠ wvcS o' ∧
  ∃ x y : List Data × State DetExt, x ∈ ((performVcpuInvocation iv : SMonad DetExt (List Data)) (wvcS o)).1 ∧
    y ∈ ((performVcpuInvocation iv : SMonad DetExt (List Data)) (wvcS o')).1 ∧
    x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2

theorem wvc_pack {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') (iv : VcpuInvocation)
    (hiv : (∃ r, iv = .vcpuReadRegister 6 r) ∨ (∃ r v, iv = .vcpuWriteRegister 6 r v) ∨ (∃ i v, iv = .vcpuInjectIRQ 6 i v) ∨ ∃ p, iv = .vcpuAckVPPI 6 p)
    (w : List Data) (F : Notification → State DetExt) (run : ∀ o, (w, F o) ∈ ((performVcpuInvocation iv : SMonad DetExt (List Data)) (wvcS o)).1)
    (k3 : ∀ o, (F o).kheap 3 = some (.notification o)) : WvcWit iv o o' := by
  have P := wvc_pair o o' hne
  have r := performVcpuInvocation_rr wAagS ExL.lo 6 iv hiv _ _ P.1 P.2.1 ⟨wvc_read, _, wvc_at o⟩ ⟨wvc_read, _, wvc_at o'⟩ _ (run o) _ (run o')
  refine ⟨wAagS_wfNI, wvc_refined o ho, wvc_refined o' ho', P.2.2, _, _, run o, run o', r.1, r.2.1, r.2.2, fun h => hne ?_⟩
  have e := k3 o; rw [show F o = F o' from h, k3] at e; cases e; rfl

theorem wvc_cur (o : Notification) : (wvcS o).archState.armCurrentVcpu = none := rfl

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem vcpuRead_witness (reg : VCPUReg) : WvcWit (.vcpuReadRegister 6 reg) o o' := by
  refine wvc_pack ho ho' hne _ (Or.inl ⟨_, rfl⟩) [wvcV.vcpuRegs reg] wvcS (fun o => ?_) wvc_k3
  have e : readVcpuRegister (Z := DetExt) 6 reg (wvcS o) = ({(wvcV.vcpuRegs reg, wvcS o)}, False) := by
    unfold readVcpuRegister
    rw [nd_gets_bind, wvc_cur, nd_pure_bind']
    show (vcpuReadReg 6 reg : SMonad DetExt Word) (wvcS o) = _
    unfold vcpuReadReg
    rw [nd_bind_one (wvc_get o)]; rfl
  show _ ∈ ((readVcpuRegister 6 reg >>= fun w => pure [w] : SMonad DetExt (List Data)) (wvcS o)).1
  rw [nd_bind_one e]; exact Set.mem_singleton _

theorem vcpuWrite_witness (reg : VCPUReg) (val : Word) : WvcWit (.vcpuWriteRegister 6 reg val) o o' := by
  let f : Vcpu → Vcpu := fun v => { v with vcpuRegs := Function.update v.vcpuRegs reg val }
  refine wvc_pack ho ho' hne _ (Or.inr (Or.inl ⟨_, _, rfl⟩)) [] (wvcU f) (fun o => ?_) (wvc_u3 f)
  have e : writeVcpuRegister (Z := DetExt) 6 reg val (wvcS o) = ({((), wvcU f o)}, False) := by
    unfold writeVcpuRegister
    rw [nd_gets_bind, wvc_cur, nd_pure_bind']
    exact wvc_upd f o
  show _ ∈ ((writeVcpuRegister 6 reg val >>= fun _ => pure [] : SMonad DetExt (List Data)) (wvcS o)).1
  rw [nd_bind_one e]; exact Set.mem_singleton _

theorem vcpuInject_witness (i : Nat) (virq : Virq) : WvcWit (.vcpuInjectIRQ 6 i virq) o o' := by
  let f : Vcpu → Vcpu := fun v => { v with vcpuVgic := { v.vcpuVgic with vgicLr := Function.update v.vcpuVgic.vgicLr i virq } }
  refine wvc_pack ho ho' hne _ (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))) [] (wvcU f) (fun o => ?_) (wvc_u3 f)
  have e : invokeVcpuInjectIrq (Z := DetExt) 6 i virq (wvcS o) = ({((), wvcU f o)}, False) := by
    unfold invokeVcpuInjectIrq
    rw [nd_gets_bind, wvc_cur, if_neg (fun h => h.1 rfl)]
    exact wvc_upd f o
  show _ ∈ ((invokeVcpuInjectIrq 6 i virq >>= fun _ => pure [] : SMonad DetExt (List Data)) (wvcS o)).1
  rw [nd_bind_one e]; exact Set.mem_singleton _

theorem vcpuAck_witness (p : VPPIEventIRQ) : WvcWit (.vcpuAckVPPI 6 p) o o' := by
  let f : Vcpu → Vcpu := fun v => { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked p false }
  refine wvc_pack ho ho' hne _ (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) [] (wvcU f) (fun o => ?_) (wvc_u3 f)
  show _ ∈ ((invokeVcpuAckVppi 6 p >>= fun _ => pure [] : SMonad DetExt (List Data)) (wvcS o)).1
  rw [nd_bind_one (show invokeVcpuAckVppi (Z := DetExt) 6 p (wvcS o) = ({((), wvcU f o)}, False) from wvc_upd f o)]
  exact Set.mem_singleton _


end
end Fl4ProofsA64.P4
