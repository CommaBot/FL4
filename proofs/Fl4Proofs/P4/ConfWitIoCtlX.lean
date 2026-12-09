/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the I/O port control witness**: the subject thread holds the I/O port control cap in
slot `0`, slot `1` is empty; the two worlds differ at the hidden thread. `xwio_witness`: `performIoportControlInvocation` of ports
`0x10`–`0x1F` runs on both (the port mask is written and a port cap inserted), `ioportControl_rr` applies: entry and exit `PasRefined`,
related, different on both sides. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIoCtlX
import Fl4Proofs.P4.ConfWitCsX
import Fl4Proofs.P4.AcTcbInst
import Fl4Proofs.P4.AcUtIVE

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwio_ctl : Cap := .archObjectCap .ioPortControlCap
def xwio_cap : Cap := .archObjectCap (.ioPortCap 0x10 0x1F none)
def xwio_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := xwio_ctl }
def xwio_objs (q : Priority) : List (ObjRef × KernelObject) := (xwp_t1, .tcb xwio_tcb) :: xww_objs q
def xwio_S (q : Priority) : State DetExt := xww_state (xwio_objs q)
def xwio_inv : IoPortControlInvocation := .ioPortControlInvocation 0x10 0x1F (xwc_slot 1) (xwc_slot 0)

theorem xwio_t1Ok : xws_Ok xwp_t1 (.tcb xwio_tcb) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  refine ⟨by simp [xww_ObjL, xwio_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => ?_⟩
  have : c = xwio_ctl ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xwio_tcb, xww_tcb, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · have io : ∀ p : IoPort, HasIoAbs.ioAbs p = wAagSX.objAbs xwp_t1 := fun _ => a1.symm
    constructor <;> simp [xwio_ctl, objRefsAc, archObjRefsAc, aobjRef, untypedRange, capIrqsControlled, acapAsid, io]
  · exact xws_null _

theorem xwio_refined (q : Priority) : PasRefined wAagSX (xwio_S q) := by
  refine xws_refined (fun p ko h => ?_) rfl rfl rfl
  rcases List.mem_cons.mp (xww_mem (show (xwio_objs q).lookup p = some ko from h)) with e | m
  · cases e; exact xwio_t1Ok
  · exact xws_cleanOk (xww_objsOk q _ m)

theorem xwio_joint : xwe_Joint (xwio_S 0) (xwio_S 1) := by
  refine xwe_joint (fun p h => ?_) (xwio_refined 0) (xwio_refined 1) (fun e => ?_)
  · have e := xwe_lookup 0 1 [] p h
    rw [List.append_nil, List.append_nil] at e
    simp only [xwio_objs, List.lookup_cons, e]
  · have q : (0 : Priority) ≠ 1 := by decide
    let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

theorem xwio_run (q : Priority) : ∃ x, x ∈ ((performIoportControlInvocation xwio_inv : SMonad DetExt Unit) (xwio_S q)).1 := by
  have ht : (ioU (xwio_S q) 0x10 0x1F true).kheap xwp_t1 = some (.tcb xwio_tcb) := rfl
  obtain ⟨x, hx⟩ := capInsert_ex ht xwio_cap (i := 0) (j := 1) (by decide) (by decide) rfl
    (by simp [xwio_tcb, xwio_ctl, xww_tcb, defaultTcb, isUntypedCap, tcbField])
  refine ⟨x, ?_⟩
  unfold performIoportControlInvocation xwio_inv
  have mask : ((), ioU (xwio_S q) 0x10 0x1F true) ∈ ((setIoportMask 0x10 0x1F true : SMonad DetExt Unit) (xwio_S q)).1 := by
    unfold setIoportMask
    exact bind_ex ((xwio_S q).archState.x64AllocatedIoPorts, xwio_S q) rfl (bind_ex (_, _) rfl rfl)
  exact bind_ex (_, _) mask (bind_ex (_, _) rfl hx)

/-- What a run leaves behind: `PasRefined`, the port allocated, the hidden thread untouched. -/
theorem xwio_out {q : Priority} {x : Unit × State DetExt}
    (h : x ∈ ((performIoportControlInvocation xwio_inv : SMonad DetExt Unit) (xwio_S q)).1) :
    PasRefined wAagSX x.2 ∧ x.2.kheap xwp_t2 = (xwio_S q).kheap xwp_t2 := by
  unfold performIoportControlInvocation xwio_inv at h
  obtain ⟨⟨u1, s1⟩, h1, hx1⟩ := bind_mem h
  have e1 : s1 = ioU (xwio_S q) 0x10 0x1F true := setIoportMask_mem h1
  obtain ⟨y2, h2, hx2⟩ := bind_mem hx1
  have e2 := pure_mem h2
  subst e2
  change x ∈ ((capInsert xwio_cap (xwc_slot 0) (xwc_slot 1) : SMonad DetExt Unit) s1).1 at hx2
  have p1 : PasRefined wAagSX s1 := by
    rw [e1]; exact PasRefined.of_same (xwio_refined q) rfl rfl rfl rfl
  have lab : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have self : ∀ (a : Auth) (l : ExL), l = ExL.lo → (wAagSX.objAbs xwp_t1, a, l) ∈ wAagSX.policy := fun _ l hl => by
    rw [lab, hl]; exact rfl
  have pol : ∀ σ' : State DetExt, CapPolicyOk wAagSX σ' xwp_t1 xwio_cap := fun σ' =>
    { objs := fun a o ho _ => by simp [xwio_cap, objRefsAc, archObjRefsAc, aobjRef] at ho
      untyped := fun o ho => by simp [xwio_cap, untypedRange] at ho
      reply := fun _ _ _ _ _ hc => by cases hc
      replyLbl := fun _ _ hc => by cases hc
      replyGrantOk := fun _ _ hc => by cases hc
      asid := fun a asid hc ha => by cases hc; simp [acapAsid] at ha
      irq := fun i hi => by simp [xwio_cap, capIrqsControlled] at hi
      io := fun _ _ _ _ _ _ _ => self _ _ rfl
      ioCtl := fun hc => by cases hc }
  refine ⟨(capInsert_step_pol p1 (xwc_lab 0) (xwc_lab 1) pol hx2).2, ?_⟩
  obtain ⟨c, s5, s6, -, hu, hs, ex⟩ := capInsert_run hx2
  rw [ex]
  show s6.kheap xwp_t2 = _
  rw [setCap_ne hs xwc_t2, setUC_ne hu xwc_t2, e1]
  rfl

/-- **The I/O port control witness.** -/
theorem xwio_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwio_S 0) ∧ PasRefined wAagSX (xwio_S 1) ∧ xwio_S 0 ≠ xwio_S 1 ∧
    ∃ x y, x ∈ ((performIoportControlInvocation xwio_inv : SMonad DetExt Unit) (xwio_S 0)).1 ∧
      y ∈ ((performIoportControlInvocation xwio_inv : SMonad DetExt Unit) (xwio_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwio_joint
  obtain ⟨x, hx⟩ := xwio_run 0
  obtain ⟨y, hy⟩ := xwio_run 1
  have r := ioportControl_rr j.2.2.1 j.2.2.2.1 0x10 0x1F (dest := xwc_slot 1) (ctrl := xwc_slot 0) (xwc_read 0) (xwc_read 1)
    ((xwc_lab 0).trans (xwc_lab 1).symm) (xwc_cdtLab rfl) (xwc_cdtLab rfl) x hx y hy
  obtain ⟨px, kx⟩ := xwio_out hx
  obtain ⟨py, ky⟩ := xwio_out hy
  refine ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, x, y, hx, hy, r.1, r.2.1, r.2.2, px, py, fun e => ?_⟩
  have h : (xwio_S 0).kheap xwp_t2 = (xwio_S 1).kheap xwp_t2 :=
    kx.symm.trans ((congrArg (fun s : State DetExt => s.kheap xwp_t2) e).trans ky)
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg f h)

end

end Fl4Proofs.P4
