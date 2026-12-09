/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the witness of the fault transfer into a receive buffer**, on the world of
`ConfWitIpcBufBaseX`. The faulting sender has an unknown-syscall fault, whose message is longer than four words, and every register is 1.
`xwibf_fault_witness`: every premise of `xibf_doIpcTransfer_rr` holds, `doIpcTransfer` has a run in both worlds, the receiver's page takes a
non-zero byte in buffer word 5, and the exits are related, refined and different. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIpcBufBaseX
import Fl4Proofs.P4.ConfIpcFaultBufX
import Fl4Proofs.P4.ConfWitTcbX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwibf_fault : Fault := .unknownSyscallException 7
def xwibf_arF : ArchTcb := (withRegs (defaultTcb xwp_loD) fun _ => 1).tcbArch
def xwibf_ft : Tcb := xwibf_tcb xwibf_ps xwibf_arF (some xwibf_fault)

theorem xwibf_fpre (q : Priority) : XibfIpcPre xwibf_s xwibf_r xwibf_pr xwibf_fault (xwibf_S xwibf_ft q) := by
  refine ⟨⟨xwibf_ft, xwibf_rt, xwibf_ks _ q, xwibf_kr _ q, rfl, fun _ h => (by cases h), fun w hw => ?_⟩, fun xr h => ?_⟩
  · have m := (List.of_mem_zip hw).1
    have lt : w.1 < 128 := by
      simp [List.mem_range'] at m
      omega
    exact xwibf_words _ q lt
  · have e : xr = xwibf_rt := KernelObject.tcb.inj (Option.some.inj (h.symm.trans (xwibf_kr _ q)))
    rw [e]
    exact xwibf_buf _ (Or.inr rfl) _ _ _

def xwibf_Y (q : Priority) : State DetExt := xibf_post (xwibf_S xwibf_ft q) xwibf_r xwibf_pr xwibf_rt xwibf_ft xwibf_fault 0

theorem xwibf_frun (q : Priority) : ((), xwibf_Y q) ∈
    ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_ft q)).1 := by
  obtain ⟨⟨xs, xr, hks, hkr, hf, htm, hbuf⟩, hrb⟩ := xwibf_fpre q
  have e1 : xs = xwibf_ft := KernelObject.tcb.inj (Option.some.inj (hks.symm.trans (xwibf_ks _ q)))
  have e2 : xr = xwibf_rt := KernelObject.tcb.inj (Option.some.inj (hkr.symm.trans (xwibf_kr _ q)))
  rw [e1] at hks hf htm hbuf
  rw [e2] at hkr
  have run : doIpcTransfer (Z := DetExt) xwibf_s none 0 false xwibf_r (xwibf_S xwibf_ft q) = ({((), xwibf_Y q)}, False) := by
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eq hkr true), hrb _ (xwibf_kr _ q), nd_bind_one (threadGet_eq _ hks), hf]
    exact xibf_transfer_eq hks hkr hf htm hbuf 0
  rw [run]; rfl

theorem xwibf_Yheap (q : Priority) : (xwibf_Y q).kheap =
    (updHeap (xwibf_B xwibf_ft q) xwibf_r (.tcb (xibf_tcb xwibf_rt xwibf_ft xwibf_fault 0))).kheap := rfl

theorem xwibf_Yrefined (q : Priority) : PasRefined wAagSX (xwibf_Y q) := by
  have e : xibf_tcb xwibf_rt xwibf_ft xwibf_fault 0 =
      { xwibf_rt with tcbArch := (xibf_tcb xwibf_rt xwibf_ft xwibf_fault 0).tcbArch } := rfl
  have ok : xws_Ok xwibf_r (.tcb (xibf_tcb xwibf_rt xwibf_ft xwibf_fault 0)) := by
    rw [e]
    exact xwibf_tcbOk xwibf_loR (Or.inr rfl) _ none
  have p : PasRefined wAagSX (updHeap (xwibf_B xwibf_ft q) xwibf_r (.tcb (xibf_tcb xwibf_rt xwibf_ft xwibf_fault 0))) :=
    xws_refined (xwtcb_upd (fun _ _ h => xwibf_ok _ _ q h) ok) rfl rfl rfl
  exact PasRefined.of_same p (xwibf_Yheap q) rfl rfl rfl

set_option maxRecDepth 20000 in
/-- **The fault-into-buffer witness.** -/
theorem xwibf_fault_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwibf_S xwibf_ft 0) ∧ PasRefined wAagSX (xwibf_S xwibf_ft 1) ∧
    ((), xwibf_Y 0) ∈ ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_ft 0)).1 ∧
    ((), xwibf_Y 1) ∈ ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_ft 1)).1 ∧
    (xwibf_S xwibf_ft 0).machineState.underlyingMemory 0x102028#64 = 0 ∧
    (xwibf_Y 0).machineState.underlyingMemory 0x102028#64 = 1 ∧
    ReadsEquivX wAagSX (xwibf_Y 0) (xwibf_Y 1) ∧ AffectsEquivX wAagSX ExL.lo (xwibf_Y 0) (xwibf_Y 1) ∧
    PasRefined wAagSX (xwibf_Y 0) ∧ PasRefined wAagSX (xwibf_Y 1) ∧ xwibf_Y 0 ≠ xwibf_Y 1 := by
  have j := xwibf_joint xwibf_arF (some xwibf_fault)
  have r := xibf_doIpcTransfer_rr wAagSX ExL.lo xwibf_s xwibf_r xwibf_pr xwibf_fault none 0 false
    (xwp_read (p := xwibf_s) (by decide)) _ _ j.1 j.2 (xwibf_fpre 0) (xwibf_fpre 1) _ (xwibf_frun 0) _ (xwibf_frun 1)
  have p : ∀ q, PasRefined wAagSX (xwibf_S xwibf_ft q) := fun q =>
    PasRefined.of_same (xwibf_pasB xwibf_arF (some xwibf_fault) q) rfl rfl rfl rfl
  have after : (xwibf_Y 0).machineState.underlyingMemory 0x102028#64 = 1 := by
    show mrMem xwibf_um xwibf_pr (mrPairs (xfxMsg xwibf_fault xwibf_ft).2) 0x102028#64 = 1
    decide
  refine ⟨xwp_wfNI, p 0, p 1, xwibf_frun 0, xwibf_frun 1, by decide, after, r.2.1, r.2.2, xwibf_Yrefined 0, xwibf_Yrefined 1,
    fun e => ?_⟩
  have ne : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have k : ∀ q, f ((xwibf_Y q).kheap xwp_t2) = q := fun q => rfl
  exact ne ((k 0).symm.trans ((congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e).trans (k 1)))

end

end Fl4Proofs.P4
