/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the IPC-buffer witness: buffer words are really copied**, on the world of
`ConfWitIpcBufBaseX`. The message has length 6, so words 5 and 6 go through the buffers. `xwibf_witness`: every premise of `xix_rr_buf`
holds, `doIpcTransfer` has a run in both worlds, the receiver's page takes the sender's non-zero byte, and the exits are related, refined and
different. No extra caps (`grant = false`); the receiver has no CSpace root, so no receive slot. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitIpcBufBaseX
import Fl4Proofs.P4.ConfWitPolishBufX
import Fl4Proofs.P4.ConfWitTcbX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- A sender whose message info asks for six words. -/
def xwibf_ar : ArchTcb := (setReg (defaultTcb xwp_loD) msg_info_register 6).tcbArch
def xwibf_st : Tcb := xwibf_tcb xwibf_ps xwibf_ar none

theorem xwibf_len : bufIdx (xix_nLen xwibf_st) = [5, 6] := by decide

theorem xwibf_pre (q : Priority) :
    xix_BufPre xwibf_s xwibf_r false (xwibf_S xwibf_st q) ∧ xix_BufRead wAagSX xwibf_s xwibf_r (xwibf_S xwibf_st q) := by
  have sb : ipcBufOf false xwibf_st = some xwibf_ps := xwibf_buf _ (Or.inl rfl) _ _ _
  have rb : ipcBufOf true xwibf_rt = some xwibf_pr := xwibf_buf _ (Or.inr rfl) _ _ _
  have als : ∀ k, k < 128 → (bufAddr xwibf_ps k).toNat % 8 = 0 := by decide
  have alr : ∀ k, k < 128 → (bufAddr xwibf_pr k).toNat % 8 = 0 := by decide
  have ec : xix_copySt (xwibf_S xwibf_st q) xwibf_r xwibf_st xwibf_rt xwibf_pr =
      setUm (updK (xwibf_S xwibf_st q) xwibf_r (.tcb (xix_xcTcb xwibf_st xwibf_rt)))
        (copyBufMem xwibf_um xwibf_ps xwibf_pr (bufIdx (xix_nLen xwibf_st))) := by
    unfold xix_copySt
    rw [sb]
    rfl
  have k2 : (xix_copySt (xwibf_S xwibf_st q) xwibf_r xwibf_st xwibf_rt xwibf_pr).kheap xwibf_r =
      some (.tcb (xix_xcTcb xwibf_st xwibf_rt)) := by
    rw [ec]
    have h : (updK (xwibf_S xwibf_st q) xwibf_r (.tcb (xix_xcTcb xwibf_st xwibf_rt))).kheap xwibf_r =
        some (.tcb (xix_xcTcb xwibf_st xwibf_rt)) := by rw [updK_kheap, Function.update_self]
    exact h
  have nc : isCnodeCap (xix_xcTcb xwibf_st xwibf_rt).tcbCtable = false := by
    have h : xix_xcTcb xwibf_st xwibf_rt = { xwibf_rt with tcbArch := (xix_xcTcb xwibf_st xwibf_rt).tcbArch } :=
      xbs_copyRegs_arch _ _ _
    rw [h]
    rfl
  refine ⟨⟨by decide, xwibf_st, xwibf_rt, xwibf_pr, xwibf_ks _ q, xwibf_kr _ q, rfl, rb, Or.inl rfl, fun b hb x hx => ?_,
    [], xwpl_noSlots k2 nc alr⟩, fun xs xr r h1 _ _ b hb => ?_⟩
  · have eb : b = xwibf_ps := Option.some.inj (hb.symm.trans sb)
    have hx' : x < 128 := by
      rw [xwibf_len] at hx
      simp at hx
      omega
    rw [eb]
    exact ⟨als x hx', (xwibf_words xwibf_st q hx').1, (xwibf_words xwibf_st q hx').2⟩
  · have e : xs = xwibf_st := KernelObject.tcb.inj (Option.some.inj (h1.symm.trans (xwibf_ks _ q)))
    rw [e, sb] at hb
    rw [← Option.some.inj hb]
    exact ⟨xwibf_snw, xwibf_sread⟩

/-- The exit of the transfer. -/
def xwibf_X (q : Priority) : State DetExt := xix_bufStep (xwibf_S xwibf_st q) xwibf_r xwibf_st xwibf_rt xwibf_pr 0

theorem xwibf_run (q : Priority) : ((), xwibf_X q) ∈
    ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_st q)).1 := by
  obtain ⟨xs, xr, rb, h1, h2, h3, he⟩ := xix_buf_eq none 0 false (xwibf_pre q).1
  have e1 : xs = xwibf_st := KernelObject.tcb.inj (Option.some.inj (h1.symm.trans (xwibf_ks _ q)))
  have e2 : xr = xwibf_rt := KernelObject.tcb.inj (Option.some.inj (h2.symm.trans (xwibf_kr _ q)))
  have e3 : rb = xwibf_pr := by
    rw [e2] at h3
    exact Option.some.inj (h3.symm.trans (xwibf_buf _ (Or.inr rfl) _ _ _))
  rw [he, e1, e2, e3]
  rfl

theorem xwibf_Xum (q : Priority) :
    (xwibf_X q).machineState.underlyingMemory = copyBufMem xwibf_um xwibf_ps xwibf_pr [5, 6] := by
  have sb : ipcBufOf false xwibf_st = some xwibf_ps := xwibf_buf _ (Or.inl rfl) _ _ _
  unfold xwibf_X xix_bufStep xix_copySt
  rw [sb, ← xwibf_len]
  rfl

/-- The exit's heap: two writes of the receiver's TCB. -/
theorem xwibf_Xheap (q : Priority) : (xwibf_X q).kheap = (updHeap (updHeap (xwibf_B xwibf_st q) xwibf_r
    (.tcb (xix_xcTcb xwibf_st xwibf_rt))) xwibf_r (.tcb (xix_finalTcb xwibf_st xwibf_rt 0))).kheap := by
  have sb : ipcBufOf false xwibf_st = some xwibf_ps := xwibf_buf _ (Or.inl rfl) _ _ _
  unfold xwibf_X xix_bufStep xix_copySt
  rw [sb]
  rfl

theorem xwibf_Xrefined (q : Priority) : PasRefined wAagSX (xwibf_X q) := by
  have e1 : xix_xcTcb xwibf_st xwibf_rt = { xwibf_rt with tcbArch := (xix_xcTcb xwibf_st xwibf_rt).tcbArch } :=
    xbs_copyRegs_arch _ _ _
  have e2 : xix_finalTcb xwibf_st xwibf_rt 0 = { xwibf_rt with tcbArch := (xix_finalTcb xwibf_st xwibf_rt 0).tcbArch } := by
    unfold xix_finalTcb
    rw [e1]
    rfl
  have ok : ∀ ar, xws_Ok xwibf_r (.tcb { xwibf_rt with tcbArch := ar }) := fun ar =>
    xwibf_tcbOk xwibf_loR (Or.inr rfl) ar none
  have p : PasRefined wAagSX (updHeap (updHeap (xwibf_B xwibf_st q) xwibf_r (.tcb (xix_xcTcb xwibf_st xwibf_rt))) xwibf_r
      (.tcb (xix_finalTcb xwibf_st xwibf_rt 0))) :=
    xws_refined (xwtcb_upd (xwtcb_upd (fun _ _ h => xwibf_ok _ _ q h) (by rw [e1]; exact ok _)) (by rw [e2]; exact ok _))
      rfl rfl rfl
  have sb : ipcBufOf false xwibf_st = some xwibf_ps := xwibf_buf _ (Or.inl rfl) _ _ _
  refine PasRefined.of_same p (xwibf_Xheap q) ?_ ?_ ?_ <;> (unfold xwibf_X xix_bufStep xix_copySt; rw [sb]; rfl)

/-- **The buffer-copy witness.** -/
theorem xwibf_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwibf_S xwibf_st 0) ∧ PasRefined wAagSX (xwibf_S xwibf_st 1) ∧
    ((), xwibf_X 0) ∈ ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_st 0)).1 ∧
    ((), xwibf_X 1) ∈ ((doIpcTransfer xwibf_s none 0 false xwibf_r : SMonad DetExt Unit) (xwibf_S xwibf_st 1)).1 ∧
    (xwibf_S xwibf_st 0).machineState.underlyingMemory 0x102028#64 = 0 ∧
    (xwibf_X 0).machineState.underlyingMemory 0x102028#64 = 1 ∧
    ReadsEquivX wAagSX (xwibf_X 0) (xwibf_X 1) ∧ AffectsEquivX wAagSX ExL.lo (xwibf_X 0) (xwibf_X 1) ∧
    PasRefined wAagSX (xwibf_X 0) ∧ PasRefined wAagSX (xwibf_X 1) ∧ xwibf_X 0 ≠ xwibf_X 1 := by
  have j := xwibf_joint xwibf_ar none
  have r := xix_rr_buf wAagSX ExL.lo xwibf_s xwibf_r none 0 false (xwp_read (p := xwibf_s) (by decide)) xwibf_loR
    _ _ j.1 j.2 (xwibf_pre 0) (xwibf_pre 1) _ (xwibf_run 0) _ (xwibf_run 1)
  have p : ∀ q, PasRefined wAagSX (xwibf_S xwibf_st q) := fun q =>
    PasRefined.of_same (xwibf_pasB xwibf_ar none q) rfl rfl rfl rfl
  have after : (xwibf_X 0).machineState.underlyingMemory 0x102028#64 = 1 := by
    rw [xwibf_Xum]; decide
  refine ⟨xwp_wfNI, p 0, p 1, xwibf_run 0, xwibf_run 1, by decide, after, r.2.1, r.2.2, xwibf_Xrefined 0, xwibf_Xrefined 1,
    fun e => ?_⟩
  have ne : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have k : ∀ q, f ((xwibf_X q).kheap xwp_t2) = q := fun q => by rw [xwibf_Xheap]; rfl
  exact ne ((k 0).symm.trans ((congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e).trans (k 1)))

end

end Fl4Proofs.P4
