/-
P3 (AArch64): the CopyRegisters transfer over the merged views.

* **`tcbCopyRegisters_viewsTransferA`**: the frame and GP transfers (with the `FaultIP -> NextIP`
  copy) refine the abstract transfer and keep every merged view.

No named premise.
-/
import Fl4ProofsA64.P3.TcbRegViewA
import Fl4ProofsA64.P3.TcbInvokeCopySpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem copyViews_appendA {α StateType : Type} (f : α → Fl4Spec.NonDet StateType Unit) (xs ys : List α) :
    Fl4Spec.NonDet.mapMx f (xs ++ ys) =
      (Fl4Spec.NonDet.mapMx f xs >>= fun _ => Fl4Spec.NonDet.mapMx f ys) := by
  induction xs with
  | nil =>
    change Fl4Spec.NonDet.mapMx f ys =
      ((pure () : Fl4Spec.NonDet StateType Unit) >>= fun _ => Fl4Spec.NonDet.mapMx f ys)
    rw [nd_pure_bindD]
  | cons x xs ih =>
    funext state
    change (f x >>= fun _ => Fl4Spec.NonDet.mapMx f (xs ++ ys)) state =
      ((f x >>= fun _ => Fl4Spec.NonDet.mapMx f xs) >>= fun _ => Fl4Spec.NonDet.mapMx f ys) state
    rw [ih, Sched.nd_bind_assocSc]

private def CopyViewInv (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (σ0 : State Unit)
    (dest src p : U64) (rs : List Register) (i : Nat) (s : S) : Prop :=
  ∃ σ : State Unit,
    ((), σ) ∈ (Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64))
      (rs.take i) σ0).1 ∧
    TcbIpcViewsA st Z m κ N E R Bf stack s σ ∧ vcpu.bound st s dest = ok p

private theorem tcbCopyViewStepA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {stack : U64 → List U64} {σ0 : State Unit} {dest src p : U64} (hd : dest ∈ Z.T) (hs : src ∈ Z.T)
    (rs : List Register) (s : S) (j : U64) (hj : j.val < rs.length)
    (hOld : CopyViewInv st Z m κ N E R Bf stack σ0 dest src p rs j.val s) :
    (do
      let r := regIdxA rs[j.val]
      let raw ← obj.Tcb.reg st src s r
      let v ← regs.sanitise_for_tcb st s dest r raw
      obj.Tcb.set_reg st dest s r v) ⦃ s' =>
      CopyViewInv st Z m κ N E R Bf stack σ0 dest src p rs (j.val + 1) s' ⦄ := by
  obtain ⟨σ, hRun, V, hVcpu⟩ := hOld
  obtain ⟨xd, hkd, _⟩ := V.ep.tcb dest hd
  obtain ⟨xs, hks, _⟩ := V.ep.tcb src hs
  let r := rs[j.val]
  let v : U64 := ⟨fl4SanitiseRegister (p != 0#u64) r (xs.tcbArch.tcbContext.userRegs r)⟩
  have O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  obtain ⟨hWrite, hSpec, -, -⟩ := tcbCopyRegister_stepA O hP.e V.ep V.rel hd hs hkd hks
    (r := r) (guest := (p != 0#u64)) (fun _ => ⟨p, hVcpu, rfl⟩)
  rw [hWrite, WP.spec_ok]
  have V' := tcbRegWrite_viewsA hP P V hd hkd r v
  have hNew : tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64) r σ =
      ({((), Notif.updK σ (specPtr dest) (.tcb (Notif.setReg xd r v.bv)))}, False) := hSpec
  refine ⟨_, ?_, V', (tcbVcpuLinkRegFrameA s (hP.e.tcb dest hd) r v).trans hVcpu⟩
  rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, copyViews_appendA]
  refine mem_bind_ndD hRun ?_
  change _ ∈ ((tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64) r >>=
    fun _ => Fl4Spec.NonDet.pure ()) σ).1
  rw [Notif.nd_bind_one hNew]
  rfl

private theorem tcbCopyViews_frameA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {dest src p : U64} (hd : dest ∈ Z.T) (hs : src ∈ Z.T)
    (hVcpu : vcpu.bound st s dest = ok p) :
    tcb.copy_registers_loop0 st s dest src 0#u64 ⦃ s' => ∃ σ',
      ((), σ') ∈ (Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64))
        frameRegisters σ).1 ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  have hStart : CopyViewInv st Z m κ N E R Bf stack σ dest src p frameRegisters 0 s := ⟨σ, rfl, V, hVcpu⟩
  refine WP.spec_mono (tcbCopyRegisters_frameLoopA
    (I := fun n s' => CopyViewInv st Z m κ N E R Bf stack σ dest src p frameRegisters n s')
    hStart (tcbCopyViewStepA hP P hd hs frameRegisters)) ?_
  rintro s' ⟨σ', hRun, V', hLink⟩
  rw [List.take_length] at hRun
  exact ⟨σ', hRun, V', hLink⟩

private theorem tcbCopyViews_gpA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {dest src p : U64} (hd : dest ∈ Z.T) (hs : src ∈ Z.T)
    (hVcpu : vcpu.bound st s dest = ok p) :
    tcb.copy_registers_loop1 st s dest src 0#u64 ⦃ s' => ∃ σ',
      ((), σ') ∈ (Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64))
        gpRegisters σ).1 ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  have hStart : CopyViewInv st Z m κ N E R Bf stack σ dest src p gpRegisters 0 s := ⟨σ, rfl, V, hVcpu⟩
  refine WP.spec_mono (tcbCopyRegisters_gpLoopA
    (I := fun n s' => CopyViewInv st Z m κ N E R Bf stack σ dest src p gpRegisters n s')
    hStart (tcbCopyViewStepA hP P hd hs gpRegisters)) ?_
  rintro s' ⟨σ', hRun, V', hLink⟩
  rw [List.take_length] at hRun
  exact ⟨σ', hRun, V', hLink⟩

private theorem tcbCopyViews_framePcA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {dest src p : U64} (hd : dest ∈ Z.T) (hs : src ∈ Z.T)
    (hVcpu : vcpu.bound st s dest = ok p) (frame : Bool) :
    (if frame then do
      let sFrame ← tcb.copy_registers_loop0 st s dest src 0#u64
      let pc := L.mem sFrame (regA dest layout.reg.FAULT_IP)
      ok (L.wr sFrame (regA dest layout.reg.NEXT_IP) pc)
    else ok s) ⦃ s' => ∃ σ',
      ((), σ') ∈ (Fl4Spec.NonDet.when frame (do
        Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters
        let pc ← asUser (specPtr dest) getRestartPC
        asUser (specPtr dest) (setNextPC pc)) σ).1 ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  by_cases hFrame : frame = true
  · rw [if_pos hFrame]
    refine WP.spec_bind (tcbCopyViews_frameA hP P V hd hs hVcpu) ?_
    rintro sF ⟨σF, hRun, VF, hLink⟩
    obtain ⟨x, hk, hx⟩ := VF.ep.tcb dest hd
    let pc := L.mem sF (regA dest layout.reg.FAULT_IP)
    have hPc : pc.bv = x.tcbArch.tcbContext.userRegs .faultIP := by
      show (L.mem sF (regA dest layout.reg.FAULT_IP)).bv = _
      rw [← regIdxA_faultIP]
      exact hx.regs .faultIP
    have V1 := tcbRegWrite_viewsA hP P VF hd hk .nextIP pc
    have hLink1 := (tcbVcpuLinkRegFrameA sF (hP.e.tcb dest hd) .nextIP pc).trans hLink
    rw [regIdxA_nextIP] at V1 hLink1
    refine (WP.spec_ok _).2 ⟨_, ?_, V1, hLink1⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos hFrame]
    refine mem_bind_ndD hRun ?_
    have hSpec : (do
        let word ← asUser (specPtr dest) getRestartPC
        asUser (specPtr dest) (setNextPC word)) σF =
        ({((), Notif.updK σF (specPtr dest) (.tcb (Notif.setReg x .nextIP pc.bv)))}, False) := by
      change ((asUser (specPtr dest) (getRegister .faultIP)) >>= fun word =>
        asUser (specPtr dest) (setRegister .nextIP word)) σF = _
      rw [Notif.nd_bind_one (asUser_getRegister_eqA hk .faultIP), ← hPc]
      exact Notif.asUser_setRegister_eq .nextIP pc.bv hk
    rw [hSpec]
    rfl
  · rw [if_neg hFrame, WP.spec_ok]
    refine ⟨σ, ?_, V, hVcpu⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg hFrame]
    rfl

/-- **The CopyRegisters transfer keeps the merged views.** -/
theorem tcbCopyRegisters_viewsTransferA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {dest src p : U64} (hd : dest ∈ Z.T) (hs : src ∈ Z.T)
    (hVcpu : vcpu.bound st s dest = ok p) (frame gp : Bool) :
    (do
      let sFrame ← if frame then do
        let s' ← tcb.copy_registers_loop0 st s dest src 0#u64
        let pc := L.mem s' (regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (regA dest layout.reg.NEXT_IP) pc)
        else ok s
      if gp then tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame) ⦃ s' => ∃ σ',
      ((), σ') ∈ ((do
        Fl4Spec.NonDet.when frame (do
          Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters
          let pc ← asUser (specPtr dest) getRestartPC
          asUser (specPtr dest) (setNextPC pc))
        Fl4Spec.NonDet.when gp
          (Fl4Spec.NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) gpRegisters)) σ).1 ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s' σ' ⦄ := by
  refine WP.spec_bind (tcbCopyViews_framePcA hP P V hd hs hVcpu frame) ?_
  rintro sF ⟨σF, hFrame, VF, hLink⟩
  by_cases hGp : gp = true
  · rw [if_pos hGp]
    refine WP.spec_mono (tcbCopyViews_gpA hP P VF hd hs hLink) ?_
    rintro s' ⟨σ', hRun, V', -⟩
    refine ⟨σ', mem_bind_ndD hFrame ?_, V'⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos hGp]
    exact hRun
  · rw [if_neg hGp, WP.spec_ok]
    refine ⟨σF, mem_bind_ndD hFrame ?_, VF⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg hGp]
    rfl

end
end
end Fl4ProofsA64.P3.Endp
