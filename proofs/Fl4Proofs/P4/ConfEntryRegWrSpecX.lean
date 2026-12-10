/-
P4 (DESIGN.md §9), x86_64 confidentiality **single-register-write kit, spec side** (`ConfEntryRegWrSpecX`).

`rwStep t r v := asUser t (setRegister r v)` is one user-register write of thread `t` (for any `r`, `v`). `sinvWR_rw` is `sinvWR_fip` (P3/SpecInvG4f, the FaultIP write) for it: `SInvX` holds at every outcome.
Every ingredient is the family's generic `X_asUser` lemma (the FaultIP kit's lemmas are all `unfold fl4SyscallFaultIP; X_auto` / `ik_arch`), or, where a family has no generic form (`TQ`, `NS`, `GK`, `OIK`,
`CtExit`, `OffReady`, `CAx`, and the arch-only facts), a local `X_rw` by the same macro / `ik_arch`. It lets a witness world have any user registers, which every path with a message label other than 0 needs.
Named premises: none. No [J]/[P]/[W]/[S].
-/
import Fl4Proofs.P3.SpecInvG4f
open Classical

namespace Fl4Proofs.P4

open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvR.B8w

noncomputable section

/-- **One user-register write of thread `t`**. -/
def rwStep (t : ObjRef) (r : Register) (v : Word) : SMonad Unit Unit := asUser t (setRegister r v)

section
variable {t : ObjRef} {r : Register} {v : Word}

theorem tq_rw (t : ObjRef) (r : Register) (v : Word) : SInvQ.TQK (rwStep t r v) :=
  SInvQ.tqx_asUser (X := SInvQ.TT) t _

theorem ns_rw (t : ObjRef) (r : Register) (v : Word) : NSK (rwStep t r v) := by
  unfold rwStep; ns_auto

theorem ctExit_rw : IK SInvAll.CtExit (rwStep t r v) := by
  unfold rwStep
  refine SInvQ.P19.ik_arch (fun σ t x a hx h => ?_) _ _
  obtain ⟨y, hy, hs⟩ := h
  show ∃ y', Function.update σ.kheap t (some (.tcb { x with tcbArch := a })) σ.curThread = some (.tcb y') ∧ _
  by_cases e : σ.curThread = t
  · rw [e] at hy ⊢
    rw [hx] at hy; cases hy
    exact ⟨_, Function.update_self .., hs⟩
  · rw [Function.update_of_ne e]; exact ⟨y, hy, hs⟩

theorem ctQ_rw : IK SInvQ.CtQ (rwStep t r v) := SInvQ.P19.ik_arch (fun _ _ _ _ _ h => h) _ _
theorem simple_rw : IK SInvQ.Simple (rwStep t r v) := SInvQ.P19.ik_arch (fun _ _ _ _ _ h => h) _ _
theorem curScT_rw : IK SInvQ.CurScT (rwStep t r v) := SInvQ.cs_asUser _ _
theorem rs_rw : IK SInvQ.RS (rwStep t r v) := SInvQ.P19.ik_arch (fun _ _ _ _ _ h => h) _ _

theorem fld_rw {σ : State Unit} {w : Unit × State Unit} (hw : w ∈ (rwStep t r v σ).1) :
    w.2.idleThread = σ.idleThread ∧ w.2.idleSc = σ.idleSc ∧ w.2.curThread = σ.curThread := by
  have h := SInvQ.P19.ik_arch (P := fun σ' : State Unit => (σ'.idleThread, σ'.idleSc, σ'.curThread) = (σ.idleThread, σ.idleSc, σ.curThread))
    (fun _ _ _ _ _ h => h) t (setRegister r v) σ rfl w hw
  simp only [Prod.mk.injEq] at h
  exact h

theorem offReady_rw : IK Sched.OffReady (rwStep t r v) := by
  unfold rwStep
  refine SInvQ.P19.ik_arch (fun σ t x a hx h => ?_) _ _
  intro y n hy
  change Function.update σ.kheap t (some (.tcb { x with tcbArch := a })) σ.curSc = some (.schedContext y n) at hy
  by_cases e : σ.curSc = t
  · exfalso
    rw [e, Function.update_self] at hy; cases hy
  · rw [Function.update_of_ne e] at hy
    exact h y n hy

theorem cAx_rw : IK SInvR.CAx (rwStep t r v) := by
  unfold rwStep
  refine SInvQ.P19.ik_arch (fun σ t x a hx h => ?_) _ _
  intro hne
  obtain ⟨x0, c, y, n, h1, h2, h3, h4⟩ := h hne
  have hct : c ≠ t := fun e => by rw [e, hx] at h3; cases h3
  have h3' : Function.update σ.kheap t (some (.tcb { x with tcbArch := a })) c = some (.schedContext y n) := by
    rw [Function.update_of_ne hct]; exact h3
  by_cases e : σ.curThread = t
  · rw [e, hx] at h1; cases h1
    refine ⟨{ x with tcbArch := a }, c, y, n, ?_, h2, h3', h4⟩
    show Function.update σ.kheap t _ σ.curThread = _
    rw [e, Function.update_self]
  · exact ⟨x0, c, y, n, by show Function.update σ.kheap t _ σ.curThread = _; rw [Function.update_of_ne e]; exact h1,
      h2, h3', h4⟩

theorem gkV_rw (t : ObjRef) (r : Register) (v : Word) : SInvV.GK (rwStep t r v) := by
  unfold rwStep; gk_auto

theorem oiAll_rw {N : SInvAll.OIx} (t : ObjRef) (r : Register) (v : Word) : SInvAll.OIK N (rwStep t r v) := by
  unfold rwStep; oi_auto

end

set_option maxHeartbeats 4000000 in
theorem sinvWR_rw (t : ObjRef) (r : Register) (v : Word) {σ : State Unit} (h : SInvW σ ∧ SInvE.RPos σ) :
    ∀ w ∈ (rwStep t r v σ).1, SInvW w.2 ∧ SInvE.RPos w.2 := by
  intro w hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hCE⟩, hOI⟩, ⟨⟨hTQ, hSA⟩, hCQ, hSi, hCS⟩, hRB, hT4⟩, hRS⟩, hBSA⟩, hVB⟩, hRd, hOR, hCA⟩, hRP⟩ := h
  obtain ⟨hid, hisc, -⟩ := fld_rw (t := t) (r := r) (v := v) hw
  have hU : SInvU.uV w.2 = SInvU.uV σ := SInvU.uk_asUser t (setRegister r v) σ rfl w hw
  have hN : w.2.interruptIrqNode = σ.interruptIrqNode := SInvU.nk_asUser t (setRegister r v) σ rfl w hw
  have hcap : SInvU.capAt w.2 = SInvU.capAt σ := congrArg (fun v => v.2.1) hU
  have hvc := (show SInv.IK SInv.VfC (rwStep t r v) by unfold rwStep; vfc_auto) σ
    ⟨(SInv.vfhV_iff σ).2 hA.vfh, hA.cnDom⟩ w hw
  have hb := (SInv.b_of_gf (fun _ _ => SInv.fg_asUser t (setRegister r v)) :
    SInv.BK [] [] [] (fun _ => True) (rwStep t r v)) σ
    ((SInv.b_nil_iff σ).2 ⟨hA.fts, hA.nqb⟩) w hw
  have hb' := (SInv.b_nil_iff _).1 hb
  have hv := SInvV.hv_asUser (P := SInvV.VI) t (setRegister r v) σ ⟨hA.vim, hA.vih, trivial⟩ w hw
  have hq := (SInv.nq_nil_iff _).1 (SInv.nq_asUser (K := []) t (setRegister r v) σ
    ((SInv.nq_nil_iff σ).2 ⟨hA.nq, hA.epq⟩) w hw)
  have hl := (SInv.il_nil_iff _).1 (SInv.il_asUser (K := []) t (setRegister r v) σ ((SInv.il_nil_iff σ).2 hA.live) w hw)
  have hvi := SInvI.vi_asUser (b := false) t (setRegister r v) σ
    hA.vi w hw
  have hoi := SInvF.oi_asUser (Qo := σ.archState.x64CurrentFpuOwner) t (setRegister r v) σ
    ⟨rfl, fun o ho => (hA.ft o ho).1⟩ w hw
  have hsl := hA.sl
  have hsc := (SInvL.sl_nil_iff _).1 (SInvL.sl_asUser (K := []) t (setRegister r v) σ
    ((SInvL.sl_nil_iff σ).2 hsl.1.1) w hw)
  have hA' : SInvAll.SInvA w.2 := {
    vfh := (SInv.vfhV_iff _).1 hvc.1
    cnDom := hvc.2
    fts := hb'.1
    nqb := hb'.2
    ns := ns_rw t r v σ hA.ns w hw
    sg := ⟨fun irq a h' => hA.sg.irq irq a (by rw [hN] at h'; rwa [hcap] at h'),
      fun p cref a h' hf irq => by rw [hN]; exact hA.sg.ref p cref a (by rwa [hcap] at h') hf irq,
      fun p cref a h' hf => by rw [hid]; exact hA.sg.idle p cref a (by rwa [hcap] at h') hf⟩
    idleOut := by unfold SInvG.IdleOutV; rw [hU, hid]; exact hA.idleOut
    dom := SInvDom.dp_of_dl (SInvDom.dl_asUser' t (setRegister r v)) σ w hA.dom hw
    vim := hv.1
    vih := hv.2.1
    vmt := gkV_rw t r v _ SInvV.wl_vmt σ hA.vmt w hw
    ut := by
      have h0 := hA.ut
      refine (show SInvU.UtInv''V (SInvU.uV w.2) ∧ SInvU.IrqOutV w.2.interruptIrqNode (SInvU.uV w.2) from ?_)
      rw [hU, hN]; exact h0
    nq := hq.1
    epq := hq.2
    live := hl
    vi := by unfold SInvI.ValidIdle; rw [hid, hisc]; exact hvi
    ft := fun o ho => ⟨hoi.2 o (hoi.1.symm.trans ho),
      let ⟨s, hs⟩ := (hA.ft o (hoi.1.symm.trans ho)).2; ⟨s, by rw [hcap]; exact hs⟩⟩
    sl := ⟨⟨by show SInvL.ScLiveT (w.2.idleThread, w.2.idleSc) w.2; rw [hid, hisc]; exact hsc,
        by unfold SInvL.IdleScOutV; rw [hU, hisc]; exact hsl.1.2.1,
        SInvL.nb_asUser t (setRegister r v) σ hsl.1.2.2.1 w hw,
        SInvB.scInv_of_br hsl.1.2.2.2 (SInvB.sb_asUser (h0 := σ.kheap) t (setRegister r v) σ (SInvB.BR.refl _) w hw)⟩,
      by show SInvL.ScKindRV (SInvU.uV w.2); rw [hU]; exact hsl.2⟩
    cs := curScT_rw (t := t) (r := r) (v := v) σ hA.cs w hw }
  have hOI' : SInvAll.OnlyIdle w.2 := by
    have h0 := oiAll_rw (N := σ.idleThread) t r v σ hOI w hw
    intro t' x hx hs; rw [hid]; exact h0 t' x hx hs
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hA', ctExit_rw (t := t) (r := r) (v := v) σ hCE w hw⟩, hOI'⟩,
    ⟨⟨tq_rw t r v σ hTQ w hw, SInvQ.sa_asUser t (setRegister r v) σ hSA w hw⟩,
      ctQ_rw (t := t) (r := r) (v := v) σ hCQ w hw, simple_rw (t := t) (r := r) (v := v) σ hSi w hw, curScT_rw (t := t) (r := r) (v := v) σ hCS w hw⟩,
    SInvQ.rb_asUser (k := true) t (setRegister r v) σ hRB w hw, SInvQ.q4_asUser t (setRegister r v) σ hT4 w hw⟩,
    rs_rw (t := t) (r := r) (v := v) σ hRS w hw⟩, SInvR.B8g.ba_asUser t (setRegister r v) σ hBSA w hw⟩, ?_⟩,
    SInvR.rd_asUser t (setRegister r v) σ hRd w hw, offReady_rw (t := t) (r := r) (v := v) σ hOR w hw, cAx_rw (t := t) (r := r) (v := v) σ hCA w hw⟩,
    SInvE.pz_asUser t (setRegister r v) σ hRP w hw⟩
  intro t' hs hne hsw
  exact SInvR.B8q.ve_asUser (E := fun _ => False) t (setRegister r v) σ (fun t'' _ => hVB t'') w hw t' not_false hs hne hsw


end

end Fl4Proofs.P4
