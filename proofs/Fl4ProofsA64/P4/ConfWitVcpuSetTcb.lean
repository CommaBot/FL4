/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuSetTcb`**: anti-vacuity witnesses of `dissociateVcpuTcb_rr` (`ConfVcpuSetTcb`) on both branches, and of `performVcpuSetTcb_rr` (`ConfVcpuSetTcb2`):
`lB o` (TCB `1` and VCPU `6` linked, no current VCPU) and `lA o` (the same link, VCPU `6` current and active, so `vcpuInvalidateActive` runs).
`svtAssoc_witness` runs `setTCB 6 1` on the unlinked `cSv none o` (`wvcS o` with two list registers; thread `1` current): it links both ends (the heap of `lB o`) and runs `vcpuSwitch (some 6)` with no current VCPU.
The runs differ only in the hidden notification `3`; both outcomes exist from the definitions and of the `dissociate` runs clear both link fields (`svt_ex`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuDom
import Fl4ProofsA64.P4.ConfVcpuSetTcb2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem svt_step {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {s s1 : State DetExt} {a : α} {Q : β × State DetExt → Prop}
    (h : (a, s1) ∈ (m s).1) (k : ∃ x ∈ (f a s1).1, Q x) : ∃ x ∈ ((m >>= f) s).1, Q x := by
  obtain ⟨x, hx, q⟩ := k
  exact ⟨x, ⟨(a, s1), h, hx⟩, q⟩

theorem svt_read1 : wAagS.canRead 1 := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs 1)
  rw [lo1]; exact SubjectReads.lrefl

/-- TCB `1` without its VCPU link, and VCPU `6` without its TCB link. -/
def svtT : Tcb := { tLk with tcbArch := { tLk.tcbArch with tcbVcpu := none } }
def svtV : Vcpu := { vLk with vcpuTcb := none }

/-- Existence of a run of `dissociateVcpuTcb 6 1` from a linked heap, given the optional invalidation step. -/
theorem svt_ex {o : Notification} {s : State DetExt} (hk : s.kheap = (lB o).kheap)
    (hb : ∃ u : State DetExt, ((), u) ∈ ((NonDet.when (∃ a, s.archState.armCurrentVcpu = some (6, a)) vcpuInvalidateActive : SMonad DetExt Unit) s).1 ∧
      u.kheap = s.kheap ∧ PasRefined wAagS u) :
    ∃ x ∈ ((dissociateVcpuTcb 6 1 : SMonad DetExt Unit) s).1, PasRefined wAagS x.2 ∧ x.2.kheap 3 = some (.notification o) ∧
      x.2.kheap 6 = some (.archObj (.vcpu svtV)) ∧ ∃ t : Tcb, x.2.kheap 1 = some (.tcb t) ∧ t.tcbArch.tcbVcpu = none := by
  obtain ⟨u, hu, uk, up⟩ := hb
  have k1 : s.kheap 1 = some (.tcb tLk) := by rw [hk]; exact (lB_k o).1
  have k6 : s.kheap 6 = some (.archObj (.vcpu vLk)) := by rw [hk]; exact (lB_k o).2.2
  have u1 : u.kheap 1 = some (.tcb tLk) := by rw [uk]; exact k1
  have u3 : u.kheap 3 = some (.notification o) := by rw [uk, hk]; exact (lB_k o).2.1
  have u6 : u.kheap 6 = some (.archObj (.vcpu vLk)) := by rw [uk]; exact k6
  have v6 : (updKScD u 1 (.tcb svtT)).kheap 6 = some (.archObj (.vcpu vLk)) := by
    show Function.update u.kheap 1 (some (.tcb svtT)) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]; exact u6
  have w1 : (updKScD (updKScD u 1 (.tcb svtT)) 6 (.archObj (.vcpu svtV))).kheap 1 = some (.tcb svtT) := by
    show Function.update (Function.update u.kheap 1 (some (.tcb svtT))) 6 (some (.archObj (.vcpu svtV))) 1 = _
    rw [Function.update_of_ne (by decide : (1 : ObjRef) ≠ 6), Function.update_self]
  have p1 : PasRefined wAagS (updKScD u 1 (.tcb svtT)) := PasRefined.of_grow (old := .tcb tLk) up u1
    ⟨rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have p2 : PasRefined wAagS (updKScD (updKScD u 1 (.tcb svtT)) 6 (.archObj (.vcpu svtV))) :=
    PasRefined.of_grow (old := .archObj (.vcpu vLk)) p1 v6 ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  unfold dissociateVcpuTcb
  refine svt_step (a := some 6) (s1 := s) ?_ ?_
  · unfold archThreadGet
    exact ⟨(tLk, s), by rw [getTcb_oneAD k1]; rfl, rfl⟩
  refine svt_step (a := vLk) (s1 := s) (by rw [getK_eq k6]; rfl) ?_
  refine svt_step (a := ()) (s1 := s) ⟨⟨rfl, rfl⟩, rfl⟩ ?_
  refine svt_step (a := s.archState.armCurrentVcpu) (s1 := s) rfl ?_
  refine svt_step hu ?_
  refine svt_step (a := ()) (s1 := updKScD u 1 (.tcb svtT)) ?_ ?_
  · unfold archThreadSet
    exact ⟨(tLk, u), by rw [getTcb_oneAD u1]; rfl, by
      show _ ∈ (setObject 1 (.tcb svtT) u).1
      rw [setObject_eqScD (o' := .tcb svtT) u1 rfl]; rfl⟩
  refine svt_step (a := ()) (s1 := updKScD (updKScD u 1 (.tcb svtT)) 6 (.archObj (.vcpu svtV))) ?_ ?_
  · unfold setVcpu
    show _ ∈ (setObject 6 (.archObj (.vcpu svtV)) (updKScD u 1 (.tcb svtT))).1
    rw [setObject_eqScD (o' := .archObj (.vcpu svtV)) v6 rfl]; rfl
  have hf : ∀ uc : UserContext, (do let sr ← getRegister .spsrEl1; setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr) : UserMonad Unit) uc =
      ({((), (⟨uc.userFpuState, Function.update uc.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩ : UserContext))}, False) := by
    intro uc
    show (getRegister _ >>= _) uc = _
    rw [nd_bind_one (rfl : getRegister .spsrEl1 uc = ({(_, uc)}, False))]
    rfl
  rw [asUser_writeAD w1 (hf _)]
  refine ⟨_, Set.mem_singleton _, PasRefined.of_grow (old := .tcb svtT) p2 w1
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩, ?_, ?_, ?_⟩
  · simp only [updK_kheap]
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 1)]
    show Function.update (Function.update u.kheap 1 (some (.tcb svtT))) 6 (some (.archObj (.vcpu svtV))) 3 = _
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 6), Function.update_of_ne (by decide : (3 : ObjRef) ≠ 1)]; exact u3
  · simp only [updK_kheap]
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]
    show Function.update (Function.update u.kheap 1 (some (.tcb svtT))) 6 (some (.archObj (.vcpu svtV))) 6 = _
    rw [Function.update_self]
  · simp only [updK_kheap]
    exact ⟨_, Function.update_self _ _ _, rfl⟩

theorem svt_di (o : Notification) {s : State DetExt} (hk : s.kheap = (lB o).kheap) : DI 6 1 s :=
  ⟨⟨vLk, by rw [hk]; exact (lB_k o).2.2⟩, tLk, by rw [hk]; exact (lB_k o).1⟩

/-- The linked runs with no current VCPU are related and different. -/
theorem svt_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (lB o) (lB o') ∧ AffectsEquiv wAagS ExL.lo (lB o) (lB o') ∧ lB o ≠ lB o' := by
  have R := ((ReadsEquiv.refl wAagS B0).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF
  have A := ((AffectsEquiv.refl wAagS ExL.lo B0).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  refine ⟨by rw [lB_swap, lB_swap]; exact R, by rw [lB_swap, lB_swap]; exact A, fun h => hne ?_⟩
  have e := (lB_k o).2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (lB_k o').2.1)
  cases e; rfl

theorem svt_rr (c : Option (ObjRef × Bool)) : ReadsRespects wAagS ExL.lo (fun σ => DI 6 1 σ ∧ σ.archState.armCurrentVcpu = c)
    (dissociateVcpuTcb 6 1 : SMonad DetExt Unit) := fun _ _ hR hA hs hs' _ hx _ hy =>
  ⟨rfl, dissociateVcpuTcb_rr wAagS ExL.lo 6 1 c wvc_read svt_read1 hR hA hs hs' hx hy⟩

/-- The interrupt state of the virtual timer shared by all runs. The runs are `cSv none o`: `wvcS o` with two list registers (`wvcS` leaves their number arbitrary) and no current VCPU. -/
def svtSt : IrqState := (wvcS ⟨.idleNtfn, none, none⟩).interruptStates irqVTimerEvent

theorem svt_pre (o : Notification) : v4b_Pre wAagS svtSt 2 none 6 1 (cSv none o) := by
  have k1 : (cSv none o).kheap 1 = some (.tcb tLo) := by
    show (wvcS o).kheap 1 = _
    simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
  refine ⟨⟨rfl, rfl, rfl, fun _ _ h => by cases h⟩, fun x p hx hp => ?_, fun g q hg hq => ?_⟩
  · rw [k1] at hx; cases hx; cases hp
  · cases (wvc_k6 o).symm.trans hg; cases hq

/-- Existence of a run of `setTCB 6 1` from the unlinked heap: the two writes give the heap of `lB o`, then the current thread switches to VCPU `6`. -/
theorem svt_exA (o : Notification) (ho : o.ntfnSc = none) :
    ∃ x ∈ ((performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) (cSv none o)).1, Pn o x.2 := by
  have k1 : (cSv none o).kheap 1 = some (.tcb tLo) := by
    show (wvcS o).kheap 1 = _
    simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
  have k6 : (updKScD (cSv none o) 1 (.tcb tLk)).kheap 6 = some (.archObj (.vcpu wvcV)) := by
    show Function.update (cSv none o).kheap 1 (some (.tcb tLk)) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]; exact wvc_k6 o
  have pn : Pn o (updKScD (updKScD (cSv none o) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))) :=
    ⟨PasRefined.of_noEdgeHeap (lB_ref o ho) (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, (lB_k o).2.1, vLk, (lB_k o).2.2, rfl⟩
  obtain ⟨z, hz, q⟩ := ex_sw (v := some 6) (c := none) pn rfl (Or.inr rfl) (Or.inl rfl)
  have a : ∃ u ∈ ((associateVcpuTcb 6 1 : SMonad DetExt Unit) (cSv none o)).1, Pn o u.2 := by
    unfold associateVcpuTcb
    refine svt_step (a := none) (s1 := (cSv none o)) ?_ ?_
    · unfold archThreadGet
      exact ⟨(tLo, (cSv none o)), by rw [getTcb_oneAD k1]; rfl, rfl⟩
    dsimp only
    refine svt_step (a := wvcV) (s1 := (cSv none o)) (by rw [getK_eq (show (cSv none o).kheap 6 = some (.archObj (.vcpu wvcV)) from wvc_k6 o)]; rfl) ?_
    rw [show wvcV.vcpuTcb = none from rfl]
    dsimp only
    refine svt_step (a := ()) (s1 := updKScD (cSv none o) 1 (.tcb tLk)) ?_ ?_
    · unfold archThreadSet
      exact ⟨(tLo, (cSv none o)), by rw [getTcb_oneAD k1]; rfl, by
        show _ ∈ (setObject 1 (.tcb tLk) (cSv none o)).1
        rw [setObject_eqScD (o' := .tcb tLk) k1 rfl]; rfl⟩
    refine svt_step (a := ()) (s1 := updKScD (updKScD (cSv none o) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))) ?_ ?_
    · unfold setVcpu
      show _ ∈ (setObject 6 (.archObj (.vcpu vLk)) (updKScD (cSv none o) 1 (.tcb tLk))).1
      rw [setObject_eqScD (o' := .archObj (.vcpu vLk)) k6 rfl]; rfl
    refine svt_step (a := 1) (s1 := updKScD (updKScD (cSv none o) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))) rfl ?_
    unfold NonDet.when
    rw [if_pos rfl]
    exact ⟨z, hz, q⟩
  obtain ⟨u, hu, p⟩ := a
  unfold performVcpuInvocation
  exact svt_step (a := u.1) (s1 := u.2) hu ⟨([], u.2), rfl, p⟩

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

/-- `dissociateVcpuTcb`, linked VCPU that is not current. -/
theorem svtDissocIdle_witness : GW lB (dissociateVcpuTcb 6 1 : SMonad DetExt Unit) o o' := by
  have run : ∀ p : Notification, p.ntfnSc = none → ∃ x ∈ ((dissociateVcpuTcb 6 1 : SMonad DetExt Unit) (lB p)).1,
      PasRefined wAagS x.2 ∧ x.2.kheap 3 = some (.notification p) := fun p hp => by
    have hc : (lB p).archState.armCurrentVcpu = none := rfl
    have n : ¬ ∃ a, (lB p).archState.armCurrentVcpu = some (6, a) := fun ⟨_, h⟩ => by rw [hc] at h; cases h
    obtain ⟨x, hx, q⟩ := svt_ex (o := p) (s := lB p) rfl ⟨lB p, by unfold NonDet.when; rw [if_neg n]; rfl, rfl, lB_ref p hp⟩
    exact ⟨x, hx, q.1, q.2.1⟩
  exact gw_packR (R := fun p s => PasRefined wAagS s ∧ s.kheap 3 = some (.notification p)) (fun _ _ h => h) hne (svt_pair o o' hne)
    (lB_ref o ho) (lB_ref o' ho') (run o ho) (run o' ho') (svt_rr none) ⟨svt_di o rfl, rfl⟩ ⟨svt_di o' rfl, rfl⟩

/-- `dissociateVcpuTcb`, linked VCPU that is current and active (`vcpuInvalidateActive` runs). -/
theorem svtDissocActive_witness : GW lA (dissociateVcpuTcb 6 1 : SMonad DetExt Unit) o o' := by
  have run : ∀ p : Notification, p.ntfnSc = none → ∃ x ∈ ((dissociateVcpuTcb 6 1 : SMonad DetExt Unit) (lA p)).1,
      PasRefined wAagS x.2 ∧ x.2.kheap 3 = some (.notification p) := fun p hp => by
    have y : ∃ a, (lA p).archState.armCurrentVcpu = some (6, a) := ⟨true, rfl⟩
    obtain ⟨z, hz, q⟩ := ex_inval (lA_pn p hp) rfl
    have k : z.2.kheap = (lA p).kheap :=
      inval_kp (P := fun σ => σ.kheap = (lA p).kheap) (fun _ _ h => h) (fun _ _ h => h) (lA p) rfl z hz
    obtain ⟨x, hx, r⟩ := svt_ex (o := p) (s := lA p) rfl ⟨z.2, by unfold NonDet.when; rw [if_pos y]; exact hz, k, q.1⟩
    exact ⟨x, hx, r.1, r.2.1⟩
  exact gw_packR (R := fun p s => PasRefined wAagS s ∧ s.kheap 3 = some (.notification p)) (fun _ _ h => h) hne (lA_pair o o' hne)
    (lA_ref o ho) (lA_ref o' ho') (run o ho) (run o' ho') (svt_rr (some (6, true))) ⟨svt_di o rfl, rfl⟩ ⟨svt_di o' rfl, rfl⟩

/-- `setTCB`: associate the unlinked VCPU `6` with the current thread `1`; `vcpuSwitch (some 6)` restores it. -/
theorem svtAssoc_witness : GW (cSv none) (performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) o o' :=
  have ref : ∀ p : Notification, p.ntfnSc = none → PasRefined wAagS (cSv none p) := fun p hp =>
    PasRefined.of_noEdgeHeap (wvc_refined p hp) (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl
  gw_pack hne (cSv_pair none o o' hne) (ref o ho) (ref o' ho') (svt_exA o ho) (svt_exA o' ho')
    (performVcpuSetTcb_rr (st := svtSt) (n := 2) (c := none) wAagS ExL.lo 6 1 (by omega) wvc_read svt_read1 (fun _ _ h => by cases h))
    (svt_pre o) (svt_pre o')

end

end Fl4ProofsA64.P4
