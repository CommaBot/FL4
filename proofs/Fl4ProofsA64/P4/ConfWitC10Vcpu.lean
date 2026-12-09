/-
P4 (DESIGN.md §9), confidentiality **C10-W1, `ConfWitC10Vcpu`** (Neon C9 P2-2, P2-3):
* re-association: `setTCB 6 1` on a heap where TCB `1` and VCPU `6` are already linked (`c10w_B`, two list registers), with no current VCPU and with `6` current and active.
  The thread's old link makes `associateVcpuTcb` run `dissociateVcpuTcb 6 1` first (with `vcpuInvalidateActive` in the active case), then link again and `vcpuSwitch`.
  That `dissociate` clears `6.vcpuTcb`, so the second `dissociate` of `associateVcpuTcb` (the VCPU's old thread) does not run here; its `v4b_Pre` clause holds non-vacuously at entry.
* `performSmcInvocation_rr` instantiated on `hSvh o`. **[P] `SmcOne`** at both entry states is a premise (`doSMC_mopVal` is opaque).
The runs differ only in the hidden notification `3`.
-/
import Fl4ProofsA64.P4.ConfWitVcpuSetTcb
import Fl4ProofsA64.P4.ConfHandleInvC8
import Fl4ProofsA64.P4.ConfArchSmc

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- `lB o`'s heap with two list registers and current VCPU `c`. -/
def c10w_B (c : Option (ObjRef × Bool)) (o : Notification) : State DetExt := updK (updK (cSv c o) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))

theorem c10w_ref (c : Option (ObjRef × Bool)) (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (c10w_B c o) :=
  PasRefined.of_noEdgeHeap (lB_ref o ho) (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl

theorem c10w_pair (c : Option (ObjRef × Bool)) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (c10w_B c o) (c10w_B c o') ∧ AffectsEquiv wAagS ExL.lo (c10w_B c o) (c10w_B c o') ∧ c10w_B c o ≠ c10w_B c o' := by
  have P := cSv_pair c o o' hne
  have g : ∀ p : Notification, (updK (cSv c p) 1 (.tcb tLk)).kheap 6 = some (.archObj (.vcpu wvcV)) := fun p => by
    show Function.update (cSv c p).kheap 1 (some (.tcb tLk)) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]; exact wvc_k6 p
  have R := P.1.write_same 1 (NonArch.tcb tLk)
  have A := P.2.1.write_same 1 (NonArch.tcb tLk)
  refine ⟨{ R with states := fun d hd => StatesEquivFor.write_same_vcpu (R.states d hd) vLk (g o) (g o') },
    fun h => StatesEquivFor.write_same_vcpu (A h) vLk (g o) (g o'), fun h => hne ?_⟩
  have e := (lB_k o).2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (lB_k o').2.1)
  cases e; rfl

/-- Existence of a re-associating run: `dissociate` the old link, link again, switch to VCPU `6`. -/
theorem c10w_ex (c : Option (ObjRef × Bool)) (hc : c = none ∨ c = some (6, true)) (o : Notification) (ho : o.ntfnSc = none) :
    ∃ x ∈ ((performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) (c10w_B c o)).1, Pn o x.2 := by
  have k1 : (c10w_B c o).kheap 1 = some (.tcb tLk) := (lB_k o).1
  have br : ∃ u : State DetExt, ((), u) ∈ ((NonDet.when (∃ a, (c10w_B c o).archState.armCurrentVcpu = some (6, a)) vcpuInvalidateActive :
      SMonad DetExt Unit) (c10w_B c o)).1 ∧ u.kheap = (c10w_B c o).kheap ∧ PasRefined wAagS u := by
    have e : (c10w_B c o).archState.armCurrentVcpu = c := rfl
    rcases hc with rfl | rfl
    · have n : ¬ ∃ a, (c10w_B none o).archState.armCurrentVcpu = some (6, a) := fun ⟨_, h⟩ => by rw [e] at h; cases h
      exact ⟨_, by unfold NonDet.when; rw [if_neg n]; rfl, rfl, c10w_ref _ o ho⟩
    · have y : ∃ a, (c10w_B (some (6, true)) o).archState.armCurrentVcpu = some (6, a) := ⟨true, rfl⟩
      have pn : Pn o (c10w_B (some (6, true)) o) := ⟨c10w_ref _ o ho, (lB_k o).2.1, vLk, (lB_k o).2.2, rfl⟩
      obtain ⟨z, hz, q⟩ := ex_inval pn rfl
      exact ⟨z.2, by unfold NonDet.when; rw [if_pos y]; exact hz,
        inval_kp (P := fun σ => σ.kheap = (c10w_B (some (6, true)) o).kheap) (fun _ _ h => h) (fun _ _ h => h) _ rfl z hz, q.1⟩
  obtain ⟨d, hd, dp, d3, d6, t, d1, dt⟩ := svt_ex (o := o) (s := c10w_B c o) rfl br
  obtain ⟨_, _, _, _, _, de⟩ := v4b_dissoc_char hd
  have dc : d.2.curThread = 1 := by rw [de]; rfl
  have da : d.2.archState.armCurrentVcpu = none := by
    rw [de]
    show v4b_curAfter 6 c = none
    rcases hc with rfl | rfl
    · rfl
    · simp [v4b_curAfter]
  let t' : Tcb := { t with tcbArch := { t.tcbArch with tcbVcpu := some 6 } }
  let s1 := updKScD d.2 1 (.tcb t')
  let s2 := updKScD s1 6 (.archObj (.vcpu vLk))
  have v6 : s1.kheap 6 = some (.archObj (.vcpu svtV)) := by
    show Function.update d.2.kheap 1 (some (.tcb t')) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]; exact d6
  have m : ∀ a b : ObjRef, wAagS.objAbs a = wAagS.objAbs b → (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := fun a b h => h
  have p1 : PasRefined wAagS s1 := PasRefined.of_grow (old := .tcb t) dp d1
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨6, rfl, m _ _ (by rw [lo1, wvc_lo])⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have p2 : PasRefined wAagS s2 := PasRefined.of_grow (old := .archObj (.vcpu svtV)) p1 v6
    ⟨Or.inr (Or.inr ⟨1, rfl, m _ _ (by rw [wvc_lo, lo1])⟩), Or.inl rfl⟩
  have pn : Pn o s2 := by
    have w6 : s2.kheap 6 = some (.archObj (.vcpu vLk)) := by
      show Function.update s1.kheap 6 (some (.archObj (.vcpu vLk))) 6 = _
      rw [Function.update_self]
    refine ⟨p2, ?_, vLk, w6, rfl⟩
    show Function.update (Function.update d.2.kheap 1 (some (.tcb t'))) 6 (some (.archObj (.vcpu vLk))) 3 = _
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 6), Function.update_of_ne (by decide : (3 : ObjRef) ≠ 1)]; exact d3
  obtain ⟨z, hz, q⟩ := ex_sw (v := some 6) (c := none) (s := s2) pn da (Or.inr rfl) (Or.inl rfl)
  have a : ∃ u ∈ ((associateVcpuTcb 6 1 : SMonad DetExt Unit) (c10w_B c o)).1, Pn o u.2 := by
    unfold associateVcpuTcb
    refine svt_step (a := some 6) (s1 := c10w_B c o) ?_ ?_
    · unfold archThreadGet
      exact ⟨(tLk, c10w_B c o), by rw [getTcb_oneAD k1]; rfl, rfl⟩
    dsimp only
    refine svt_step (a := d.1) (s1 := d.2) hd ?_
    refine svt_step (a := svtV) (s1 := d.2) (by rw [getK_eq d6]; rfl) ?_
    rw [show svtV.vcpuTcb = none from rfl]
    dsimp only
    refine svt_step (a := ()) (s1 := s1) ?_ ?_
    · unfold archThreadSet
      exact ⟨(t, d.2), by rw [getTcb_oneAD d1]; rfl, by
        show _ ∈ (setObject 1 (.tcb t') d.2).1
        rw [setObject_eqScD (o' := .tcb t') d1 rfl]; rfl⟩
    refine svt_step (a := ()) (s1 := s2) ?_ ?_
    · unfold setVcpu
      show _ ∈ (setObject 6 (.archObj (.vcpu vLk)) s1).1
      rw [setObject_eqScD (o' := .archObj (.vcpu vLk)) v6 rfl]; rfl
    refine svt_step (a := 1) (s1 := s2) ?_ ?_
    · show (1, s2) ∈ ({(s2.curThread, s2)} : Set (ObjRef × State DetExt))
      rw [show s2.curThread = 1 from dc]; rfl
    unfold NonDet.when
    rw [if_pos rfl]
    exact ⟨z, hz, q⟩
  obtain ⟨u, hu, p⟩ := a
  unfold performVcpuInvocation
  exact svt_step (a := u.1) (s1 := u.2) hu ⟨([], u.2), rfl, p⟩

/-- Both old-link clauses of `v4b_Pre` are about real links here (`1 ↔ 6`). -/
theorem c10w_pre (c : Option (ObjRef × Bool)) (hc : c = none ∨ c = some (6, true)) (o : Notification) :
    v4b_Pre wAagS svtSt 2 c 6 1 (c10w_B c o) := by
  refine ⟨⟨rfl, rfl, rfl, fun w en h => ?_⟩, fun x p hx hp => ?_, fun g q hg hq => ?_⟩
  · rcases hc with rfl | rfl
    · cases h
    · cases h; exact ⟨vLk, (lB_k o).2.2⟩
  · cases (lB_k o).1.symm.trans hx; cases hp; exact wvc_read
  · cases (lB_k o).2.2.symm.trans hg; cases hq; exact svt_read1

theorem c10w_relink (c : Option (ObjRef × Bool)) (hc : c = none ∨ c = some (6, true)) {o o' : Notification} (ho : o.ntfnSc = none)
    (ho' : o'.ntfnSc = none) (hne : o ≠ o') : GW (c10w_B c) (performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) o o' :=
  gw_pack hne (c10w_pair c o o' hne) (c10w_ref c o ho) (c10w_ref c o' ho') (c10w_ex c hc o ho) (c10w_ex c hc o' ho')
    (performVcpuSetTcb_rr (st := svtSt) (n := 2) (c := c) wAagS ExL.lo 6 1 (by omega) wvc_read svt_read1
      (fun w en h => by rcases hc with rfl | rfl <;> cases h; exact wvc_read))
    (c10w_pre c hc o) (c10w_pre c hc o')

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

/-- Re-association with no current VCPU. -/
theorem c10w_relinkIdle_witness : GW (c10w_B none) (performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) o o' :=
  c10w_relink none (Or.inl rfl) ho ho' hne

/-- Re-association of the current active VCPU: `dissociate` runs `vcpuInvalidateActive`, then link and `vcpuSwitch`. -/
theorem c10w_relinkActive_witness : GW (c10w_B (some (6, true))) (performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) o o' :=
  c10w_relink _ (Or.inr rfl) ho ho' hne

/-- `performSmcInvocation_rr` on `hSvh o`, under **[P] `SmcOne`** at both entry states. -/
theorem c10w_smc_witness (smcR : EightTuple Word → EightTuple Word) (args : EightTuple Word)
    (h1 : SmcOne smcR args (hSvh o)) (h2 : SmcOne smcR args (hSvh o')) :
    GW hSvh (performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) o o' := by
  have run : ∀ p : Notification, p.ntfnSc = none → ∃ x ∈ ((performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) (hSvh p)).1,
      PasRefined wAagS x.2 ∧ x.2.kheap 3 = some (.notification p) := fun p hp => by
    obtain ⟨x0, hx0, -⟩ := (show Lv (Pn p) (doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) by lvt) _ (hSvh_pn p hp)
    obtain ⟨a, ea⟩ := doSMC_rest hx0
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, s1⟩ := x0
    dsimp only at ea
    refine ⟨([r0, r1, r2, r3, r4, r5, r6, r7], s1), ⟨_, hx0, Set.mem_singleton _⟩, ?_, ?_⟩
    · show PasRefined wAagS s1
      rw [ea]; exact PasRefined.of_frame (hSvh_ref p hp) rfl rfl rfl rfl
    · show s1.kheap 3 = _
      rw [ea]; exact wvc_k3 p
  exact gw_packR (R := fun p s => PasRefined wAagS s ∧ s.kheap 3 = some (.notification p)) (Q := SmcOne smcR args) (fun _ _ h => h) hne
    (hS_pair o o' hne) (hSvh_ref o ho) (hSvh_ref o' ho') (run o ho) (run o' ho')
    (fun _ _ hR hA hs ht _ hx _ hy => performSmcInvocation_rr wAagS ExL.lo args hR hA (fun a ha b hb => (hs a ha).trans (ht b hb).symm) hx hy) h1 h2

end

end Fl4ProofsA64.P4
