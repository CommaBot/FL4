/-
P3 (line mmuAD, gen 42b81, item 4 step 3): **FL4's `syscall::finish` at `VmEptState`, against the extended exit
`fl4KernelExitVF`** (`fl4AwakenVF`, `schedule`, `activateThreadV`, the current thread's `vmCheckF`).

* Spec: `actRestSV` (`activateThreadV`'s state dispatch after the yield completion: XTopJointSchedR's `actRest` with
  seL4's `RunningVM` case, nothing to do), `activateThreadV_eqY` (`activateThreadV` = the yield completion, then
  `actRestSV` of the current thread).
* **`VmEptState.actRestV`**: FL4's state dispatch at `VmEptState`: a `Restart` current thread gets its fault IP as its
  next IP (`JAtZB.regWrJ`) and runs (`JAtZB.runJ`), both native steps (`NatFoot`, `VmEptState.ofNat`); a `Running`,
  `RunningVM` or idle one is left alone (FL4 tests `TS_RESTART` only).
* **`VmEptState.activateV`**: FL4's `activate_thread` from `CurRunW` (what `VmEptState.scheduleVF` gives): the yield
  completion by `JAtZB.completeYieldJDN` (native step), then `VmEptState.actRestV`. Unlike the native
  `JAtZ.activateJV`, no `RunningVM` exclusion: `activateThreadV` has the case.
* **`VmEptState.finishVF`**: `VmEptState.scheduleVF`, `VmEptState.activateV`, P3/VmCheck's `VmEptState.checkCur`; the
  end state an outcome of `fl4KernelExitVF on rc σ`, `VmEptState` there.

Premises: `VmEptState.scheduleVF`'s (its hypotheses, with the native `KFinAtR8` records `ArchRefines`, `ArchSwF`,
`ArchNdF`, `FpuOwnOK σ`, `IdleVt σ` [J] at the finish state, and the full domain-time disjunction), `VmEptState.checkCur`'s ([P]
`ZvVirtAgree`, `P0.ArchTotal`) and the platform's `ticks_to_us` / `getMaxTicksToUs` [P] (`hmax`, `htu`, as the native
`jat_finishJ`). Gen 42b83 routes the finish through the FPU-aware schedule. No new named premise.
-/
import Fl4Proofs.P3.VmSchedule
import Fl4Proofs.P3.VmCheck
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section Spec
open Fl4Spec

/-- `activateThreadV`'s state dispatch after the yield completion (module docstring). -/
def actRestSV (t : ObjRef) : SMonad Unit Unit := do
  let state ← getThreadState t
  match state with
  | .running => return ()
  | .runningVM => return ()
  | .restart => do
      let pc ← asUser t getRestartPC
      asUser t <| setNextPC pc
      setThreadState t .running
  | .idleThreadState => archActivateIdleThread t
  | _ => NonDet.fail

theorem activateThreadV_eqY {σ : State Unit} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) :
    activateThreadV (Z := Unit) σ =
      ((NonDet.when (x.tcbYieldTo ≠ none) (completeYieldTo σ.curThread) : SMonad Unit Unit) >>= fun _ =>
        actRestSV σ.curThread) σ := by
  unfold activateThreadV
  show (NonDet.gets _ >>= _) σ = _
  rw [Notif.nd_bind_one (show NonDet.gets (fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) from rfl)]
  rw [Notif.nd_bind_one (Endp.getTcbObjRef_eq _ hk)]
  rfl

end Spec

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **`activate_thread`'s state dispatch at `VmEptState`** (module docstring). -/
theorem VmEptState.actRestV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {ct : U64}
    (hct : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hcr : CurRunW σ) :
    (do
      let st0 ← obj.Tcb.state st ct s
      if st0 = sched.TS_RESTART then
        let pc ← obj.Tcb.reg st ct s layout.reg.FAULT_IP
        let s2 ← obj.Tcb.set_reg st ct s layout.reg.NEXT_IP pc
        let s3 ← sched.set_thread_state st s2 ct sched.TS_RUNNING
        ok (s3, a)
      else ok (s, a)) ⦃ r => ∃ σ', actRestSV ct.bv σ = ({((), σ')}, False) ∧
        ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
          VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, hTR⟩ := hI.1.tcb ct hct
  have hst : (L.mem s (tStA ct)).val = tsCode x.tcbState := hTR.st
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rw [hcur]; exact hk
  have hxs := hI.1.toE.at_tcb hct hk
  have hrun : x.tcbState = .running ∨ x.tcbState = .restart ∨ x.tcbState = .idleThreadState ∨
      x.tcbState = .runningVM := by
    rcases hcr with h | h
    · have h1 := h x hk'
      revert h1
      generalize x.tcbState = ts
      cases ts <;> simp [Fl4Spec.runnable]
    · obtain ⟨xi, hki, -, hsi, -⟩ := B.act.2
      rw [← h, hk'] at hki; cases hki; exact Or.inr (Or.inr (Or.inl hsi))
  step with Notif.obj.Tcb.state.spec as ⟨v, hv⟩
  subst hv
  by_cases hrs : x.tcbState = .restart
  · have hv2 : L.mem s (tStA ct) = sched.TS_RESTART :=
      UScalar.eq_of_val_eq (by rw [hst, hrs]; unfold sched.TS_RESTART; rfl)
    rw [if_pos hv2]
    step with Endp.obj.Tcb.reg.spec as ⟨pc, hpc⟩
    step with Endp.obj.Tcb.set_reg.spec as ⟨s2, hs2⟩
    subst hs2
    have hX2 := reg_wr_irel B.ip hI hct hk Fl4Spec.Register.nextIP (by decide) pc
    rw [regIdx_nextIP] at hX2
    obtain ⟨V2, B2, F2⟩ := B.regWrJ hct hk Fl4Spec.Register.nextIP pc (by rw [regIdx_nextIP]; exact hX2)
    rw [regIdx_nextIP] at B2 F2
    have J2 := J.ofNat B2 F2
    have hk2 : (updK σ ct.bv (.tcb (setReg x Fl4Spec.Register.nextIP pc.bv))).kheap ct.bv =
        some (.tcb (setReg x Fl4Spec.Register.nextIP pc.bv)) := by simp [updK]
    refine WP.spec_bind (B2.runJ hct hk2 hrs) ?_
    rintro s3 ⟨Lst3, B3, F3⟩
    refine (WP.spec_ok _).2 ⟨stsAct (updK (updK σ ct.bv (.tcb (setReg x Fl4Spec.Register.nextIP pc.bv))) ct.bv
      (.tcb { setReg x Fl4Spec.Register.nextIP pc.bv with tcbState := .running })) ct.bv, ?_, V2, Ac, Lst3, ?_⟩
    swap
    · have J3 := J2.ofNat (V' := V2) B3 F3
      (first | exact ⟨⟨(J3).1.1, (J3).1.2⟩, (J3).2⟩ | exact ⟨(J3).1.1, (J3).1.2, (J3).2⟩)
    have hreg : x.tcbArch.tcbContext.userRegs .faultIP = pc.bv := by
      rw [← hxs.regs .faultIP, regIdx_faultIP, hpc]
    unfold actRestSV
    rw [Notif.nd_bind_one (getThreadState_eq hk), hrs]
    show (Fl4Spec.asUser ct.bv (Fl4Spec.getRegister .faultIP) >>= fun pc =>
      Fl4Spec.asUser ct.bv (Fl4Spec.setRegister .nextIP pc) >>= fun _ =>
      Fl4Spec.setThreadState ct.bv .running) σ = _
    rw [Notif.nd_bind_one (asUser_getRegister_eq hk .faultIP), hreg,
      Notif.nd_bind_one (asUser_setRegister_eq .nextIP pc.bv hk), setThreadState_eq' hk2]
  · have hv2 : L.mem s (tStA ct) ≠ sched.TS_RESTART := fun e =>
      hrs (Vs.tsCode_two (by rw [← hst, e]; unfold sched.TS_RESTART; rfl))
    rw [if_neg hv2]
    refine (WP.spec_ok _).2 ⟨σ, ?_, Z.vs, Ac, Lst, ?_⟩
    swap
    · (first | exact ⟨⟨(J).1.1, (J).1.2⟩, (J).2⟩ | exact ⟨(J).1.1, (J).1.2, (J).2⟩)
    unfold actRestSV
    rw [Notif.nd_bind_one (getThreadState_eq hk)]
    rcases hrun with e | e | e | e
    · rw [e]; rfl
    · exact absurd e hrs
    · rw [e]; rfl
    · rw [e]; rfl

set_option maxHeartbeats 4000000 in
/-- **FL4's `activate_thread` at `VmEptState` refines `activateThreadV`** (module docstring). -/
theorem VmEptState.activateV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) (hcr : CurRunW σ) :
    sched.activate_thread st arI s a ⦃ r => ∃ σ', Fl4Spec.activateThreadV (Z := Unit) σ = ({((), σ')}, False) ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  unfold sched.activate_thread
  step with Sched.sched.cur_thread.spec' as ⟨ct, ect⟩
  have hct : sched.cur_thread st s = ok ct := by rw [ect]; exact cur_thread_eq s
  obtain ⟨hcur, -⟩ := B.curEq hct
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  obtain ⟨xc, hkc, eyt⟩ := B.yld.tcb ct hctT
  have hkc' : σ.kheap σ.curThread = some (.tcb xc) := by rw [hcur]; exact hkc
  have hspec := activateThreadV_eqY hkc'
  rw [hcur] at hspec
  step with P1.obj.Tcb.yield_to.spec as ⟨i, hi⟩
  subst hi
  refine WP.spec_bind (Pₘ := fun r : S × A => ∃ σ1,
      (Fl4Spec.NonDet.when (xc.tcbYieldTo ≠ none) (Fl4Spec.completeYieldTo ct.bv) : Fl4Spec.SMonad Unit Unit) σ =
        ({((), σ1)}, False) ∧ σ1.curThread = ct.bv ∧ CurRunW σ1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.1 r.2 σ1) ?_ ?_
  · by_cases h0 : L.mem s (P1.yieldA ct) = 0#u64
    · have hb : (L.mem s (P1.yieldA ct) != 0#u64) = false := by simp [h0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hxn : xc.tcbYieldTo = none := by rw [eyt, h0, Notif.optRef_zero]
      refine ⟨σ, ?_, hcur, hcr, Z.vs, Ac, Lst, J⟩
      rw [nd_when_false_y (by rw [hxn]; simp)]; rfl
    · have hb : (L.mem s (P1.yieldA ct) != 0#u64) = true := by simp [h0]
      simp only [hb, ↓reduceIte]
      have hyt : xc.tcbYieldTo = some (L.mem s (P1.yieldA ct)).bv := by rw [eyt, Notif.optRef_ne h0]
      obtain ⟨-, y, n, hky, -⟩ := B.yld.toSc ct hctT h0
      refine WP.spec_mono (B.completeYieldJDN hAT hmax htu hctT) ?_
      rintro ⟨s1, a1⟩ ⟨σ1, hcy, V1, Ac1, Lst1, B1, F1⟩
      obtain ⟨hsf, -, -⟩ := completeYieldTo_sframe hkc hyt hky hcy
      have hcur1 : σ1.curThread = ct.bv := hsf.cur.trans hcur
      obtain ⟨xc1, hkc1, hst1, -⟩ := hsf.tcb _ xc hkc
      refine ⟨σ1, ?_, hcur1, ?_, V1, Ac1, Lst1, J.ofNat B1 F1⟩
      · unfold Fl4Spec.NonDet.when
        rw [if_pos (by rw [hyt]; simp)]
        exact hcy
      · rcases hcr with h | h
        · refine Or.inl fun x hx => ?_
          rw [hcur1, hkc1] at hx; cases hx
          rw [hst1]; exact h xc hkc'
        · exact Or.inr (by rw [hsf.cur, hsf.idle]; exact h)
  rintro ⟨s1, a1⟩ ⟨σ1, hw1, hcur1, hcr1, V1, Ac1, Lst1, J1⟩
  rw [Notif.nd_bind_one hw1] at hspec
  refine WP.spec_mono (J1.actRestV hctT hcur1 hcr1) ?_
  rintro r ⟨σ', he, V2, Ac2, Lst2, J2⟩
  refine ⟨σ', hspec.trans he, V2, Ac2, Lst2, ?_⟩
  (first | exact ⟨⟨(J2).1.1, (J2).1.2⟩, (J2).2⟩ | exact ⟨(J2).1.1, (J2).1.2, (J2).2⟩)

set_option maxHeartbeats 4000000 in
/-- **FL4's `finish` at `VmEptState` against `fl4KernelExitVF`** (module docstring). -/
theorem VmEptState.finishVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) {on rc : Fl4Spec.ObjRef → Bool}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hO : VmOrc st on rc s σ) (hd : σ.domainTime ≠ 0 ∨ NdOK (L := L) s σ) (hnd : Fl4Spec.numDomains = 1)
    (hsni : SniHyp st arI Z.N Z.T Z.C Z.c) (hsend : SendHyp st arI Z.N Z.T Z.C Z.c) (hT : TimeAgree arI)
    (hRef : ArchRefines arI AR) (hAF : ArchSwF st arI Z.N Z.T Z.C Z.c) (hAN : ArchNdF st Z.N Z.T Z.C Z.c)
    (hFO : FpuOwnOK σ) (hIV : IdleVt σ)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.finish st arI s a ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelExitVF (Z := Unit) on rc σ).1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.1 r.2 σ' ⦄ := by
  unfold syscall.finish
  refine WP.spec_bind (J.scheduleVF hAT hVA hK hmb hO hd hnd hsni hsend hT hRef hAF hAN hFO hIV) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, σ2, h1, h2, ⟨V2, Ac2, Lst2, D2, J2⟩, -, hR⟩
  refine WP.spec_bind (J2.activateV hAT hmax (htu a1) hR) ?_
  rintro ⟨s3, a3⟩ ⟨σ3, h3, V3, Ac3, Lst3, J3⟩
  step with Sched.sched.cur_thread.spec' as ⟨ct, ect⟩
  have hct : sched.cur_thread st s3 = ok ct := by rw [ect]; exact cur_thread_eq s3
  refine WP.spec_mono (J3.checkCur hAT hVA hct) ?_
  rintro r ⟨σ4, Ac4, Lst4, h4, J4, -⟩
  refine ⟨σ4, ?_, V3, Ac4, Lst4, D2, ?_⟩
  swap
  · (first | exact ⟨⟨(J4).1.1, (J4).1.2⟩, (J4).2⟩ | exact ⟨(J4).1.1, (J4).1.2, (J4).2⟩)
  unfold Fl4Spec.fl4KernelExitVF
  exact nd_mem_bind h1 (nd_mem_bind (by rw [h2]; exact Set.mem_singleton _)
    (nd_mem_bind (by rw [h3]; exact Set.mem_singleton _)
      (nd_mem_bind (Set.mem_singleton _) (by rw [h4]; exact Set.mem_singleton _))))

end

end

end Fl4Proofs.P3
