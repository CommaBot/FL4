/-
P4 (DESIGN.md §9), x86_64 confidentiality **W13 S3: the unknown-syscall entry at the root-thread pair** (`ConfEntryUnknownX`, over `ConfEntryVmFaultX`; prefix `cewk_`).

`handle_syscall` at a number below `SYSCALL_MIN` is `fl4CallKernel true (.unknownSyscall m)` after the `FaultIP` write on the current thread (`EvOut true`). The write is an `asUser` on the
root TCB (not the idle thread), so it is the same TCB update in both worlds (`cewk_fip_out`); the worlds stay `R`-related and the entry invariant holds (`cewk_fip_pair`). The event stage is
`updateTimeStamp; checkBudgetRestart; handleFault root (.unknownSyscallException m)`: the handler `Null`, the outcome `cewu_post` whatever `m` (`cewu_hf`), so the two runs may carry different
reported numbers `m` (`cewk_event_pair`, over `cewv_body2`).
* **`witPair_unknown_closed_x`**: two different Rust stores, both runs of `handle_syscall (-100)` return `ok`, each ends at an `EvOut true` outcome, and every pair of outputs is
  `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (after the `FaultIP` write and the clock read the root budget is sufficient; `timeOracle` is
`opaque`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryVmFaultX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The user context after the `FaultIP` write. -/
def cewk_fipUc (uc : UserContext) : UserContext :=
  ⟨uc.userFpuState, Function.update uc.userRegs faultRegister (uc.userRegs nextInstructionRegister - 2)⟩

theorem cewk_fip_uc {uc uc' : UserContext} {a : Unit}
    (h : (a, uc') ∈ ((NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister (n - 2)) : UserMonad Unit) uc).1) :
    uc' = cewk_fipUc uc := by
  obtain ⟨y, hy, h⟩ := h
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2

/-- The state after the `FaultIP` write at a TCB. -/
theorem cewk_fip_out {s : State Z} {ct : ObjRef} {T : Tcb} (hk : s.kheap ct = some (.tcb T)) :
    ∀ w ∈ (fl4SyscallFaultIP ct s).1, w.2 = ({s with kheap := Function.update s.kheap ct (some (.tcb
      { T with tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet T.tcbArch)) T.tcbArch }))} : State Z) := by
  intro w hw
  unfold fl4SyscallFaultIP at hw
  obtain ⟨uc', hu, e⟩ := cewv_asUser hk _ w hw
  rw [e, cewk_fip_uc hu]

/-- A change of the current thread's register file keeps the entry invariant. -/
theorem cewk_E_upd {s : State Z} (hE : cewu_E s) {T : Tcb} (hk : s.kheap s.curThread = some (.tcb T)) (A : ArchTcb) :
    cewu_E {s with kheap := Function.update s.kheap s.curThread (some (.tcb { T with tcbArch := A }))} := by
  obtain ⟨a1, a2, a3, a4, tc, hk2, hy, hs⟩ := hE.K
  have eT : tc = T := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))
  subst eT
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  have hfh : tc.tcbFaultHandler = .nullCap := by
    obtain ⟨t2, hk3, h3⟩ := hE.root
    have h4 : s.kheap rT.bv = some (.tcb tc) := by rw [← hE.cur]; exact hk
    have := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans h4))
    rw [← this]; exact h3
  refine ⟨⟨a1, a2, a3, ?_, { tc with tcbArch := A }, ?_, hy, hs⟩, hE.dt, hE.rqs, hE.idle, hE.cur, ?_, ?_, hE.ne, ?_⟩
  · intro q tc' hq
    by_cases e : q = s.curThread
    · have hq' : Function.update s.kheap s.curThread (some (.tcb { tc with tcbArch := A })) q = some (.tcb tc') := hq
      rw [e, Function.update_self] at hq'
      have := KernelObject.tcb.inj (Option.some.inj hq')
      rw [← this]
      exact a4 s.curThread tc hk
    · have hq' : Function.update s.kheap s.curThread (some (.tcb { tc with tcbArch := A })) q = some (.tcb tc') := hq
      rw [Function.update_of_ne e] at hq'
      exact a4 q tc' hq'
  · show Function.update _ _ _ _ = _
    exact Function.update_self ..
  · obtain ⟨itc, hit, i1, i2, i3, i4⟩ := hE.itcb
    refine ⟨itc, ?_, i1, i2, i3, i4⟩
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne (Ne.symm hne)]; exact hit
  · obtain ⟨sc, n, hsc⟩ := hE.csc
    refine ⟨sc, n, ?_⟩
    have hn : s.curSc ≠ s.curThread := fun e => by rw [e, hk] at hsc; cases hsc
    show Function.update _ _ _ s.curSc = _
    rw [Function.update_of_ne hn]; exact hsc
  · refine ⟨{ tc with tcbArch := A }, ?_, hfh⟩
    show Function.update _ _ _ _ = _
    rw [hE.cur]
    have := hE.cur
    rw [← this]
    exact Function.update_self ..

theorem cewk_upd_R {s t : State Z} (h : cewx2_R s t) (hp : s.curThread ≠ idT.bv) (T : Tcb) :
    cewx2_R {s with kheap := Function.update s.kheap s.curThread (some (.tcb T))}
      {t with kheap := Function.update t.kheap t.curThread (some (.tcb T))} := by
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨a, r, ?_⟩
  show ({cewx2_Ψ a r s with kheap := Function.update (cewx2_Ψ a r s).kheap s.curThread (some (.tcb T))} : State Z) =
    cewx2_Ψ a r {s with kheap := Function.update s.kheap s.curThread (some (.tcb T))}
  unfold cewx2_Ψ
  simp only [cewu_arch_upd_ne hp]

/-- The `FaultIP` write keeps the worlds `R`-related and the entry invariant. -/
theorem cewk_fip_pair {s t : State Z} (hR : cewx2_R s t) (hE : cewu_E s) :
    ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∀ w' ∈ (fl4SyscallFaultIP t.curThread t).1, cewx2_R w.2 w'.2 ∧ cewu_E w.2 := by
  intro w hw w' hw'
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  obtain ⟨T, hk, hc3⟩ := hE.root
  have hk' : s.kheap s.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have hR0 := hR
  obtain ⟨a, r, rfl⟩ := hR0
  have hkt : (cewx2_Ψ a r s).kheap (cewx2_Ψ a r s).curThread = some (.tcb T) := by
    have := cewu_kh_ne hR hne
    exact this.trans hk'
  rw [cewk_fip_out hk' w hw, cewk_fip_out hkt w' hw']
  exact ⟨cewk_upd_R hR hne _, cewk_E_upd hE hk' _⟩

theorem cewk_hH (f f' : Fault) (s t : State Z) (hR : cewx2_R s t) (hE : cewu_E s) :
    ∀ x ∈ ((handleFault s.curThread f : SMonad Z Unit) s).1, ∀ y ∈ ((handleFault t.curThread f' : SMonad Z Unit) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  have hne : s.curThread ≠ idT.bv := by rw [hE.cur]; decide
  obtain ⟨T, hk, hc3⟩ := hE.root
  have hk' : s.kheap s.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have hR0 := hR
  obtain ⟨a, r, rfl⟩ := hR0
  have hkt : (cewx2_Ψ a r s).kheap (cewx2_Ψ a r s).curThread = some (.tcb T) := by
    have := cewu_kh_ne hR hne
    exact this.trans hk'
  have hx' := Set.mem_singleton_iff.1 ((cewu_hf hk' hc3 hE.K.1 f x).1 hx)
  have hy' := Set.mem_singleton_iff.1 ((cewu_hf hkt hc3 hE.K.1 f' y).1 hy)
  rw [hx', hy']
  exact ⟨cewu_post_R hR hne T, cewu_B_post hE hk'⟩

theorem cewk_event_pair (hnd : numDomains = 1) (m m' : Nat) (s t : State Z) (hR : cewx2_R s t) (hP : cewu_P s) :
    ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true (.unknownSyscall m)) (fun _ => withoutPreemption preemptionPath)) s).1,
    ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true (.unknownSyscall m')) (fun _ => withoutPreemption preemptionPath)) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := cewx4_run_mem (m := (updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread =>
          handleFault thread (.unknownSyscallException (BitVec.ofNat 64 m))) : SMonad Z Unit)) hx
  obtain ⟨z', hz', rfl⟩ := cewx4_run_mem (m := (updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
        NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread =>
          handleFault thread (.unknownSyscallException (BitVec.ofNat 64 m'))) : SMonad Z Unit)) hy
  exact cewv_body2 hnd (H := fun thread => handleFault thread (.unknownSyscallException (BitVec.ofNat 64 m)))
    (H' := fun thread => handleFault thread (.unknownSyscallException (BitVec.ofNat 64 m')))
    (cewk_hH _ _) hR hP z hz z' hz'

end

/-- **FL4's fourth closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for x86_64** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_syscall (-100)` (below `SYSCALL_MIN`: an unknown syscall) and both return `ok`; each ends at a spec outcome of the `FaultIP` write and
`fl4CallKernel true (.unknownSyscall m)` (`EvOut true`), and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_unknown_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState (-100)#i64 = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState (-100)#i64 = ok r₂ ∧
      KEvSpec (.sysU (-100)#i64) true ev₁ ∧ KEvSpec (.sysU (-100)#i64) true ev₂ ∧
      EvOut true ev₁ JBootQ.σ1 σ₁' ∧ EvOut true ev₂ σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨⟨r₁, ev₁, σ₁', hr₁, hk₁, ho₁, hj₁⟩, ⟨r₂, ev₂, σ₂', hr₂, hk₂, ho₂, hj₂⟩, hne, -⟩ := w1_two_runs_unk O hFpu hFW hCfg
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨m₁, rfl⟩ : ∃ m, ev₁ = .unknownSyscall m := by cases hk₁; exact ⟨_, rfl⟩
  obtain ⟨m₂, rfl⟩ : ∃ m, ev₂ = .unknownSyscall m := by cases hk₂; exact ⟨_, rfl⟩
  obtain ⟨w, hw, ho₁'⟩ := ho₁
  obtain ⟨w', hw', ho₂'⟩ := ho₂
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  obtain ⟨hR, hA⟩ := cewv_pair_conf2 hnd (cewk_event_pair hnd m₁ m₂) hRw ⟨hEw, hSuf w hw⟩ xExt ((), σ₁') ho₁' ((), σ₂') ho₂'
  exact ⟨r₁, r₂, _, _, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ⟨w, hw, ho₁'⟩, ⟨w', hw', ho₂'⟩, hj₁, hj₂, hR, hA, hne⟩

end

end Fl4Proofs.P4
