/-
P4 (DESIGN.md §9), x86_64 confidentiality **W14 S3: the receiving system calls at the root-thread pair, the cap lookup** (`ConfEntryRecvPreX`, over
`ConfEntryUnknownX`; prefix `cewz_`).

The four receiving syscalls (`Recv`, `NBRecv`, `Wait`, `NBWait`) are `withoutPreemption (handleRecv bl cr)`. The root thread's capability space holds only
null, CNode, thread and scheduling-context caps, so the lookup of the cap named in the receive register never yields an endpoint or notification cap: every
outcome of the lookup is a fault (`cewz_NoEp`), `handleFault` at the root TCB (fault handler `Null`, `cewu_hf`) ends the thread `inactive` with `chooseNewThread`.
* `cewz_NoEp s`: no slot of `s` holds an endpoint or notification cap (a view of the heap; `σ1`, `σ1h` have it by `capAt1`, the `FaultIP` write and the clock/budget
  stages keep it).
* `cewz_hr`: every outcome of `handleRecv bl cr` at a state with the root as current thread, handler `Null` and `NoEp`, is `cewu_post`.
* `recv_run_of`: the Rust run of a receiving syscall at any `JReachU40` world (twin of `unk_run_of`): `KDispHypsKVU44` is vacuous at a receiving number; `w1h_hfl` is `hfl` at the hidden world.
* `cewz_event_pair`: the event stage in two runs (`NoEp` is carried along the clock and budget by `specBudget_true_shape`).
* **`witPair_{recv,nbRecv,wait,nbWait}_closed_x`**: two different Rust stores (`w1 ≠ w1h`) run `handle_syscall` at the number, both return `ok`, each ends at a spec outcome of
  `fl4KernelEntrySyscall true`, and every pair of outputs is `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (as `witPair_unknown_closed_x`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryUnknownX
import Fl4Proofs.P4.AcIpcXfer

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The caps that a receive can use. -/
def cewz_RecvCap (c : Cap) : Prop :=
  (∃ e b R, c = .endpointCap e b R) ∨ ∃ n b R, c = .notificationCap n b R

/-- **No slot holds an endpoint or notification cap.** -/
def cewz_NoEp (s : State Z) : Prop := ∀ p cref c, capOpt (s.kheap p) cref = some c → ¬ cewz_RecvCap c

/-- `getCap` reads the slot (the cap of the heap view `capOpt`). -/
theorem cewz_getCap {σ : State Z} {ptr : CslotPtr} {y : Cap × State Z} (h : y ∈ ((getCap ptr : SMonad Z Cap) σ).1) :
    capOpt (σ.kheap ptr.1) ptr.2 = some y.1 ∧ y.2 = σ := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have hw : wellFormedCnodeN sz cn := hy2.1
    have hy2' : y2 = ((), σ) := hy2.2
    subst hy2'
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have : y3 = (cn, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : cn cref with
    | none => simp [hc, NonDet.fail] at h3
    | some c =>
      simp [hc, NonDet.pure] at h3
      subst h3
      simp [capOpt, hk, hw, hc]
  | tcb t =>
    dsimp only at h1
    obtain ⟨y3, hy3, h3⟩ := bind_mem h1
    have : y3 = (tcbCnodeMap t, σ) := hy3
    subst this
    unfold NonDet.assertOpt at h3
    cases hc : tcbCnodeMap t cref with
    | none => simp [hc, NonDet.fail] at h3
    | some c =>
      simp [hc, NonDet.pure] at h3
      subst h3
      simp [capOpt, hk, hc]
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- A successful `lookupCap` returns the cap of a slot. -/
theorem cewz_lookupCap {σ : State Z} {t : ObjRef} {ref : CapRef} {c : Cap} {s' : State Z}
    (h : (Except.ok c, s') ∈ ((lookupCap t ref : LFMonad Z Cap) σ).1) : ∃ p cref, capOpt (σ.kheap p) cref = some c := by
  unfold lookupCap at h
  rcases bindE_mem h with ⟨p, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  swap
  · simp at h2
  have e1 : s1 = σ := (roLookupSlot (Z := Z) t ref).ro σ _ h1
  rw [e1] at h2
  obtain ⟨a, s2, ha, e2⟩ := liftE_mem h2
  obtain ⟨hc, -⟩ := cewz_getCap ha
  have ec : c = a := by
    have := (Prod.mk.inj e2).1
    simpa using this
  rw [ec]
  exact ⟨p.1.1, p.1.2, hc⟩

/-- `capFaultOnFailure (lookupCap …)` leaves the state alone and its caps are slot caps. -/
theorem cewz_cfof {σ : State Z} {t : ObjRef} {cp : CapRef} {c : ObjRef} {b : Bool} {r : Except Fault Cap} {s2 : State Z}
    (h : (r, s2) ∈ ((capFaultOnFailure c b (lookupCap t cp : LFMonad Z Cap) : FMonad Z Cap) σ).1) :
    s2 = σ ∧ ∀ v, r = Except.ok v → ∃ p cref, capOpt (σ.kheap p) cref = some v := by
  unfold capFaultOnFailure NonDetE.handleE at h
  obtain ⟨⟨r', s3⟩, k1, k2⟩ := bind_mem h
  have e3 : s3 = σ := (roLookupCap (Z := Z) t cp).ro σ _ k1
  cases r' with
  | ok v =>
    have k3 : (r, s2) = (Except.ok v, s3) := k2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k3
    refine ⟨e3, fun w hw => ?_⟩
    have hw' : v = w := by simpa using hw
    subst hw'
    rw [e3] at k1
    exact cewz_lookupCap k1
  | error e =>
    have k3 : (r, s2) = (Except.error (Fault.capFault c b e), s3) := throwE_mem k2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k3
    exact ⟨e3, fun w hw => by simp at hw⟩

/-- **Every outcome of `handleRecv` at the root with no endpoint or notification cap is `cewu_post`.** -/
theorem cewz_hr {s : State Z} {T : Tcb} (hk : s.kheap s.curThread = some (.tcb T)) (hc3 : T.tcbFaultHandler = .nullCap)
    (hact : s.schedulerAction = .resumeCurThread) (hN : cewz_NoEp s) (b cr : Bool) :
    ∀ z ∈ ((handleRecv b cr : SMonad Z Unit) s).1, z = ((), cewu_post T s) := by
  intro z hz
  unfold handleRecv at hz
  obtain ⟨y1, hy1, hz⟩ := hz
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨y2, hy2, hz⟩ := hz
  obtain ⟨y2', hy2', hy2⟩ := hy2
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨uc', hu, e3⟩ := cewv_asUser hk _ y2' hy2'
  have hu' : uc' = archTcbContextGet T.tcbArch := (Prod.mk.inj (Set.mem_singleton_iff.1 hu)).2
  have e4 : y2'.2 = s := by
    rw [e3, hu']
    have h1 : ({ T with tcbArch := archTcbContextSet (archTcbContextGet T.tcbArch) T.tcbArch } : Tcb) = T := rfl
    have h2 : Function.update s.kheap s.curThread (some (.tcb T)) = s.kheap := by
      rw [← hk]; exact Function.update_eq_self _ _
    rw [h1, h2]
  dsimp only at hz
  rw [e4] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rcases y with ⟨r, s1⟩
  have key : ∃ f, r = Except.error f ∧ s1 = s := by
    rcases bindE_mem hy with ⟨epCap, s2, h2, h3⟩ | ⟨e, s2, h2, e2⟩
    · obtain ⟨es2, hcap⟩ := cewz_cfof h2
      subst es2
      obtain ⟨p, cref, hc⟩ := hcap epCap rfl
      cases epCap with
      | endpointCap e b' R => exact absurd (Or.inl ⟨e, b', R, rfl⟩) (hN _ _ _ hc)
      | notificationCap n b' R => exact absurd (Or.inr ⟨n, b', R, rfl⟩) (hN _ _ _ hc)
      | _ =>
        dsimp only at h3
        have k := throwE_mem h3
        exact ⟨_, (Prod.mk.inj k).1, (Prod.mk.inj k).2⟩
    · obtain ⟨es2, -⟩ := cewz_cfof h2
      subst es2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      exact ⟨e, rfl, rfl⟩
  obtain ⟨f, rfl, rfl⟩ := key
  exact Set.mem_singleton_iff.1 ((cewu_hf hk hc3 hact f z).1 hz)

/-- `NoEp` moves along the lockstep relation (it differs in the idle TCB's register file only). -/
theorem cewz_noEp_R {s t : State Z} (h : cewx2_R s t) (hN : cewz_NoEp s) : cewz_NoEp t := by
  obtain ⟨a, r, rfl⟩ := h
  intro p cref c hc
  apply hN p cref c
  have : capOpt ((cewx2_Ψ a r s).kheap p) cref = capOpt (s.kheap p) cref := by
    show capOpt (cewx2_arch a s.kheap p) cref = _
    unfold cewx2_arch
    rcases hk : s.kheap idT.bv with _ | ko
    · simp only [hk]
    · cases ko with
      | tcb tc =>
        simp only [hk]
        by_cases e : p = idT.bv
        · subst e; rw [Function.update_self, hk]; rfl
        · rw [Function.update_of_ne e]
      | _ => simp only [hk]
  rwa [this] at hc

/-- **The decomposition of the receive event** (`updateTimeStamp`, `checkBudgetRestart`, then `handleRecv`). -/
theorem cewz_run_mem (bl cr : Bool) {s : State Unit} {x : Except Unit Unit × State Unit}
    (hx : x ∈ ((ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent (recvSysOf bl cr)))
      (fun _ => withoutPreemption preemptionPath))) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ ∃ x3 ∈ ((handleRecv bl cr : SMonad Unit Unit) x2.2).1, x = (Except.ok (), x3.2)) ∨
      (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
  unfold NonDetE.handleE at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  unfold fl4HandleEvent at hy1
  rcases bindE_mem hy1 with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, e1⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1
  obtain ⟨u1, s1, hts, e1⟩ := liftE_mem h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  rcases bindE_mem h1' with ⟨restart, s2, h2, h2'⟩ | ⟨e, s2, h2, e2⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h2
    cases (Prod.mk.inj e').1
  obtain ⟨r1, s2, hcb, e2⟩ := liftE_mem h2
  obtain ⟨er, rfl⟩ := Prod.mk.inj e2
  have er' : restart = r1 := Except.ok.inj er
  subst er'
  refine ⟨(u1, s1), hts, (restart, s2), hcb, ?_⟩
  by_cases hr : restart = true
  · left
    refine ⟨hr, ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_pos hr, fl4HandleSyscall_recv] at h2'
    obtain ⟨u3, s3, h3, e3⟩ := liftE_mem h2'
    refine ⟨(u3, s3), h3, ?_⟩
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_neg hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

end

/-! ## The pair -/

section
variable {Z : Type} [StateExt Z]

theorem cewz_hH (bl cr : Bool) (s t : State Z) (hR : cewx2_R s t) (hE : cewu_E s) (hN : cewz_NoEp s) :
    ∀ x ∈ ((handleRecv bl cr : SMonad Z Unit) s).1, ∀ y ∈ ((handleRecv bl cr : SMonad Z Unit) t).1,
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
  have hx' := cewz_hr hk' hc3 hE.K.1 hN bl cr x hx
  have hy' := cewz_hr hkt hc3 hE.K.1 (cewz_noEp_R hR hN) bl cr y hy
  rw [hx', hy']
  exact ⟨cewu_post_R hR hne T, cewu_B_post hE hk'⟩

/-- **The event stage of the receive in two runs** (the `cewv_body2` shape, with the `NoEp` fact carried along the clock and budget). -/
theorem cewz_event_pair (hnd : numDomains = 1) (bl cr : Bool) (s t : State Unit) (hR : cewx2_R s t)
    (hP : cewu_P s ∧ cewz_NoEp s) :
    ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent (recvSysOf bl cr)))
      (fun _ => withoutPreemption preemptionPath)) s).1,
    ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent (recvSysOf bl cr)))
      (fun _ => withoutPreemption preemptionPath)) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cewz_run_mem bl cr hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cewz_run_mem bl cr hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hP.1 x1 hx1 y1 hy1
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  have hr' : y2.1 = true := hxy ▸ hr
  have hx2' : (true, x2.2) ∈ (checkBudgetRestart x1.2).1 := by
    have := hx2
    rwa [show x2 = (true, x2.2) from Prod.ext hr rfl] at this
  have hsb : (true, x2.2) ∈ (specBudget s).1 := ⟨x1, hx1, hx2'⟩
  have hkh := (specBudget_true_shape hnd hsb).1
  have hN2 : cewz_NoEp x2.2 := fun p cref c h => hP.2 p cref c (by rw [← hkh]; exact h)
  rcases hxx with ⟨-, x3, hx3, ex⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr (by rw [hf]; decide)
  rcases hyy with ⟨-, y3, hy3, ey⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr' (by rw [hf]; decide)
  subst ex
  subst ey
  exact cewz_hH bl cr x2.2 y2.2 hR2 hE2 hN2 x3 hx3 y3 hy3

/-- `NoEp` at the root-thread witness `σ1`. -/
theorem cewz_noEp_σ1 : cewz_NoEp JBootQ.σ1 := by
  intro p cref c h
  rw [Fl4Proofs.P3.VmFin.capOpt_eq_capAt] at h
  rcases capAt1 h with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rintro (⟨e, b, R, h⟩ | ⟨n, b, R, h⟩) <;>
    first | cases h | (simp [rootCnCap] at h)

/-- The `FaultIP` write keeps `NoEp` (it keeps the capability view of the heap). -/
theorem cewz_noEp_fip {σ w : State Unit} (hN : cewz_NoEp σ)
    (hw : ((), w) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) : cewz_NoEp w := by
  intro p cref c h
  apply hN p cref c
  have e := SInvV.hV_cap ((SInvV.hv_fl4SyscallFaultIP (P := fun x => SInvV.hV x = SInvV.hV σ) σ.curThread) σ rfl _ hw) p cref
  rw [e] at h
  exact h

/-! ## The Rust runs -/

theorem cewz_recv_not_inv {n : I64} {bl cr call bl' don : Bool} (h : RecvSys n bl cr) : ¬ InvSys n call bl' don := by
  intro hi
  rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    rcases hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;>
    first
      | decide
      | (simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
          fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall])

theorem cewz_recv_not_mid {n : I64} {bl cr : Bool} {c : Fl4Spec.Syscall} {rg : U64} {sr : Fl4Spec.Register} {cr' : Bool}
    (h : RecvSys n bl cr) : ¬ MidSysR n c rg sr cr' := by
  intro hm
  rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
    rcases hm with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;>
    first
      | decide
      | (simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
          fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait])

/-- **A Rust run of a receiving syscall** at any `JReachU40` world of the witness platform (`kernel_entry_reachU45nv`, clause `hSys`;
`KDispHypsKVU44` is vacuous at a receiving number). -/
theorem recv_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (n : I64) (bl cr : Bool) (hn : RecvSys n bl cr)
    (hfl : ∀ ct v, sched.cur_thread wst s = ok ct → obj.Tcb.flags wst ct (wL.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) :
    ∃ r σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState n = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) σ).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', hm, hrj, -⟩ := outOf_spec (hSys n (recvSysOf bl cr) hct (Or.inr (Or.inl ⟨bl, cr, hn, rfl⟩)) hfl
    (fun σb _ V' Ac' Lst' D' s' a' _ _ =>
      ⟨fun ct call bl' don _ hi => absurd hi (cewz_recv_not_inv hn),
       fun ct rg sr cr' _ hm' => absurd hm' (cewz_recv_not_mid hn)⟩))
  exact ⟨r, σ', hr, hm, hrj⟩

/-! ## `hfl` at the hidden world -/

theorem cewz_wr_ne (s : WSt) {a b v : U64} (h : a.val / 8 ≠ b.val / 8) : wL.mem (wL.wr s a v) b = wL.mem s b := by
  show Function.update s.w (widx a) v (widx b) = s.w (widx b)
  rw [Function.update_of_ne]
  intro e
  exact h (congrArg Fin.val e).symm

theorem cewz_fipI_val : (Endp.regA idT layout.reg.FAULT_IP).val = 18446744071562072456 := by
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP idT; rfl

theorem cewz_fipR_val : (Endp.regA rT layout.reg.FAULT_IP).val = 18446744071562101128 := by
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP rT; rfl

theorem cewz_cur_w1h : sched.cur_thread wst w1h = ok rT := by
  rw [cur_thread_eq (L := wL)]
  refine congrArg ok ?_
  show wL.mem w1h (wL.nodeAt w1h 0#u64 layout.node.CUR_THREAD) = rT
  have hn : wL.nodeAt w1h 0#u64 layout.node.CUR_THREAD = wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD := rfl
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  rw [hn, w1h, cewz_wr_ne]
  · exact curT_w1
  · rw [cewz_fipI_val, hc, nodeAt1_v _ (by decide)]
    decide

/-- **`hfl` at `w1h`** (`w1_hfl` with the idle `FAULT_IP` word written). -/
theorem w1h_hfl : ∀ ct v, sched.cur_thread wst w1h = ok ct →
    obj.Tcb.flags wst ct (wL.wr w1h (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cewz_cur_w1h] at h
  obtain rfl := ok_inj_ff h
  rw [flags_eq (L := wL), WP.spec_ok]
  have hm : wL.mem (wL.wr w1h (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) = wL.mem w1h (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipR_val, tfl_val]; decide)
  have hm2 : wL.mem w1h (tFlagsWA rT) = wL.mem JBootQ.w1 (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipI_val, tfl_val]; decide)
  rw [hm, hm2, mem1_al tfl_val (by decide), show img1 18446744071562104192 = 0#u64 by img1z]
  unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  rfl

/-! ## The closed pair -/

/-- **A closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for a receiving syscall** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_syscall n` at a receiving number and both return `ok`; each ends at a spec outcome of `fl4KernelEntrySyscall true (recvSysOf bl cr)`,
and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_recvSys_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (n : I64) (bl cr : Bool) (hn : RecvSys n bl cr)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState n = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState n = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := recv_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle n bl cr hn w1_hfl
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := recv_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle n bl cr hn w1h_hfl
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  have hm₁' := hm₁
  have hm₂' := hm₂
  unfold fl4KernelEntrySyscall at hm₁' hm₂'
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := hm₁'
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := hm₂'
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  have hNw : cewz_NoEp w.2 := cewz_noEp_fip cewz_noEp_σ1 hw
  obtain ⟨hR, hA⟩ := cewv_pair_conf2 (P := fun s => cewu_P s ∧ cewz_NoEp s) hnd (cewz_event_pair hnd bl cr) hRw
    ⟨⟨hEw, hSuf w hw⟩, hNw⟩ xExt ((), σ₁') ho₁ ((), σ₂') ho₂
  exact ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂, hR, hA, w1h_ne⟩

theorem witPair_recv_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 :=
  witPair_recvSys_closed_x O hFpu hFW hCfg _ true true (Or.inl ⟨rfl, rfl, rfl⟩) hSuf

theorem witPair_nbRecv_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 :=
  witPair_recvSys_closed_x O hFpu hFW hCfg _ false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hSuf

theorem witPair_wait_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysWait = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysWait = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 :=
  witPair_recvSys_closed_x O hFpu hFW hCfg _ true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hSuf

theorem witPair_nbWait_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBWait = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBWait = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 :=
  witPair_recvSys_closed_x O hFpu hFW hCfg _ false false (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hSuf

end

end

end Fl4Proofs.P4
