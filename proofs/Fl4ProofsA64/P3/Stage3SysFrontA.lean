/-
P3 (aarch64, A64-P3 sysfront): **the syscall front**, the shared prefix of `kBodyA (.syscall _)` (module docstring of
`P3/Stage3SysFaultIpA` for the `FAULT_IP` write).

* `update_timestamp_archA`, `update_timestamp_arXferA`: the architecture result of `sched.update_timestamp` is the one of
  `ar.now a`, whatever the store: the entry's `hAr` is carried across the `FAULT_IP` write.
* `KEntryFaultInA.faultIpA`: the entry record's premises (`KEntryFaultInA`) at the post-write state.

No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SysFaultIpA
import Fl4ProofsA64.P3.Stage3KEntryFaultFinA
import Fl4ProofsA64.P3.EpFaultReplyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem clockNodeWordsA2 {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) :
    Aligned (L.nodeA s layout.node.CUR_TIME) ∧ Aligned (L.nodeA s layout.node.CONSUMED) ∧
      L.nodeA s layout.node.CUR_TIME ≠ L.nodeA s layout.node.CONSUMED := by
  obtain ⟨nn, -, hkn, pcs⟩ := H.csN
  have hCpu : (L.cpu s).val < 128 := by have := (pcs _).1 H.sch.cpuCs; omega
  have e40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have e48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have c := nodeAt_valSc H.ksFit hCpu (by rw [e40]; decide : layout.node.CONSUMED.val < 4288)
  have t := nodeAt_valSc H.ksFit hCpu (by rw [e48]; decide : layout.node.CUR_TIME.val < 4288)
  change Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) ∧
    Aligned (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
      L.nodeAt s (L.cpu s) layout.node.CUR_TIME ≠ L.nodeAt s (L.cpu s) layout.node.CONSUMED
  have ha := H.ksb_al
  unfold Aligned at ha ⊢
  rw [c, t, e40, e48]
  refine ⟨by omega, by omega, ?_⟩
  intro e
  have ev := congrArg (fun k : U64 => k.val) e
  rw [c, t, e40, e48] at ev
  omega


set_option maxHeartbeats 2000000 in
/-- The architecture result of `update_timestamp` is `ar.now`'s, whatever the store. -/
theorem update_timestamp_archA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (a : A)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState) :
    ∃ now a1, ar.now a = ok (now, a1) ∧ sched.update_timestamp st ar s a ⦃ r => r.2 = a1 ⦄ := by
  obtain ⟨⟨now, a1⟩, e, hn, hcl⟩ := spec_existsA (P a σ.machineState hClock)
  refine ⟨now, a1, e, ?_⟩
  obtain ⟨alT, alC, ne⟩ := clockNodeWordsA2 H
  have ep : sched.cur_time st s = ok (L.curTime s) := by
    unfold sched.cur_time LawfulStore.curTime LawfulStore.nodeA
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
  unfold sched.update_timestamp
  rw [ep, bind_ok, e, bind_ok]
  simp only [uncurry_apply_pair]
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _)]
  simp only [bind_ok, lift]
  let s1 := L.wr s (L.nodeA s layout.node.CUR_TIME) now
  have addr : L.nodeA s1 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
    unfold LawfulStore.nodeA s1
    rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  have c : sched.consumed st s1 = ok (L.mem s (L.nodeA s layout.node.CONSUMED)) := by
    rw [eq_of_spec_fd (sched.consumed.specA s1), addr]
    rw [L.mem_wr_ne alT alC (fun h => ne (UScalar.eq_of_val_eq h))]
  change sched.consumed st (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now) = _ at c
  rw [c, bind_ok]
  change (sched.set_consumed st s1 _ >>= _) ⦃ _ ⦄
  refine WP.spec_bind (sched.set_consumed.spec s1 _) ?_
  rintro s2 rfl
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS,
    show ¬ ((1#u64 : U64) > 1#u64) from by decide, ↓reduceIte, bind_ok, WP.spec_ok]
  try rfl

set_option maxHeartbeats 4000000 in
/-- `update_timestamp`'s architecture postcondition at one store is its postcondition at any other. -/
theorem update_timestamp_arXferA {Z Z' : XSetsA} {m : McState} {κ κ' : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (H' : SchedSRN st Z' m κ' s' σ') (a : A)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hClock' : Clock a σ'.machineState) {Q : A → Prop}
    (hAr : sched.update_timestamp st ar s a ⦃ r => Q r.2 ⦄) :
    sched.update_timestamp st ar s' a ⦃ r => Q r.2 ⦄ := by
  obtain ⟨now, a1, e, hr⟩ := update_timestamp_archA H a P hClock
  obtain ⟨now', a1', e', hr'⟩ := update_timestamp_archA H' a P hClock'
  obtain ⟨r, er, hq⟩ := spec_existsA hAr
  have h1 : r.2 = a1 := post_of_okA (P := fun q => q.2 = a1) hr er
  have h2 : (now', a1') = (now, a1) :=
    post_of_okA (P := fun q => q = (now, a1)) (by rw [e]; exact (WP.spec_ok _).2 rfl) e'
  have h3 : a1' = a1 := congrArg Prod.snd h2
  exact WP.spec_mono hr' fun r' h => by rw [h, h3, ← h1]; exact hq

/-! ## The spec's entry body, at the budget -/

theorem liftedSingletonSysA {α : Type} {m : SMonad Unit α} {σ τ : State Unit} {v : α}
    (h : m σ = ({(v, τ)}, False)) :
    (NonDetE.liftE (ε := Unit) m).run σ = ({(.ok v, τ)}, False) := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  change (m >>= fun v => NonDet.pure (Except.ok v : Except Unit α)) σ = _
  rw [nd_bind_oneSc h]
  rfl

/-- `fl4HandleEvent` of a system call: the budget check, then the dispatcher, under one preemption handler. -/
theorem settleBudgetSysA (rep : Bool) (call : Syscall) (Hs : SMonad Unit Unit) {σ τ : State Unit} {b : Bool}
    (h : fl4BudgetOk (Z := Unit) σ = ({(b, τ)}, False)) :
    NonDetE.catch (fl4HandleEvent (Z := Unit) rep (.syscallEvent call)) (fun _ => Hs) σ =
      (if b then NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => Hs) τ else ({((), τ)}, False)) := by
  have runs : (fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run σ =
      (NonDetE.whenE (b = true) (fl4HandleSyscall (Z := Unit) rep call)).run τ := by
    unfold fl4HandleEvent
    rw [ExceptT.run_bind]
    exact nd_bind_oneSc (liftedSingletonSysA h) _
  calc
    _ = NonDetE.catch (NonDetE.whenE (b = true) (fl4HandleSyscall (Z := Unit) rep call)) (fun _ => Hs) τ := by
      simp only [NonDetE.catch, NonDet.bind, runs]
    _ = _ := by
      cases b
      · unfold NonDetE.catch
        change (NonDet.pure (Except.ok () : Except Unit Unit) >>= _) τ = _
        have one : NonDet.pure (Except.ok () : Except Unit Unit) τ = ({(.ok (), τ)}, False) := rfl
        rw [nd_bind_oneSc one]
        rfl
      · rfl

/-- `kOpA`'s `handleE` run, result ignored. -/
def kopRunA (B : PMonad Unit Unit) (H : SMonad Unit Unit) : SMonad Unit Unit := do
  let _ ← ExceptT.run (NonDetE.handleE B (fun _ => withoutPreemption H))
  pure ()

/-- The handler of `kOpA`'s `handleE` is `NonDetE.catch`'s. -/
theorem catch_to_handleE_memA (B : PMonad Unit Unit) (H : SMonad Unit Unit) {τ1 τ2 : State Unit}
    (h : ((), τ2) ∈ (NonDetE.catch B (fun _ => H) τ1).1) :
    ((), τ2) ∈ (kopRunA B H τ1).1 := by
  unfold kopRunA
  unfold NonDetE.catch at h
  obtain ⟨⟨e, τm⟩, hm, hr⟩ := mem_bindA.1 h
  refine mem_bindA.2 ⟨(Except.ok (), τ2), ?_, rfl⟩
  unfold NonDetE.handleE
  refine mem_bindA.2 ⟨(e, τm), hm, ?_⟩
  cases e with
  | ok a =>
    have : τ2 = τm := (Prod.mk.inj (Set.mem_singleton_iff.1 hr)).2
    subst this
    cases a
    exact Set.mem_singleton _
  | error ex =>
    exact liftE_memA hr

/-- The spec entry body, from the `FAULT_IP` write and the budget answer. -/
theorem kopMemSysA (number : I64) (rep : Bool) (call : Syscall) {σ τPC τ τ2 : State Unit} {b : Bool}
    (pc : fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False))
    (hb : fl4BudgetOk (Z := Unit) τPC = ({(b, τ)}, False))
    (hm : if b then ((), τ2) ∈ (NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call)
        (fun _ => fl4PreemptionPathIrq) τ).1 else τ2 = τ) :
    ((), τ2) ∈ (kOpA (.syscall number rep call) σ).1 := by
  simp only [kOpA]
  rw [nd_gets_bindSc, nd_bind_oneSc pc]
  refine catch_to_handleE_memA (fl4HandleEvent (Z := Unit) rep (.syscallEvent call)) fl4PreemptionPathIrq ?_
  rw [settleBudgetSysA rep call fl4PreemptionPathIrq hb]
  cases b
  · have : τ2 = τ := hm
    subst this
    exact Set.mem_singleton _
  · exact hm

section
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 2000000 in
/-- **The entry record's premises after the `FAULT_IP` write** (module docstring). -/
theorem KEntryFaultInA.faultIpA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {xt : Tcb} (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt)) (v : U64) :
    ∃ Q Rl, KEntryFaultInA st ar AR AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
      Clock (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) a
      (updK σ (specPtr (L.curW s)) (.tcb (setReg xt faultRegister v.bv))) := by
  obtain ⟨Q, Rl, J2⟩ := I.J.faultIpA hA hPl rfl hc hmb hmax htu hkt v
  refine ⟨Q, Rl, J2, ?_, I.P, I.hClock, I.hnd, I.C, I.hC, I.hNow, ?_, I.hmb⟩
  · intro b hb
    have hk : L.ksb (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) = L.ksb s := L.ksb_wr _ _ _
    rw [hk] at hb
    obtain ⟨h1, h2⟩ := I.hvp b hb
    exact ⟨h1, fun h => h2 (PPW.of hk (L.cpu_wr _ _ _) h)⟩
  · exact update_timestamp_arXferA I.J.sr.toSchedSRN J2.sr.toSchedSRN a I.P I.hClock I.hClock (Q := fun q => AR' q Z.hw) I.hAr

end

/-- The spec's `FAULT_IP` write of the current thread (`fl4SyscallFaultIP`): the next-instruction register less 4. -/
theorem faultIP_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    fl4SyscallFaultIP (Z := Unit) t σ =
      ({((), updK σ t (.tcb (setReg x faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4))))},
        False) := by
  unfold fl4SyscallFaultIP
  have hf : (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister (n - 4)) :
      UserMonad Unit) (archTcbContextGet x.tcbArch) =
      ({((), ⟨(archTcbContextGet x.tcbArch).userFpuState, Function.update (archTcbContextGet x.tcbArch).userRegs
        faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4)⟩)}, False) := by
    simp only [NonDet.bind, getRegister, setRegister, NonDet.gets, NonDet.modify]
    ext ⟨a', b'⟩ <;> simp [archTcbContextGet]
  rw [asUser_writeA hk hf]
  rfl

/-- [J] **The fault entries' `hCharge` after the `FAULT_IP` write** (the exhausted-budget branch of
`check_budget_restart`): at the concrete post-write FL4 state and the spec state `τPC` that `fl4SyscallFaultIP` fixes,
guarded by the syscall-entry record there (the ghost lists `Q`, `R` the write produces float). -/
def SysChargeA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR AR' : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (τPC : State Unit),
    fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
    JSyscallA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA))
      (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a τPC m →
    KEntryChargeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock
      (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a τPC
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart

section front
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **The syscall front** (module docstring): FL4's `kBodyA (.syscall …)` refines the spec's `kOpA`, parametric in the
dispatch body (`dispatch`, a hole at the post-budget record) and the final relation `Fin`. [J] `hCharge` is the fault
entries' (the exhausted-budget branch), at the post-`FAULT_IP` ghost sets. -/
theorem syscallFront_refinesA {Fin : S → A → State Unit → Prop}
    (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : I64) (rep : Bool) (call : Syscall)
    (hnum : number = syscallNumberA call)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (dispatch : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      syscall.dispatch_syscall st ar sb ab (syscallNumberA call) ⦃ r =>
        StepPostA Fin (NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq)) τ r ⦄)
    (hfalse : ∀ s' a' τ, A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → Fin s' a' τ) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA Fin (kOpA (.syscall number rep call)) σ r ⦄ := by
  subst hnum
  have J0 := I.J
  have ct : σ.curThread = specPtr (L.curW s) := J0.sr.sch.curThread
  have htZ : L.curW s ∈ Z.T := J0.sr.curT
  obtain ⟨xt, hkt, -⟩ := J0.ep.tcb _ htZ
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hc : m.curCore < fl4A64Platform.numNodes := by
    rw [J0.j.1.sch.core]; exact Env.hCs _ J0.j.1.sch.cpuCs
  set v : U64 := core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64 with hv
  have nreg : v.bv = xt.tcbArch.tcbContext.userRegs nextInstructionRegister - 4 := by
    have h1 : (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)).bv =
        xt.tcbArch.tcbContext.userRegs nextInstructionRegister := by
      rw [← (J0.ep.at_tcb htZ hkt).regs nextInstructionRegister,
        show regIdxA nextInstructionRegister = layout.reg.NEXT_IP from regIdxA_nextIP]
      rfl
    rw [hv, core.num.U64.wrapping_sub_bv_eq, h1]
    simp
  obtain ⟨Q1, R1, I2⟩ := KEntryFaultInA.faultIpA Env.hA hPl I hc Env.hmb Env.hmax Env.htu hkt v
  have pc : fl4SyscallFaultIP (Z := Unit) σ.curThread σ =
      ({((), updK σ (specPtr (L.curW s)) (.tcb (setReg xt faultRegister v.bv)))}, False) := by
    rw [faultIP_eqA hk', ct, nreg]
  simp only [kBodyA]
  rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s), bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok]
  rw [show L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = L.curW s from rfl]
  rw [← hv]
  have hset : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v =
      ok (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s (L.curW s) layout.reg.FAULT_IP v)
    rw [hq, e]
  rw [hset, bind_ok]
  have budget := JSyscallA.budgetOkSysA I2.J I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hC I2.hNow I2.hAr I2.hmb
    (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge Q1 R1 _ pc I2.J s1 a1 σ1 hu e J1 En V CI R Act Cl suf)
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, Jq, tr⟩ := spec_existsA budget
  rw [eb, bind_ok]
  simp only [uncurry_apply_pair]
  cases b
  · rw [if_neg (by simp)]
    obtain ⟨Q', R', cO, cS, J3⟩ := Jq
    have bo := I2.J.bodyOKA_budgetFalse I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hNow I2.hAr I2.hmb e1
    exact (WP.spec_ok _).2 ⟨τ, kopMemSysA _ rep call pc e1 (by simp), hfalse _ _ _ (A64RelS3.ofJ J3 bo)⟩
  · rw [if_pos rfl]
    have Jt := tr rfl
    refine WP.spec_mono (dispatch Q1 R1 sb ab τ _ pc eb e1 Jt.1 Jt.2) ?_
    rintro r ⟨τ2, mem2, hF⟩
    exact ⟨τ2, kopMemSysA _ rep call pc e1 (by simpa using mem2), hF⟩

end front

end

end Fl4ProofsA64.P3
