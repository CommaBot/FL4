/-
P3 (aarch64, A64-P5 A2): **the unknown-syscall entry** (`KEventA.unknownSyscall`): a `syscall` entry that is a fault, either
because the current thread traps system calls (`TRAP_SYSCALLS`: the fault's number is the raw `X8`) or because the number is
beyond the API range and is none of the debug / `SetTLSBase` / `VMEnter` numbers (the fault's number is the number's
bit-cast; `ordinaryUnknownRoute_eqA`).

* `unknownFront_recA`: `hbody` of `kernelEntry_recA` (`P3/Stage3KEntryFaultFinA`) for the event: the `FAULT_IP` write
  (`KEntryFaultInA.faultIpA`), the budget gate and, on `true`, the fault delivery (`FaultDeliverA`, the `deliver` premise as
  for the other fault entries), ending in `FaultEndA` with `BodyOKA`. The spec body is `fl4SyscallFaultIP` then
  `fl4BudgetFault (.unknownSyscallException fnum)`.

Named premises: the fault entries' (`hcase` / `deliver`, [J]); [S] `buf = 0` for a trapped thread (the l4h trap extension
copies `TRAP_EXTRA` registers into the IPC buffer, which the spec does not model, `EpFaultMoreA.TrapOffA`: enter through
`deliver`'s `UsrFaultA` scope); [S] the number is none of the debug numbers, `SetTLSBase` and `VMEnter` (`kRuns`); [P] the
config constants of `ordinaryUnknownRoute_eqA`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFaultFinA
import Fl4ProofsA64.P3.Stage3MidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem unkOkInj {α : Type _} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

/-- The budget gate at a fault-entry record, ending in `FaultEndA` (`faultBudgetA` of `P3/Stage3KEntryFaultA`, which is
private). -/
theorem unkGateA (hPl : ArchPlat ar)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ, fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m r.2.1 r.2.2 τ ⦄ :=
  WP.spec_mono (I.J.budgetOkSysA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 hu e J1 En V CI R Act Cl suf)) fun r h => by
    obtain ⟨τ, e, Q, hs⟩ := h
    refine ⟨τ, e, ⟨stack, Q⟩, ?_⟩
    obtain ⟨b, s1, a1⟩ := r
    cases b
    · exact I.J.bodyOKA_budgetFalse I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb e
    · exact (hs rfl).1.bodyOKA

set_option maxHeartbeats 4000000 in
/-- **The record after the `FAULT_IP` write** (for P4): the spec's write result `τPC` (same current thread) and the entry
record's premises at the written store, over some ready-queue projections. -/
theorem unknownPrefixA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) :
    ∃ (τPC : State Unit) (Q1 : U64 → U64 → List U64) (R1 : U64 → List U64),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) ∧ τPC.curThread = σ.curThread ∧
      Nonempty (KEntryFaultInA st ar AR AR' { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        hPl.ipa m Clock (faultIpWrA st s) a τPC) := by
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
  exact ⟨_, Q1, R1, pc, rfl, ⟨I2⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The unknown-syscall entry's body at the record** (module docstring). -/
theorem unknownFront_recA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : I64) (fnum : U64)
    (run : kRuns st s (.unknownSyscall number fnum))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (deliver : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (faultIpWrA st s) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m →
      FaultDeliverA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
        (.UnknownSyscall fnum) (.unknownSyscallException fnum.bv) sb ab τ) :
    kBodyA st ar s a (.unknownSyscall number fnum) ⦃ r => StepPostA
      (FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m)
      (kOpA (.unknownSyscall number fnum)) σ r ⦄ := by
  have hrun := run
  obtain ⟨t, next, s1, f, e1, e2, e3, e4, hb⟩ := run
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
  have hset : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v =
      ok (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s (L.curW s) layout.reg.FAULT_IP v)
    rw [hq, e]
  have ht : t = L.curW s := by
    have h := eq_of_spec_fd (sched.cur_thread.spec (L := L) s)
    rw [e1] at h
    exact unkOkInj h
  subst ht
  have hn : next = L.mem s (regWA (L.curW s) layout.reg.NEXT_IP) := by
    rw [tcb_reg_eqA] at e2
    exact (unkOkInj e2).symm
  have hs1 : s1 = L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v := by
    rw [hn] at e3
    exact unkOkInj (e3.symm.trans hset)
  subst hs1
  have hCh := hCharge Q1 R1 _ pc I2.J
  have mem0 : ∀ τPC τ2 (b : Bool), fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      ((), τ2) ∈ ((fl4BudgetFault (Z := Unit) (.unknownSyscallException fnum.bv) : SMonad Unit Unit) τPC).1 →
      ((), τ2) ∈ (kOpA (.unknownSyscall number fnum) σ).1 := by
    intro τPC τ2 b hpc h
    simp only [kOpA]
    rw [nd_gets_bindSc, nd_bind_oneSc hpc]
    exact h
  have front : ∀ nn : U64, (hnn : nn = fnum) →
      (do
        let (b, s2, a1) ← syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) a
        if b then do
          let t' ← sched.cur_thread st s2
          faults.handle_fault st ar s2 a1 t' (error.Fault.UnknownSyscall nn)
        else ok (s2, a1)) ⦃ r => StepPostA
          (FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m)
          (kOpA (.unknownSyscall number fnum)) σ r ⦄ := by
    intro nn hnn
    subst hnn
    obtain ⟨⟨b, sb, ab⟩, eb, τ, bspec, Hr⟩ := spec_existsA (unkGateA hPl I2 hCh)
    rw [eb, bind_ok]
    simp only [uncurry_apply_pair]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨τ, mem0 _ _ false pc ?_, Hr⟩
      rw [fl4BudgetFault, nd_bind_oneSc bspec]; rfl
    · simp only [↓reduceIte]
      have JS := (I2.J.budgetOkTrueA I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hC I2.hNow I2.hAr I2.hmb
        (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCh s1 a1 σ1 hu e J1 En V CI R Act Cl suf) eb bspec).1
      refine WP.spec_mono (deliver Q1 R1 sb ab τ _ pc eb bspec JS) ?_
      rintro r ⟨υ, mem, h, B⟩
      refine ⟨υ, mem0 _ _ true pc ?_, h, B.1⟩
      rw [fl4BudgetFault, nd_bind_oneSc bspec]; exact mem
  simp only [kBodyA, e1, e2, e3, e4, lift, bind_ok]
  rcases hb with ⟨hT, hx⟩ | ⟨hT, ct1, hr, hf, -⟩
  · have hT' : (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by simpa using hT
    simp only [hT', ↓reduceIte, hx, bind_ok]
    exact front fnum rfl
  · have hT' : (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by simp [hT]
    simp only [hT', Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact front _ hf.symm

end

end

end Fl4ProofsA64.P3
