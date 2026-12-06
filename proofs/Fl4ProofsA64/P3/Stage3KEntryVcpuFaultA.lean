/-
P3 (aarch64, A64 P6 guest-B, G2): **the bound-VCPU `VCPUFault` entry** (`syscall.handle_vcpu_fault`, the `vcpuFault` guest
entry of `kGuestBodyA`).

* `setVcpuFault_exactA`, `usrFault_vcpuA`: `set_fault` of a `VcpuFault` is the four fault words (type 8, `w0` = `hsr`); a
  `UsrFaultA` for the spec's `vcpuFault hsr`.
* `faultIPnext_eqA`: the spec's `FaultIP := NextIP` write (`fl4VcpuFaultIP`) at the current thread.
* `vcpuFault_recFA`: the entry at the record, `FaultEnvA`-style as `vmFault_recFA`: `budget_ok`; the `FAULT_IP` write; the
  fault delivery (`JSyscallA.deliverFaultA`); `finish`.

Named premises: [S] `hg` (`hsr₃₂ ≠ 0x2000000`, the EC-0 scope guard of `Fl4SpecA64.handleHypervisorFault_vcpu`; DESIGN.md §9),
[P] `hw32` (ESR_EL2 is a 32-bit register: `hsr` has no bit above 31, so the spec's `Word32` cast loses nothing), [J] `hcase`
(the handler cap's scope at the post-write state, as `vmFault_recFA`), [J] `hCharge` (the exhausted-budget branch,
`KEntryChargeA`). New module.
-/
import Fl4ProofsA64.P3.Stage3SysFrontA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section faultWords
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem setVcpuFault_exactA (s : S) (t hsr : U64) :
    faults.set_fault st s t (.VcpuFault hsr) =
      ok (faultWordsA st s t fl4_abi.consts.fault.VCPUFault hsr 0#u64 0#u64) := by
  unfold faults.set_fault faultWordsA
  simp only [bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t hsr), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t 0#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

/-- A `VcpuFault` is a `UsrFaultA` (type 8, word 0 = the HSR). -/
theorem usrFault_vcpuA (t hsr : U64) :
    UsrFaultA st t (.VcpuFault hsr) fl4_abi.consts.fault.VCPUFault hsr 0#u64 0#u64
      (.archFault (.vcpuFault hsr.bv)) := by
  have e : (fl4_abi.consts.fault.VCPUFault : U64) = 8#u64 := by
    unfold fl4_abi.consts.fault.VCPUFault; rfl
  refine ⟨fun s => setVcpuFault_exactA s t hsr, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · exact ⟨e, rfl⟩

end faultWords

/-- The spec's `FAULT_IP := NEXT_IP` write of the current thread (`fl4VcpuFaultIP`). -/
theorem faultIPnext_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    fl4VcpuFaultIP (Z := Unit) t σ =
      ({((), updK σ t (.tcb (setReg x faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister))))},
        False) := by
  unfold fl4VcpuFaultIP
  have hf : (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n) :
      UserMonad Unit) (archTcbContextGet x.tcbArch) =
      ({((), ⟨(archTcbContextGet x.tcbArch).userFpuState, Function.update (archTcbContextGet x.tcbArch).userRegs
        faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister)⟩)}, False) := by
    simp only [NonDet.bind, getRegister, setRegister, NonDet.gets, NonDet.modify]
    ext ⟨a', b'⟩ <;> simp [archTcbContextGet]
  rw [asUser_writeA hk hf]
  rfl

section entry
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

private theorem withReachedV {α : Type} {program : Result α} {post : α → Prop}
    (h : program ⦃ post ⦄) : program ⦃ r => program = ok r ∧ post r ⦄ := by
  obtain ⟨r, eq, hr⟩ := spec_existsA h
  rw [eq, WP.spec_ok]
  exact ⟨rfl, hr⟩

/-- **The entry**: `budget_ok`, the post-budget tail `tail` (the `FAULT_IP` write and the delivery), `finish`; the tail's
spec is `sp`. -/
theorem vcpuFaultEntry_refinesA {s : S} {a : A} {σ : State Unit} (hsr : U64) (f : Fl4SpecA64.Fault)
    {Rel Final : S → A → State Unit → Prop} (limit : Nat) (view : State Unit → Fl4TimerView)
    (budget : syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → Rel s' a' τ →
      (do let t ← sched.cur_thread st s'
          let next ← obj.Tcb.reg st t s' layout.reg.NEXT_IP
          let s3 ← obj.Tcb.set_reg st t s' layout.reg.FAULT_IP next
          faults.handle_fault st ar s3 a' t (.VcpuFault hsr)) ⦃ r =>
        StepPostA Rel (do let ct ← NonDet.gets fun k : State Unit => k.curThread
                          fl4VcpuFaultIP ct
                          handleFault ct f) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) f σ).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ r =>
      StepPostA Final (fl4BudgetVcpuFault f >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  unfold syscall.handle_vcpu_fault
  obtain ⟨⟨b, s1, a1⟩, budgetEq, τ, bspec, H⟩ := spec_existsA budget
  simp only [budgetEq, bind_ok, uncurry_apply_pair]
  cases b
  · have mem0 : ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) f σ).1 := by
      rw [fl4BudgetVcpuFault, nd_bind_oneSc bspec]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine WP.spec_mono (finish s1 a1 τ mem0 H) ?_
    rintro r ⟨υ, tail, out⟩
    exact ⟨υ, mem_bindA.2 ⟨((), τ), mem0, tail⟩, out⟩
  · simp only [↓reduceIte]
    refine WP.spec_bind (withReachedV (deliver s1 a1 τ budgetEq bspec H)) ?_
    rintro ⟨s2, a2⟩ ⟨_, υ, mem, rel⟩
    have mem0 : ((), υ) ∈ (fl4BudgetVcpuFault (Z := Unit) f σ).1 := by
      rw [fl4BudgetVcpuFault, nd_bind_oneSc bspec]; exact mem
    refine WP.spec_mono (finish s2 a2 υ mem0 rel) ?_
    rintro r ⟨υ', tail, out⟩
    exact ⟨υ', mem_bindA.2 ⟨((), υ), mem0, tail⟩, out⟩

end entry

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {Final : S → A → State Unit → Prop}

/-- The fault environment is insensitive to the ghost lists. -/
theorem FaultEnvA.ghost (Env : FaultEnvA st ar Z) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) :
    FaultEnvA st ar { Z with Q := Q, R := Rl } where
  hA := Env.hA
  hCs := Env.hCs
  h1 := Env.h1
  hmb := Env.hmb
  hmax := Env.hmax
  htu := Env.htu

private theorem vcpuBudgetA (hPl : ArchPlat ar)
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
/-- **The VCPU fault entry at the record, with `FAULT_IP := NEXT_IP` and `handle_fault` wired** (module docstring). -/
theorem vcpuFault_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (hsr : U64) (limit : Nat)
    (view : State Unit → Fl4TimerView)
    (hw32 : ucast 64 (ucast 32 hsr.bv : Word32) = hsr.bv)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) s' a' τ,
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
          stack κ hPl.ipa m (.VcpuFault hsr) (.archFault (.vcpuFault hsr.bv)) s' a' τ)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetVcpuFault (Z := Unit) (.archFault (.vcpuFault hsr.bv)) σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ →
      Sched.BodyOKA τ m →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ r =>
      StepPostA Final (fl4BudgetVcpuFault (.archFault (.vcpuFault hsr.bv)) >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  vcpuFaultEntry_refinesA hsr (.archFault (.vcpuFault hsr.bv)) limit view (vcpuBudgetA hPl I hCharge)
    (fun s' a' τ eq bspec _ => by
      have JS := I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
        (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 hu e J1 En V CI R Act Cl suf) eq bspec |>.1
      have ct : τ.curThread = specPtr (L.curW s') := JS.sr.sch.curThread
      have htZ : L.curW s' ∈ Z.T := JS.sr.curT
      obtain ⟨xt, hkt, -⟩ := JS.ep.tcb _ htZ
      have hk' : τ.kheap τ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
      have hc : m.curCore < fl4A64Platform.numNodes := by
        rw [JS.j.1.sch.core]; exact Env.hCs _ JS.j.1.sch.cpuCs
      rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s'), bind_ok, tcb_reg_eqA, bind_ok]
      rw [show L.mem s' (L.nodeAt s' (L.cpu s') layout.node.CUR_THREAD) = L.curW s' from rfl]
      generalize hv : L.mem s' (regWA (L.curW s') layout.reg.NEXT_IP) = v
      have nreg : v.bv = xt.tcbArch.tcbContext.userRegs nextInstructionRegister := by
        rw [← hv, ← (JS.ep.at_tcb htZ hkt).regs nextInstructionRegister,
          show regIdxA nextInstructionRegister = layout.reg.NEXT_IP from regIdxA_nextIP]
        rfl
      obtain ⟨Q, Rl, J2⟩ := JS.faultIpA Env.hA hPl rfl hc Env.hmb Env.hmax Env.htu hkt v
      have pc : fl4VcpuFaultIP (Z := Unit) τ.curThread τ =
          ({((), updK τ (specPtr (L.curW s')) (.tcb (setReg xt faultRegister v.bv)))}, False) := by
        rw [faultIPnext_eqA hk', ct, nreg]
      have hset : obj.Tcb.set_reg st (L.curW s') s' layout.reg.FAULT_IP v =
          ok (L.wr s' (Endp.regA (L.curW s') layout.reg.FAULT_IP) v) := by
        obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s' (L.curW s') layout.reg.FAULT_IP v)
        rw [hq, e]
      rw [hset, bind_ok]
      have hcw : L.curW (L.wr s' (Endp.regA (L.curW s') layout.reg.FAULT_IP) v) = L.curW s' :=
        specPtr_inj (J2.sr.sch.curThread.symm.trans ct)
      have D := J2.deliverFaultA hPl (Env.ghost Q Rl) (usrFault_vcpuA (L.curW (L.wr s' _ v)) hsr)
        (fun _ _ => trivial) (hcase Q Rl _ a' _ J2)
      unfold FaultDeliverA at D
      rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) _), bind_ok,
        show L.mem (L.wr s' (Endp.regA (L.curW s') layout.reg.FAULT_IP) v)
          (L.nodeAt (L.wr s' (Endp.regA (L.curW s') layout.reg.FAULT_IP) v)
            (L.cpu (L.wr s' (Endp.regA (L.curW s') layout.reg.FAULT_IP) v)) layout.node.CUR_THREAD) = L.curW s' from hcw] at D
      refine WP.spec_mono D ?_
      rintro r ⟨υ, mem, h, B⟩
      refine ⟨υ, ?_, h, B.1⟩
      rw [nd_gets_bindSc] at mem
      rw [nd_gets_bindSc, nd_bind_oneSc pc]
      exact mem)
    (fun s' a' τ mem h => finish s' a' τ mem h.1 h.2)

end arm

end

end Fl4ProofsA64.P3
