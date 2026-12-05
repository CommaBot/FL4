/-
P3 (aarch64, A64-P3 Lift 1): **record-level steps that keep FL4's store**: `Err` outcomes, spec machine-state steps
and `IRQAckIRQ`.

* **`JSyscallA.errArchA`** / **`errVsA`**: an arch cap-kind top's `.Err` outcome (`ArchTopPostA` / `VsTopPostA`) keeps
  FL4's state and arch state, so the record holds unchanged and the spec decoder throws the related error.
* **`JStage3A.of_machA`**: `JStage3A` across a spec step that changes only `machineState`, keeping
  `underlyingMemory`, with an arch state still related by `AR`.
* **`JSyscallA.restartMachA`**: the caller's `set_thread_state Restart` followed by such a step.
* **`JSyscallA.irqAckA`**: FL4's `IRQAckIRQ` (every IRQ handler cap) at record level.

* **`JStage3A.curScOnCoreA`**: the current SC is on this core (a lemma, not a record field; Architect ruling).
* **`JSyscallA.irqAckMRA`**: `IRQAckIRQ` keeping the machine relation `MR` (`P3/MachKeepA`).

Named premises: [P] `VcpuArchKeepsA` (`mask_irq` keeps `AR`), `IrqHwA` (`irqAckMRA`), `hCs` (core numbers are below
the platform's); [S] one node (`curScOnCoreA`).
-/
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.FrReplyA
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P3.VcpuPremisesA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.MachKeepA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **An `.Err` outcome of an arch cap-kind top, at record level** (module docstring). -/
theorem JSyscallA.errArchA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {calling : Bool}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {e : error.Exc} {s' : S} {a' : A}
    (h : ArchTopPostA (L := L) AR Z OS m calling σ D s a (.Err e, s', a')) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ m ∧
      ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e' := by
  obtain ⟨rfl, rfl, he⟩ := h
  exact ⟨J.toJStage3A, he⟩

/-- **The same for a `VsTopPostA` outcome** (VSpace / frame / table tops). -/
theorem JSyscallA.errVsA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {e : error.Exc} {s' : S} {a' : A}
    (h : VsTopPostA (L := L) AR Z OS m σ D s a (.Err e, s', a')) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ m ∧
      ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e' := by
  obtain ⟨rfl, rfl, he⟩ := h
  exact ⟨J.toJStage3A, he⟩

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a spec machine-state step** (module docstring; the record form of `JStage3TA.machineA`). -/
theorem JStage3A.of_machA {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {a2 : A} (har : AR a2 Z.hw) (ms : Fl4SpecA64.MachineState)
    (hm : ms.underlyingMemory = σ.machineState.underlyingMemory) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a2
      { σ with machineState := ms } m := by
  obtain ⟨σ2, e2⟩ : ∃ σ2 : Fl4SpecA64.State Unit, σ2 = { σ with machineState := ms } := ⟨_, rfl⟩
  rw [← e2]
  have kh : σ2.kheap = σ.kheap := by rw [e2]
  have um : σ2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [e2]; exact hm
  have H2 : UtCnStepA σ σ2 :=
    ⟨by rw [e2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
      fun q => Or.inl (by rw [kh]), um⟩
  have HS : SpecSchedA σ σ2 :=
    { kh := fun q => Or.inl (by rw [kh])
      irqS := by rw [e2]
      irqN := by rw [e2]
      asid := by rw [e2]
      vcur := by rw [e2]
      cdt := by rw [e2]
      orig := by rw [e2] }
  have SSz : SSzA σ σ2 := fun q y n h => ⟨y, by rw [← kh]; exact h⟩
  have hw : WritesIn st s s (fun _ => False) := WritesIn.refl _ _
  have hW : ∀ b : U64, False → ¬ UtRdA st Z N E Rp Bf m s σ b := fun _ h => h.elim
  have hsbAl : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64) := by
    intro t ht
    have hta := J.sr.core.tcbs t ht
    have e : sbWordA t = wa t 64#u64 := by
      unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE
      apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    have e8 : wa (sbWordA t) 8#u64 = wa t 72#u64 := by
      rw [e]
      apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, Nat.add_assoc]
    refine ⟨field_aligned hta (by simp) (by simp), ?_, ?_⟩
    · rw [e]; exact field_aligned hta (by simp) (by simp)
    · rw [e8]; exact field_aligned hta (by simp) (by simp)
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have rAl : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
    intro r hr'
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr'
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    constructor <;> show _ % 8 = 0 <;> omega
  have sv : SchedValidA σ2 :=
    J.schedValid.congr (by rw [e2]) (by rw [e2]) (by rw [e2]) (by rw [e2]) (by rw [e2]) (by rw [e2])
      (fun _ _ _ h => by rw [kh]; exact h) (fun _ x h => ⟨x, by rw [kh]; exact h, rfl⟩)
      (fun _ x h => ⟨x, by rwa [kh] at h, rfl, rfl⟩)
  exact
    JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) J
      (WritesIn.refl _ _) HS SSz (QKeepA.of_kheap kh ⟨by rw [e2], by rw [e2], by rw [e2], by rw [e2]⟩) um har (fun _ _ => rfl)
      (fun t ht y hy => J.bufAl t ht y (by rw [← kh]; exact hy)) J.sys J.sq J.poolOff
      (utFr_schedSRA hw hW H2 J.sr) (utCn_scCovA J.scCov H2) (utFr_epA hw hW H2 J.ep J.iplaced.e)
      (utFr_ntfnA hw hW H2 J.ntfn J.iplaced.n) (utFr_replyA hw hW H2 J.reply rAl)
      (utFr_bufCoverA hw hW H2 J.bufCover hsbAl) (utCn_idleNoFaultA J.idleNoFault H2)
      (utFr_mcpA hw hW H2 J.mcp fun t ht => ⟨tAl t ht 3440#u64 (by simp) (by simp), tAl t ht 3456#u64 (by simp) (by simp)⟩)
      (utFr_yieldA hw hW H2 J.yieldRel fun t ht => tAl t ht _ (by simp) (by simp))
      (utCn_sinvA J.sinv H2 (SpecIrqA.of_eq J.sinv.irqN kh (by rw [e2])))
      (J.sidle.congr kh (by rw [e2]) (by rw [e2]; exact BitVec.le_refl _)) J.runVcpu
      (J.blkQ.keepA (fun _ _ => rfl)
        (fun _ _ x' hx => Or.inr ⟨x', by rwa [kh] at hx, rfl⟩) (fun _ _ h => by rw [kh]; exact h)
        (fun _ _ h => by rw [kh]; exact h))
      J.symL sv (by rw [e2]; exact J.j5)
      (J7PpKA.keep (st := st) _ _ _ _ _ σ σ2 _ J.j7 rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ => rfl))

/-- **The caller's restart, then a spec machine-state step** (module docstring). The FL4 state after it is the one
write of the caller's state word. -/
theorem JSyscallA.restartMachA {ar : machine.Arch A} {nA : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      ∀ (a' : A), AR a' Z.hw → ∀ ms : Fl4SpecA64.MachineState,
        ms.underlyingMemory = (stUpdA σ σ.curThread x .restart).machineState.underlyingMemory →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          (L.wr s (stA (L.curW s)) sched.TS_RESTART) a'
          { stUpdA σ σ.curThread x .restart with machineState := ms } m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨Rq, Nt, extra', sp, P⟩ := RS.pl
  obtain ⟨x, hx, hst, hset, J1, -, -, -⟩ := JStage3A.of_restartCurA J.toJStage3A P RS.sym RS.run
    J.toJStage3EntryA.curNotVmA RS.cur RS.vs RS.vc
  exact ⟨x, hx, hst, hset, fun a' har ms hum => J1.of_machA har ms hum⟩

/-- **`IRQAckIRQ` at record level** (module docstring). -/
theorem JSyscallA.irqAckA {ar : machine.Arch A} {nA : U64} (hv : VcpuArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (irq : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQAckIRQ irq extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ σ1 σ2,
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ2) ∈ (Fl4SpecA64.invokeIrqHandler (Z := Unit) (.aCKIrq (BitVec.ofNat 13 irq.val)) σ1).1 ∧
        (∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2) ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          r.2.1 r.2.2 σ2 m ⦄ := by
  obtain ⟨x, hx, hst, hset, k⟩ := J.restartMachA hsl hcov hext
  rw [irqAck_programA, hst]
  simp only [bind_ok]
  refine WP.spec_bind (hv.mask_irq a _ irq false J.j.1.ar) ?_
  intro a' har
  set σ1 := stUpdA σ σ.curThread x .restart
  set ms : Fl4SpecA64.MachineState :=
    { σ1.machineState with irqMasks := Function.update σ1.machineState.irqMasks (BitVec.ofNat 13 irq.val) false }
  refine (WP.spec_ok _).2 ⟨rfl, σ1, { σ1 with machineState := ms }, hset, ?_, ⟨x, hx, Sched.BodyKeepA.ofMach σ1 ms rfl⟩,
    k a' har ms rfl⟩
  have e := archInvokeIrqHandler_ackA (BitVec.ofNat 13 irq.val)
  exact (congrArg (fun f => ((), ({ σ1 with machineState := ms } : Fl4SpecA64.State Unit)) ∈ (f σ1).1) e).mpr
    (irqMachine_memA _ σ1 rfl)

/-- **The current SC is on this core** (module docstring). -/
theorem JStage3A.curScOnCoreA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (one : Fl4SpecA64.fl4A64Platform.numNodes = 1) : L.mem s (scCoreA (L.cscW s)) = L.cpu s := by
  have hc : L.cscW s ∈ Z.C := J.sr.cscC
  rw [J.sr.scCore _ hc]
  have h1 := J.scCpu _ hc
  have h2 := hCs _ J.sr.sch.cpuCs
  apply UScalar.eq_of_val_eq
  omega

/-- **`IRQAckIRQ` keeping the machine relation** (module docstring): the arch state's mask step matches the spec's. -/
theorem JSyscallA.irqAckMRA {ar : machine.Arch A} {nA : U64} {AR0 : A → HwRootA → Prop}
    {MR : A → Fl4SpecA64.MachineState → Prop} (hv : VcpuArchKeepsA ar AR0) (hw : IrqHwA ar MR)
    (J : JSyscallA st (withMRA AR0 MR σ.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (irq : U64) (hi : irq.val < 5376) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    interrupt.decode_irq_handler st ar s a fl4_abi.label.IRQAckIRQ irq extra ⦃ r =>
      r.1 = .Ok () ∧ ∃ σ1 σ2,
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ2) ∈ (Fl4SpecA64.invokeIrqHandler (Z := Unit) (.aCKIrq (BitVec.ofNat 13 irq.val)) σ1).1 ∧
        JStage3A st (withMRA AR0 MR σ2.machineState) Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 r.2.2 σ2 m ⦄ := by
  obtain ⟨x, -, hst, hset, k⟩ := J.restartMachA hsl hcov hext
  have har : withMRA AR0 MR σ.machineState a Z.hw := J.j.1.ar
  rw [irqAck_programA, hst]
  simp only [bind_ok]
  set σ1 := stUpdA σ σ.curThread x .restart
  have hm : MR a σ1.machineState := har.2
  obtain ⟨a1, e1, p1⟩ := spec_existsA (hv.mask_irq a _ irq false har.1)
  obtain ⟨a2, e2, ms, hstep, hmr⟩ := spec_existsA (hw.mask a σ1.machineState irq false hm hi)
  have ea : a2 = a1 := by
    rw [e1] at e2
    exact (ok_inj_ff e2).symm
  subst ea
  rw [e1, bind_ok]
  have hum : ms.underlyingMemory = σ1.machineState.underlyingMemory := by
    have h := hstep
    unfold Fl4SpecA64.maskInterrupt at h
    cases h
    rfl
  have J0 := k a har σ1.machineState rfl
  have J1 := (J0.arSwapA (AR' := fun _ _ => True) trivial).of_machA (a2 := a2) trivial ms hum
  refine (WP.spec_ok _).2 ⟨rfl, σ1, { σ1 with machineState := ms }, hset, ?_, J1.arSwapA (AR' := withMRA AR0 MR ms) ⟨p1, hmr⟩⟩
  have e := archInvokeIrqHandler_ackA (BitVec.ofNat 13 irq.val)
  exact (congrArg (fun f => ((), ({ σ1 with machineState := ms } : Fl4SpecA64.State Unit)) ∈ (f σ1).1) e).mpr
    (irqMachine_memA _ σ1 hstep)

end

end

end Fl4ProofsA64.P3
