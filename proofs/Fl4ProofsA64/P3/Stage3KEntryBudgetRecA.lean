/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the kernel-entry budget path at the record**.

* `JStage3A.timestampA`: `sched.update_timestamp` keeps the record; the arch relation may change from `AR` to `AR'`
  (Architect 03:10Z: the clock steps `MR` outside the record; instantiate `AR' := withMRA AR0 MR σ1.machineState`).
* `JStage3A.irqBudgetA`: the same for the interrupt entry's `check_budget` prefix.
* `JStage3A.budgetOkA`: `syscall.budget_ok` (timestamp, `check_budget_restart`) keeps the record. The sufficient
  branch is proved; the other branch (`charge_budget`) is the named plug-in `hCharge`.

Named premises:
* [J] `sact`, `noSwitch`: the entry's scheduler action.
* [J] `V`, `CI`, `R`, `Act`: the entry's timing facts (`JStage3EntryA`).
* [J] `hvp`: no VSpace word of `Pp ∪ Tb`, and no ASID-table word, is a preemption-point word.
* [P] `P`, `hClock`, `C`, `hNow`, `hAr`, `hnd`, `hmb`: the clock, minimum budget and single domain.
* [J] `hCharge` (open): the record across `check_budget_restart` when the current SC's head refill does not suffice.

The proof of `timestampA` is `UtRstInvA.timestampA`'s record part (`P3/UtPpTsA`). New module.
-/
import Fl4ProofsA64.P3.UtPpTsA
import Fl4ProofsA64.P3.MachKeepA
import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P3.ScEntryBudgetA
import Fl4ProofsA64.P3.Stage3TsBA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The entry facts a budget charge reads** (A64 P1's `sched.charge_budget.rpw`; the previous exit's `schedule`, G4):
the action is `resume`, the current thread is not in `TS_RUNNING_VM`, the current SC is active, and a runnable current
thread has the current SC as its SC and is in no release queue (the syscall-entry record: `JSyscallA.chargeEntryA`,
`P3/Stage3KEntryRestartA`). An idle current thread needs the first three only. -/
structure ChargeEntryA (st : machine.Store S) [L : LawfulStore st] (Ac : Set U64) (s : S) : Prop where
  act : L.actionW s = 0#u64
  nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM
  cA : L.cscW s ∈ Ac
  run : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))) →
    (L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) ∧
    (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64

/-- **`SActA` with a guest-run current thread allowed** (A64 P6 guest-A A3): a pending switch names neither the current
nor the idle thread, and the current thread is a TCB running, restarting, inactive, idle or in `runningVM`. -/
structure SActVmA (σ : Fl4SpecA64.State Unit) : Prop where
  f1 : ∀ u, σ.schedulerAction = .switchThread u → u ≠ σ.curThread ∧ u ≠ σ.idleThread
  f2 : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
    (x.tcbState = .running ∨ x.tcbState = .restart ∨ x.tcbState = .inactive ∨ x.tcbState = .idleThreadState ∨
      x.tcbState = .ext .runningVM)

theorem SActA.toVm {σ : Fl4SpecA64.State Unit} (h : SActA σ) : SActVmA σ where
  f1 := h.f1
  f2 := by
    obtain ⟨x, hx, hs⟩ := h.f2
    exact ⟨x, hx, by tauto⟩

theorem SActVmA.congr {σ σ' : Fl4SpecA64.State Unit} (h : SActVmA σ) (hk : σ'.kheap = σ.kheap)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) : SActVmA σ' where
  f1 := fun u e => by rw [ha] at e; rw [hc, hi]; exact h.f1 u e
  f2 := by rw [hk, hc]; exact h.f2


/-- **The entry facts a budget charge reads, without `nvm`** (`ChargeEntryA` for a current thread that may be in
`TS_RUNNING_VM`): the action is `resume`, the current SC is active, a runnable current thread has the current SC as its SC
and is in no release queue. -/
structure ChargeEntryVmA (st : machine.Store S) [L : LawfulStore st] (Ac : Set U64) (s : S) : Prop where
  act : L.actionW s = 0#u64
  cA : L.cscW s ∈ Ac
  run : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))) →
    (L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) ∧
    (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64

theorem ChargeEntryA.toVm {Ac : Set U64} {s : S} (h : ChargeEntryA st Ac s) : ChargeEntryVmA st Ac s :=
  ⟨h.act, h.cA, h.run⟩

set_option maxHeartbeats 2000000 in
/-- **`update_timestamp` keeps the record at a guest-run current thread** (module docstring). -/
theorem JStage3A.timestampVmA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄) :
    sched.update_timestamp st ar s a ⦃ r => ∃ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 r.2 σ1 m ∧
      (σ1.kheap = σ.kheap ∧ σ1.schedulerAction = σ.schedulerAction ∧ σ1.curThread = σ.curThread ∧
        σ1.idleThread = σ.idleThread) ∧
      ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧ ActIdleA σ1 ∧ Clock r.2 σ1.machineState ∧
      (ChargeEntryVmA st Ac s → ChargeEntryVmA st Ac r.1) ∧
      (L.curW r.1 = L.curW s ∧ L.mem r.1 (stA (L.curW s)) = L.mem s (stA (L.curW s))) ⦄ := by
  have J0 := J.arSwapA (AR' := fun _ _ => True) trivial
  have E0 := J0.yieldQueueA
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (update_timestamp_refinesA E0 a P hClock hnd V C CI R Act)
    (update_timestamp_wordsA E0.sched.toSchedSRN a P hClock)) hAr)
    (J0.toBA.timestampBA (fun b hb => hvp b (hb.imp (ptw_mono utVsPtA_sub) id)) P hClock hnd V C hNow
      (CurEntryGA.of_cur CI R J.sr.inv)
      (by
        refine WP.spec_mono (WP.spec_and hAr hAr) ?_
        intro _ _; trivial))) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨⟨τ, hτ, E1, hCl, V1, CI1, R1, Act1, -, -, F⟩, now, -, -, es⟩, har⟩, σT, memT, JT, FK, -, -, -⟩
  dsimp only at hτ E1 hCl F es har memT JT FK ⊢
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [hτ] at eτ
  have eτ' : τ = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have mem : ((), τ) ∈ (updateTimeStamp (Z := Unit) σ).1 := by
    rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, hτ]
    exact Set.mem_singleton _
  have kh : τ.kheap = σ.kheap := by rw [eτ']; rfl
  have um : τ.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [eτ']; rfl
  have irqN : τ.interruptIrqNode = σ.interruptIrqNode := by rw [eτ']; rfl
  have cdt : τ.cdt = σ.cdt := by rw [eτ']; rfl
  have orig : τ.isOriginalCap = σ.isOriginalCap := by rw [eτ']; rfl
  have HS : SpecSchedA σ τ :=
    { kh := fun q => Or.inl (by rw [kh])
      irqS := by rw [eτ']; rfl
      irqN := irqN
      asid := by rw [eτ']; rfl
      vcur := by rw [eτ']; rfl
      cdt := cdt
      orig := orig }
  have SSm : SchedSameA σ { τ with curTime := σ.curTime, consumedTime := σ.consumedTime } :=
    { kh := fun q ko _ => by rw [kh]
      cur := by rw [eτ']; rfl
      idle := by rw [eτ']; rfl
      csc := by rw [eτ']; rfl
      rq := by rw [eτ']; rfl
      rls := by rw [eτ']; rfl
      time := rfl
      cons := rfl }
  have SSz : SSzA σ τ := fun q y k h => ⟨y, by rw [← kh]; exact h⟩
  -- the two node words
  have hc0 := J.sq.cur
  have nd := J.sq.nodes _ hc0
  have d48 : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
  have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
  have v48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have v40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have a48 := nodeAt_aligned nd d48 (by rw [v48])
  have a40 := nodeAt_aligned nd d40 (by rw [v40])
  obtain ⟨tA, etA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CUR_TIME := ⟨_, rfl⟩
  obtain ⟨cA, ecA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CONSUMED := ⟨_, rfl⟩
  rw [← etA] at a48
  rw [← ecA] at a40
  obtain ⟨used, es'⟩ : ∃ used, s' = L.wr (L.wr s tA now) cA used := by
    have es2 : s' = L.wr (L.wr s tA now) cA (wa (L.mem s (L.nodeA s layout.node.CONSUMED))
        (core.num.U64.wrapping_sub now (L.curTime s))) := by
      rw [etA, ecA]; exact es
    exact ⟨_, es2⟩
  have hw : WritesIn st s s' (fun b => b = tA ∨ b = cA) := by
    rw [es']
    exact (writesIn_wr (st := st) (s := s) (v := now) a48).trans (writesIn_wr (st := st) (v := used) a40)
  have kb : L.ksb s' = L.ksb s := hw.1
  have cpu : L.cpu s' = L.cpu s := hw.2.1
  have tv : tA.val = L.nodeBase s (L.cpu s) + 48 := by rw [etA, nodeAt_val nd d48, v48]
  have cv : cA.val = L.nodeBase s (L.cpu s) + 40 := by rw [ecA, nodeAt_val nd d40, v40]
  have hnb : L.nodeBase s (L.cpu s) = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 := rfl
  have memk : ∀ b : U64, Aligned b → b.val ≠ tA.val → b.val ≠ cA.val → L.mem s' b = L.mem s b := fun b hb n1 n2 =>
    hw.mem_eq hb (fun h => h.elim (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e])))
  have hcpu128 : (L.cpu s).val < 128 := by
    obtain ⟨k, -, hk, h⟩ := J.j.1.csN
    have := (h _).1 hc0
    omega
  -- the words written are node words, in no object
  have hblk := BXI.blk J.sys.ent.bxi
  have Lc := LvC.of_blk hblk
  have inKs : ∀ b : U64, (b = tA ∨ b = cA) → (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 := by
    rintro b (e | e) <;> rw [e]
    · rw [tv, hnb]; omega
    · rw [cv, hnb]; omega
  have inKs2 : ∀ b : U64, (b = tA ∨ b = cA) → (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 ∧
      (b.val - (L.ksb s).val - 223488) % 4288 ≠ 120 ∧ (b.val - (L.ksb s).val - 223488) % 4288 ≠ 128 := by
    rintro b (e | e) <;> rw [e]
    · rw [tv, hnb]; refine ⟨by omega, by omega, by omega, by omega⟩
    · rw [cv, hnb]; refine ⟨by omega, by omega, by omega, by omega⟩
  have offT : ∀ b : U64, (b = tA ∨ b = cA) → ∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    have d := nd.disj t ht
    have g := inKs b hb
    rcases hb with e | e <;> rw [e]
    · rw [tv]; unfold LawfulStore.nodeBase at d ⊢; omega
    · rw [cv]; unfold LawfulStore.nodeBase at d ⊢; omega
  have offK : ∀ q k, H q = some k → (∀ y, k ≠ .other y) → ∀ b : U64, q.val ≤ b.val → b.val < q.val + 2 ^ k.bits →
      ¬ (b = tA ∨ b = cA) := by
    intro q k hq ne b h1 h2 hb
    have g := inKs b hb
    rcases J.ko.1 q k hq ne with g' | g' <;> omega
  have offW : ∀ b : U64, Aligned b → ¬ (b = tA ∨ b = cA) → L.mem s' b = L.mem s b := fun b hb n => hw.mem_eq hb n
  have wS : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) :=
    hw.mono fun b hb => Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (inKs2 b hb))))))
  have osk : OSKeep st OS s s' := J.osKeep_stepA wS
  have tcbK : ∀ t ∈ Z.T, ∀ b : U64, Aligned b → t.val ≤ b.val → b.val < t.val + 4096 → L.mem s' b = L.mem s b := by
    intro t ht b hb h1 h2
    have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    refine offW b hb (fun h => ?_)
    rcases offT b h t htH with g | g <;> omega
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K h1 h2
    have f := (J.sr.core.tcbs t ht).fits
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact tcbK t ht _ (tAl t ht K h1 h2) (by omega) (by omega)
  -- the system invariants
  have hN1 : L.wr s tA now = L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now := by rw [etA]
  have e2 : s' = L.wr (L.wr s tA now) (L.nodeAt (L.wr s tA now) (L.cpu (L.wr s tA now)) layout.node.CONSUMED)
      used := by
    rw [es', L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), ← ecA]
  have lf48 : LowFree layout.node.CUR_TIME.val := by rw [v48]; unfold LowFree; omega
  have lf40 : LowFree layout.node.CONSUMED.val := by rw [v40]; unfold LowFree; omega
  have bx1 := nodew_bxc (o := layout.node.CUR_TIME) (v := now) J.sys.ent.bxi lf48 (by rw [v48]; omega)
    (by rw [v48]; omega)
  rw [← hN1] at bx1
  have bx2 := nodew_bxc (o := layout.node.CONSUMED) (v := used) bx1.1.1 lf40 (by rw [v40]; omega)
    (by rw [v40]; omega)
  rw [← e2] at bx2
  have blk2 := BXI.blk bx2.1.1
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨-, hB, hX, hSg, -⟩ := J.sys.ent.bxi
    have n1 := node_bx (o := layout.node.CUR_TIME) (v := now) J.sq hB hX hSg lf48 (by rw [v48]; omega)
      (by rw [v48]; omega)
    rw [← hN1] at n1
    obtain ⟨q1, hB1, hX1, hSg1, -⟩ := n1
    have n2 := node_bx (o := layout.node.CONSUMED) (v := used) q1 hB1 hX1 hSg1 lf40 (by rw [v40]; omega)
      (by rw [v40]; omega)
    rw [← e2] at n2
    exact n2.1
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  have dfw : ∀ b : U64, (b = tA ∨ b = cA) →
      ∃ c ∈ Z.Cs, ∃ o : U64, o.val < 4288 ∧ o.val ≠ 88 ∧ o.val ≠ 8 ∧ b = L.nodeAt s c o := by
    rintro b (e | e)
    · exact ⟨_, hc0, _, d48, by rw [v48]; omega, by rw [v48]; omega, e.trans etA⟩
    · exact ⟨_, hc0, _, d40, by rw [v40]; omega, by rw [v40]; omega, e.trans ecA⟩
  have d : DF st H Z.Cs (L.curW s) ∅ s s' := by
    refine ⟨hw.mono fun b hb => ?_, (LvF.ofCwN Lc hw fun b _ hb => ?_).mono (LvF.none_le _)⟩
    · obtain ⟨c, hc, o, o1, o2, -, e⟩ := dfw b hb
      exact Or.inl (Or.inr (Or.inl ⟨c, hc, o, o1, o2, e⟩))
    · obtain ⟨c, hc, o, o1, o2, o3, e⟩ := dfw b hb
      exact Or.inr ⟨c, hc, o, o1, o2, o3, s, rfl, e⟩
  have lvf : LvF st H.tcbs Z.Cs H.replies H.scs H.ntfns LvX.none s s' := by
    refine LvF.ofCwN Lc hw fun b _ hb => ?_
    obtain ⟨c, hc, o, o1, o2, o3, e⟩ := dfw b hb
    exact Or.inr ⟨c, hc, o, o1, o2, o3, s, rfl, e⟩
  obtain ⟨sysl2, Y2⟩ : SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' := by
    have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
    obtain ⟨Q, R, q⟩ := J.sys.ent.bxi.blk.1
    have hSg := J.sys.ent.bxi.blk.2.2.2.2
    refine SysL.dfT (Bw := fun _ => False) J.sys.ent.heap hO J.sys.ent.bxi (Or.inr lvf) hKo (fun _ h => h.elim)
      (fun _ _ _ _ _ h => h) J.sys.sysl J.symL (DFB.ofDF d)
      (J.sys.sysl.ipc.keep (IbK.of_w q.tcbs d.w fun y hy hb => ?_))
    rcases hb with hk | ⟨o, -, hl, h8, e⟩
    · exact ib_not_kw8 q (fun c hc => absurd hc (Set.notMem_empty c)) hSg.sub
        (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)
    · exact ib_not_ks q hSg hy (by omega) h8 e

  -- the record without `SysL` is the shared module's, at the same spec outcome
  have eT : σT = τ := by
    have e : (updateTimeStamp (Z := Unit) σ).1 = {((), τ)} := by
      rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, hτ]
    rw [e] at memT
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 memT)).2
  rw [eT] at JT FK
  have X := utBA_extraA J0 JT kh
  have sv : SchedValidA τ := J.schedValid.congr SSm.rq SSm.rls (by rw [eτ']; rfl) SSm.cur SSm.idle SSm.csc
    (fun q y k h => by rw [kh]; exact h) (fun t y h => ⟨y, by rw [kh]; exact h, rfl⟩)
    (fun t y h => ⟨y, by rw [← kh]; exact h, rfl, rfl⟩)
  have K6 := utRec6_keepA J (s' := s') (σ' := τ) (fun u hu => osk.capA hu) kh
    (fun v hv o ho h8 => by
      obtain ⟨-, -, al, out, -⟩ := utVc_wordA J hv ho h8
      refine offW _ al (fun h => ?_)
      have := inKs _ h
      omega)
    (fun t ht K hK => by
      rcases hK with rfl | rfl <;> exact tK t ht _ (by simp) (by simp))
  have J2 := JT.toJA sysl2 X.1 X.2.1 (heapWin := J.heapWin) (coresAll := J.coresAll)
    (utWin := K6.1) (devWin := J.devWin.keepA fun u hu => osk.capA hu) (vcBack := K6.2.1) (runBack := K6.2.2.1) (vcSnap := K6.2.2.2.1) (vcOS := J.vcOS)
    (userFr := K6.2.2.2.2) (frTh := J.frTh.keepA (fun u hu => osk.capA hu) fun _ _ e => e) (bfSpec := J.bfSpec)
    (ptCapIn := fun y hy q asid va h => J.ptCapIn y hy q asid va ((osk.capA (J.j5.2.1 y hy)).symm.trans h))
    (symL := Y2)
    (fhOK := fun t ht => by
      rw [osk.capA (J.j5.2.1 _ (isSlot_fhA ((J.sr.thT t).2 ht)))]
      exact J.fhOK t ht)
    (vfh := J.vfh.keepW (th := Z.th) (fun t ht => (J.sr.thT t).2 ht) fun y hy => osk.capA (J.j5.2.1 y hy))
    (zwf := J.zwf.keepW fun y hy => osk.capA (J.j5.2.1 y hy))
    (schedValid := sv)
  have entK : (ChargeEntryVmA st Ac s → ChargeEntryVmA st Ac s') ∧
      (L.curW s' = L.curW s ∧ L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s))) := by
    have nodeK : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
        L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
      intro o h1 h2 h3 h4
      rw [cpu, nodeAt_of_ksb kb]
      have ev := nodeAt_val nd h1
      exact memk _ (nodeAt_aligned nd h1 h2) (by omega) (by omega)
    have eC : L.curW s' = L.curW s := by
      unfold LawfulStore.curW
      exact nodeK _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
        (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    have eA : L.actionW s' = L.actionW s := by
      unfold LawfulStore.actionW
      exact nodeK _ (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)
    have eS : L.cscW s' = L.cscW s := by
      unfold LawfulStore.cscW LawfulStore.nodeA
      exact nodeK _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
        (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    have htZ : L.curW s ∈ Z.T := J.sr.curT
    have est : L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
      rw [stA_eq]; exact tK _ htZ _ (by simp) (by simp)
    have esc : L.mem s' (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
      rw [scA_eq]; exact tK _ htZ _ (by simp) (by simp)
    have eq' : L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
      rw [inqA_eq]; exact tK _ htZ _ (by simp) (by simp)
    refine ⟨fun En => ?_, eC, est⟩
    refine ⟨by rw [eA]; exact En.act, by rw [eS]; exact En.cA, ?_⟩
    rw [eC, est, esc, eq', eS]
    exact En.run
  exact ⟨τ, hτ, J2.arSwapA har, FK, V1, CI1, R1, Act1, hCl, entK.1, entK.2⟩

set_option maxHeartbeats 2000000 in
/-- **`update_timestamp` keeps the record** (module docstring). -/
theorem JStage3A.timestampA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄) :
    sched.update_timestamp st ar s a ⦃ r => ∃ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 r.2 σ1 m ∧
      SActA σ1 ∧ (∀ u, σ1.schedulerAction ≠ .switchThread u) ∧
      ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧ ActIdleA σ1 ∧ Clock r.2 σ1.machineState ∧
      (ChargeEntryA st Ac s → ChargeEntryA st Ac r.1) ⦄ := by
  refine WP.spec_mono (J.timestampVmA hvp P hClock hnd V C CI R Act hNow hAr) ?_
  rintro ⟨s', a'⟩ ⟨σ1, e1, J1, ⟨kh, ha, hc, hi⟩, V1, CI1, R1, Act1, Cl1, Ent1, ⟨eC, est⟩⟩
  refine ⟨σ1, e1, J1, sact.congr kh ha hc hi, fun u => by rw [ha]; exact noSwitch u, V1, CI1, R1, Act1, Cl1,
    fun En => ?_⟩
  have E1 := Ent1 En.toVm
  exact ⟨E1.act, by rw [eC, est]; exact En.nvm, E1.cA, E1.run⟩

/-- The record at some ready queues and current-owner projections. -/
def JStage3QA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA)
    (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (nA : U64) (m : McState)
    (s : S) (a : A) (σ : State Unit) : Prop :=
  ∃ Q Rl curOf curScOf, JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb
    Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m

theorem JStage3A.toQA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m) :
    JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m s a σ :=
  ⟨Z.Q, Z.R, Z.curOf, Z.curScOf, J⟩

/-- **A sufficient head refill: `check_budget` is `true` and changes nothing**, on both sides. -/
theorem budgetSuffA {s : S} {a : A} {σ : State Unit}
    (dec : (do
      let sc ← sched.cur_sc st s
      let c ← sched.consumed st s
      sporadic.sufficient st ar s a sc c) = ok true)
    (spec : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(true, σ)}, False))
    (hnd : numDomains = 1) :
    sched.check_budget st ar s a = ok (true, s, a) ∧ fl4CheckBudget (Z := Unit) σ = ({(true, σ)}, False) := by
  refine ⟨?_, ?_⟩
  · unfold sched.check_budget
    rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok]
    rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok] at dec
    rw [dec, bind_ok]
    simp only [↓reduceIte, is_cur_domain_expired_eqA, bind_ok]
    rfl
  · unfold fl4CheckBudget
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec, if_pos rfl, nd_gets_bindSc]
    simp [Fl4Spec.NonDet.gets, Fl4Spec.NonDet.pure, isCurDomainExpired, hnd]

set_option maxHeartbeats 1000000 in
/-- **`syscall.budget_ok` keeps the record** (module docstring). -/
theorem JStage3A.budgetOkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a') (hEnt : ChargeEntryA st Ac s)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget_restart st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ, fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ := by
  unfold syscall.budget_ok
  obtain ⟨⟨s1, a1⟩, hu, σ1, e1, J1, -, -, V1, CI1, R1, Act1, Cl1, Ent1⟩ :=
    spec_existsA (J.timestampA sact noSwitch hvp P hClock hnd V C CI R Act hNow hAr)
  rw [hu, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨b, dec, spec, -⟩ := spec_existsA
    (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a1 (hmb a1))
  have lift' : ∀ (r : Bool) (τ : State Unit), fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r, τ)}, False) →
      fl4BudgetOk (Z := Unit) σ = ({(r, τ)}, False) := fun r τ h => by
    unfold fl4BudgetOk
    rw [nd_bind_oneSc e1]
    exact h
  cases b
  · refine WP.spec_mono (hCharge s1 a1 σ1 hu e1 J1 (Ent1 hEnt) V1 CI1 R1 Act1 Cl1 spec) ?_
    rintro r ⟨τ, h, Q⟩
    exact ⟨τ, lift' _ _ h, Q⟩
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    unfold sched.check_budget_restart
    rw [code, bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (sched.cur_thread.spec s1) ?_
    intro t _
    simp only [↓reduceIte, WP.spec_ok]
    obtain ⟨x, hk⟩ := J1.sinv.curTcb
    refine ⟨σ1, lift' _ _ ?_, J1.toQA⟩
    unfold fl4CheckBudgetRestart
    rw [nd_bind_oneSc cb, nd_gets_bindSc, nd_bind_oneSc (show getThreadState (Z := Unit) σ1.curThread σ1 =
      ({(x.tcbState, σ1)}, False) from threadGet_eqSc _ hk)]
    simp only [Fl4Spec.NonDet.when, not_true_eq_false, false_and, ↓reduceIte]
    exact (nd_pure_bindSc () (fun _ => pure true) σ1).trans rfl

set_option maxHeartbeats 1000000 in
/-- **The interrupt entry's budget prefix (`update_timestamp`, `check_budget`) keeps the record.** -/
theorem JStage3A.irqBudgetA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a') (hEnt : ChargeEntryA st Ac s)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r => ∃ τ,
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ := by
  obtain ⟨⟨s1, a1⟩, hu, σ1, e1, J1, -, -, V1, CI1, R1, Act1, Cl1, Ent1⟩ :=
    spec_existsA (J.timestampA sact noSwitch hvp P hClock hnd V C CI R Act hNow hAr)
  rw [hu, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨b, dec, spec, -⟩ := spec_existsA
    (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a1 (hmb a1))
  cases b
  · refine WP.spec_mono (hCharge s1 a1 σ1 hu e1 J1 (Ent1 hEnt) V1 CI1 R1 Act1 Cl1 spec) ?_
    rintro r ⟨τ, h, Q⟩
    exact ⟨τ, by rw [nd_bind_oneSc e1]; exact h, Q⟩
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    rw [code, WP.spec_ok]
    exact ⟨σ1, by rw [nd_bind_oneSc e1]; exact cb, J1.toQA⟩

end

end

end Fl4ProofsA64.P3
