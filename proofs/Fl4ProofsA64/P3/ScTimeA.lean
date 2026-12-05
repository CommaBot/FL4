import Fl4ProofsA64.P3.ScCfgFinishA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.ScYieldQueueA
import Fl4SpecA64.Ext.Timestamp

/-!
AArch64 entry timestamp. [P] `NowAgreeA` relates the raw counter
observation and successor architecture state. [J] `ValidMachineTimeA`
relates the recorded timestamp to the latest sample. [J] `CounterStepA`
orders the next raw sample in the current counter epoch.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

abbrev rawNextA (ms : MachineState) : Ticks := fl4RawCounterOracle (ms.timeState + 1)
abbrev rawStateA (ms : MachineState) : MachineState :=
  { ms with timeState := ms.timeState + 1, lastMachineTime := rawNextA ms }

/-- [P] The raw architecture observation supplies the sample and advances
the clock relation by exactly one read. -/
def NowAgreeA (ar : machine.Arch A) (Clock : A → MachineState → Prop) : Prop :=
  ∀ a ms, Clock a ms → ar.now a ⦃ r => r.1.bv = rawNextA ms ∧ Clock r.2 (rawStateA ms) ⦄

/-- [J] Current time is bounded by the last observation. The next read
consumes a separate same-epoch fact; it immediately re-establishes this one. -/
def ValidMachineTimeA (σ : State Unit) : Prop := σ.curTime ≤ σ.machineState.lastMachineTime

/-- [J] On this verified clock step the raw sample stays in the same epoch. -/
def CounterStepA (σ : State Unit) : Prop := σ.machineState.lastMachineTime ≤ rawNextA σ.machineState

theorem fl4DoReadRawCounterA (σ : State Unit) :
    doMachineOp fl4ReadRawCounter σ =
      ({(rawNextA σ.machineState, { σ with machineState := rawStateA σ.machineState })}, False) := by
  unfold doMachineOp
  rw [nd_gets_bindSc]
  have sel : NonDet.selectF (fl4ReadRawCounter σ.machineState) σ =
      ({((rawNextA σ.machineState, rawStateA σ.machineState), σ)}, False) := selectF_oneA _ _
  rw [nd_bind_oneSc sel]
  dsimp only
  rw [nd_modify_bindA]
  rfl

theorem fl4UpdateTimestamp_eqA (σ : State Unit) :
    fl4UpdateTimestamp σ =
      ({((), fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState })}, False) := by
  unfold fl4UpdateTimestamp
  rw [nd_bind_oneSc (fl4DoReadRawCounterA σ)]
  rfl

theorem fl4UpdateTimestamp_eq_l4vA (σ : State Unit) (hnd : numDomains = 1)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState) :
    fl4UpdateTimestamp σ = updateTimeStamp σ := by
  have hm : (doMachineOp (Z := Unit) getCurrentTime) σ =
      ({(rawNextA σ.machineState, { σ with machineState := rawStateA σ.machineState })}, False) := by
    have e := fl4DoReadRawCounterA σ
    unfold doMachineOp at e ⊢
    rw [nd_gets_bindSc] at e ⊢
    rwa [← hNow]
  unfold updateTimeStamp
  rw [fl4UpdateTimestamp_eqA, nd_gets_bindSc, nd_bind_oneSc hm, nd_pure_bindSc,
    nd_modify_bindA, nd_modify_bindA, nd_gets_bindSc]
  simp [NonDet.when, fl4TimestampState, hnd]
  rfl

private theorem timeReadyMonoA {a b : Ticks} (h : a ≤ b) (r : Refill)
    (hr : refillReady a r = true) : refillReady b r = true :=
  decide_eq_true (BitVec.le_trans (of_decide_eq_true hr) h)

theorem RdA.timeMonoA {σ τ : State Unit} (R : RdA σ) (hk : τ.kheap = σ.kheap)
    (hq : τ.releaseQueue = σ.releaseQueue) (h : σ.curTime ≤ τ.curTime) : RdA τ := by
  intro u x hu hs z p y n hz hp hy ha hnr
  rw [hk] at hu hz hy
  rw [hq] at hnr
  have e := R u x hu hs z p y n hz hp hy ha hnr
  exact ⟨timeReadyMonoA h _ e.1, e.2⟩

theorem timestampOffsetA (σ : State Unit) (I : CurInvA σ) (R : OffReadyA σ)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ) :
    OffReadyA (fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState }) := by
  let now := rawNextA σ.machineState
  have hn : σ.curTime ≤ now := BitVec.le_trans V C
  intro y n hy
  change σ.kheap σ.curSc = some (.schedContext y n) at hy
  have hSum := R y n hy
  change (refillHd y).rTime.toNat + (σ.consumedTime + (now - σ.curTime)).toNat ≤ now.toNat
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hn]
  have hnat := BitVec.le_def.1 hn
  have hSize := now.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem clockNodeWordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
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

/-- A single-domain timestamp performs two node writes and returns the
architecture state advanced by the raw observation. -/
theorem update_timestamp_wordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (a : A)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState) :
    sched.update_timestamp st ar s a ⦃ r =>
      ∃ now, now.bv = rawNextA σ.machineState ∧ Clock r.2 (rawStateA σ.machineState) ∧
        r.1 = L.wr (L.wr s (L.nodeA s layout.node.CUR_TIME) now) (L.nodeA s layout.node.CONSUMED)
          (core.num.U64.wrapping_add (L.mem s (L.nodeA s layout.node.CONSUMED))
            (core.num.U64.wrapping_sub now (L.curTime s))) ⦄ := by
  obtain ⟨alT, alC, ne⟩ := clockNodeWordsA H
  have ep : sched.cur_time st s = ok (L.curTime s) := by
    unfold sched.cur_time LawfulStore.curTime LawfulStore.nodeA
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
  unfold sched.update_timestamp
  rw [ep, bind_ok]
  refine WP.spec_bind (P a σ.machineState hClock) ?_
  rintro ⟨now, a1⟩ ⟨hn, hcl⟩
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
  exact ⟨now, hn, hcl, by rw [addr]⟩

set_option maxHeartbeats 800000 in
theorem update_timestamp_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState) (hnd : numDomains = 1)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (I : CurInvA σ) (R : OffReadyA σ) (Ac : ActIdleA σ) :
    sched.update_timestamp st ar s a ⦃ r => ∃ τ,
      fl4UpdateTimestamp σ = ({((), τ)}, False) ∧ YieldQueueRelA (st := st) Z m κ r.1 τ ∧
      Clock r.2 τ.machineState ∧ ValidMachineTimeA τ ∧
      CurInvA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧
      τ.curTime = rawNextA σ.machineState ∧ τ.consumedTime = σ.consumedTime + (τ.curTime - σ.curTime) ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  let H := E.sched.toSchedSRN
  refine WP.spec_mono (update_timestamp_wordsA H a P hClock) ?_
  rintro ⟨s', a'⟩ ⟨now, hNow, hCl, hS⟩
  change s' = _ at hS
  subst s'
  let tAddr := L.nodeA s layout.node.CUR_TIME
  let cAddr := L.nodeA s layout.node.CONSUMED
  let used := core.num.U64.wrapping_add (L.mem s cAddr) (core.num.U64.wrapping_sub now (L.curTime s))
  let s1 := L.wr s tAddr now
  let s2 := L.wr s1 cAddr used
  let τ := fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState }
  obtain ⟨alT, alC, ne⟩ := clockNodeWordsA H
  have nv := fun e : tAddr.val = cAddr.val => ne (UScalar.eq_of_val_eq e)
  have w : WritesIn st s s2 (fun b => b = tAddr ∨ b = cAddr) :=
    (writesIn_wr (st := st) (s := s) (v := now) alT).trans (writesIn_wr (st := st) (s := s1) (v := used) alC)
  have oT : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have oC : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  obtain ⟨nk, gK, tK⟩ := H.keepNodeWordsA (Offsets := fun o => o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED)
    w (fun o h => by rcases h with rfl | rfl <;> simp [oT, oC])
    (fun b h => Or.inr (h.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)))
  have nK (c : U64) (hc : c ∈ Z.Cs) (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0)
      (h40 : o.val ≠ 40) (h48 : o.val ≠ 48) :=
    nk c hc o ho h8 (fun k h => by rcases h with rfl | rfl; rwa [oT]; rwa [oC])
  have tw (t : U64) (ht : t ∈ Z.T) (o : U64)
      (ho : o = 3520#u64 ∨ o = 3448#u64 ∨ o = 3432#u64 ∨ o = 3464#u64 ∨
        o = 3592#u64 ∨ o = 3480#u64 ∨ o = 3488#u64) :
      L.mem s2 (core.num.U64.wrapping_add t o) = L.mem s (core.num.U64.wrapping_add t o) := by
    refine tK t ht o ?_ ?_ <;> rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have keepSC : ∀ b, Aligned b → ScFootA Z.C m σ b → L.mem s2 b = L.mem s b := by
    intro b hb hf
    refine w.mem_eq hb ?_
    rintro (rfl | rfl)
    · have he := H.node_in H.sch.cpuCs (o := layout.node.CUR_TIME) (by rw [oT]; decide)
      have hh := H.scp.ks_out hf
      change _ ≤ tAddr.val ∧ tAddr.val < _ at he
      omega
    · have he := H.node_in H.sch.cpuCs (o := layout.node.CONSUMED) (by rw [oC]; decide)
      have hh := H.scp.ks_out hf
      change _ ≤ cAddr.val ∧ cAddr.val < _ at he
      omega
  have hcore : SchedCoreA st Z.T Z.Cs s2 Z.Q Z.R :=
    H.core.agree w.1 (fun t ht => ⟨tw t ht 3480#u64 (by simp), tw t ht 3488#u64 (by simp)⟩)
      (fun c hc o ho h8 hne => nK c hc o ho h8 (by omega) (by omega))
      (fun t ht => tw t ht 3592#u64 (by simp)) (fun t ht => tw t ht 3520#u64 (by simp))
      (fun t ht => tw t ht 3448#u64 (by simp))
  have hS2 := H.rebuildNodeTimeA (Q' := Z.Q) (R' := Z.R) (σ' := τ) (κ' := κ) w.1 w.2.1
    (fun c hc o h1 h2 _ h40 h48 _ => nK c hc o (by omega) h2 h40 h48)
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> decide) (by rcases hK with rfl | rfl <;> decide))
    (fun t ht K hK => tw t ht K (by rcases hK with rfl | rfl | rfl <;> simp))
    (H.scr.frame keepSC (fun _ _ => rfl)) (ScPlacedA.of_kheap H.scp (fun _ _ => rfl))
    (fun t ht x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by obtain ⟨x, hx, e⟩ := H.sch.tcb t ht; rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]; exact ⟨x, hx, e⟩)
    (fun t ht => by rw [scA_eq, tw t ht 3464#u64 (by simp), ← scA_eq]; exact H.rest.scMem t ht)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [τ, fl4TimestampState, hnd]⟩
    (by
      change rawNextA σ.machineState = (L.mem s2 tAddr).bv
      rw [L.mem_wr_ne alC alT (fun e => nv e.symm), L.mem_wr_same alT, hNow])
    (by
      change σ.consumedTime + (rawNextA σ.machineState - σ.curTime) = (L.mem s2 cAddr).bv
      rw [L.mem_wr_same alC]
      unfold used
      rw [core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq, hNow, H.rest.consumed, H.sch.time]
      rfl)
    (by
      change σ.reprogramTimer = _
      have e : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
      rw [nK _ H.sch.cpuCs layout.node.REPROGRAM
        (by rw [e] <;> decide) (by rw [e] <;> decide) (by rw [e] <;> decide) (by rw [e] <;> decide)]
      exact H.rest.repr)
    (by
      change σ.schedulerAction = _
      have e : layout.node.SCHED_ACTION.val = 16 := by unfold layout.node.SCHED_ACTION; rfl
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION
        (by rw [e] <;> decide) (by rw [e] <;> decide) (by rw [e] <;> decide) (by rw [e] <;> decide)]
      exact H.sch.act)
    H.actOn (H.inv.of_kheap rfl rfl) hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun c hc => (keepSC _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2).trans (H.scCore c hc))
  have M : MFrA (st := st) Z m s s2 σ τ := by
    refine MFrA.ofParts (w.mono (fun b h => Or.inr (Or.inl ?_))) (SKeepA.of_kheap rfl) (SSzA.of_kheap rfl)
    rcases h with rfl | rfl
    · exact H.node_sks H.sch.cpuCs (by rw [oT]; decide)
    · exact H.node_sks H.sch.cpuCs (by rw [oC]; decide)
  obtain ⟨S2, M2, Y2⟩ := yieldQueueFrameA E.sched E.states E.mcp E.links (show τ.kheap = σ.kheap from rfl) M.wr
  have rd : RdA τ := E.sched.rd.timeMonoA rfl rfl (BitVec.le_trans V C)
  exact ⟨τ, fl4UpdateTimestamp_eqA σ, ⟨⟨hS2, rd⟩, S2, M2, Y2⟩, hCl, BitVec.le_refl _,
    I.congr rfl rfl rfl rfl, timestampOffsetA σ I R V C, Ac, rfl, rfl, M⟩

end

end Fl4ProofsA64.P3.Sched
