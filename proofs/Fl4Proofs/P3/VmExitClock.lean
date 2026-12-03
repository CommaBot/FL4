/-
# VCPU check between timestamp and budget charge

The unstalled exit updates the clock, then runs `vcpu.check` before
`check_budget`. The concrete check stays outside the two scheduler
clock words. The abstract check commutes with those clock changes
and preserves the entry conditions needed by the charge.

`VmEptState.checkTimestampHole` uses `ValidMachineTime` [J],
`Sched.OffReady` [J], and the existing `MachPlat` [P] clock agreement.
-/
import Fl4Proofs.P3.VmCheck
import Fl4Proofs.P3.VmOracle
import Fl4Proofs.P3.XTopJointEntryInv29
import Fl4Proofs.P1.VcpuCheckInv
import Fl4Proofs.P3.XTopJointKEntryEv2
import Fl4Proofs.P2.AccessLvmFin
import Fl4Proofs.P2.AccessLvmDecodeR
import Fl4Proofs.P2.EntryVcpu
import Fl4Proofs.P2.ProgGenL35
import Fl4Proofs.P2.E2EVCut
import Fl4Proofs.P2.E2EPU2P
import Fl4Proofs.P1.FastVmDecline
import Fl4Proofs.P1.LocalVmExit

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Fl4Spec Classical
open Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Sched Fl4Proofs.P3.Vs
open Fl4Proofs.P2

noncomputable section

set_option maxHeartbeats 4000000

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {A : Type} {arI : machine.Arch A} {AR : A → Cr3 → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
variable {Cs Ac D : Set U64} {Lst : U64 → List U64}
variable {s : S} {a : A} {σ : State Unit}

/-- Install the clock fields of an entry timestamp while preserving
the state produced by the intervening VCPU check. -/
private def VMEntryClock (clock : State Unit) (σ : State Unit) : State Unit :=
  { σ with
    curTime := clock.curTime
    consumedTime := clock.consumedTime
    machineState := { σ.machineState with
      timeState := clock.machineState.timeState
      lastMachineTime := clock.machineState.lastMachineTime } }

private theorem clock_updK (clock σ : State Unit) (p : ObjRef) (o : KernelObject) :
    updK (VMEntryClock clock σ) p o = VMEntryClock clock (updK σ p o) := rfl

private theorem clock_stsAct (clock σ : State Unit) (t : ObjRef) :
    stsAct (VMEntryClock clock σ) t = VMEntryClock clock (stsAct σ t) := by
  unfold stsAct
  by_cases h : t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true
  · have hc : t = (VMEntryClock clock σ).curThread ∧
        (VMEntryClock clock σ).schedulerAction = .resumeCurThread ∧
        ¬ schedulable t (VMEntryClock clock σ) = true := h
    simp only [if_pos hc, if_pos h]
    rfl
  · have hc : ¬ (t = (VMEntryClock clock σ).curThread ∧
        (VMEntryClock clock σ).schedulerAction = .resumeCurThread ∧
        ¬ schedulable t (VMEntryClock clock σ) = true) := h
    simp only [if_neg hc, if_neg h]

private theorem clock_repTail (clock σ : State Unit) (t : ObjRef) (x : Tcb) (mi badge : Word) :
    repTail (VMEntryClock clock σ) t x mi badge = VMEntryClock clock (repTail σ t x mi badge) := by
  simp only [repTail, clock_updK, clock_stsAct]

private theorem clock_jMrSt (clock σ : State Unit) (t : ObjRef) (x : Tcb)
    (buf : Option ObjRef) (ms : List Word) :
    jMrSt (VMEntryClock clock σ) t x buf ms = VMEntryClock clock (jMrSt σ t x buf ms) := by
  cases buf <;> rfl

/-- A report can update the TCB, VCPU and reply buffer but uses the
same heap and buffer addresses on either side of the timestamp. -/
private theorem clock_report {clock σ σ' : State Unit} {t : ObjRef} {x : Tcb} {badge : Word}
    (hk : σ.kheap t = some (.tcb x))
    (hal : ∀ r : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs r,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ)
    (h : vmReportF t badge σ = ({((), σ')}, False)) :
    vmReportF t badge (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) := by
  have hkt : (VMEntryClock clock σ).kheap t = some (.tcb x) := hk
  have hA (r : List Word) : ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs r,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) (VMEntryClock clock σ) := hal r
  have et : tcbVcpuOf (VMEntryClock clock σ) t = tcbVcpuOf σ t := rfl
  cases he : tcbVcpuOf σ t with
  | none =>
    rw [v3_vmReportF_none hk he badge (hal _)] at h
    rw [v3_vmReportF_none hkt (et.trans he) badge (hA _)]
    simp only [clock_repTail, clock_jMrSt]
    have e := congrArg Prod.snd (v3_out_eq h)
    dsimp only at e
    rw [← e]
  | some v =>
    obtain ⟨vs, hV⟩ := v3_tcbVcpuOf_some he
    have hV' : (VMEntryClock clock σ).kheap v = some (.archObj (.vcpu vs)) := hV
    rw [v3_vmReportF_some hk he hV badge (hal _)] at h
    rw [v3_vmReportF_some hkt (et.trans he) hV' badge (hA _)]
    have e := congrArg Prod.snd (v3_out_eq h)
    dsimp only at e
    rw [← e]
    split <;> simp only [clock_repTail, clock_updK, clock_jMrSt]

private theorem clock_noPend {clock σ : State Unit} {t : ObjRef} (h : NoPend σ t) :
    NoPend (VMEntryClock clock σ) t := h

private theorem clock_noAct {clock σ : State Unit} {x : Tcb} (h : NoAct σ x) :
    NoAct (VMEntryClock clock σ) x := h

/-- A non-pending check with an inactive or absent notification either
returns immediately or reports an unbound VCPU. -/
private theorem clock_check_noact {clock σ σ' : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .runningVM)
    (hnp : NoPend σ t) (hna : NoAct σ x)
    (hal : ∀ r : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs r,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ)
    (h : vmCheckF t σ = ({((), σ')}, False)) :
    vmCheckF t (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) := by
  have hk' : (VMEntryClock clock σ).kheap t = some (.tcb x) := hk
  have e : tcbVcpuOf (VMEntryClock clock σ) t = tcbVcpuOf σ t := rfl
  rw [v3_vmCheckF_noact hk hs hnp hna] at h
  rw [v3_vmCheckF_noact hk' hs (clock_noPend hnp) (clock_noAct hna), e]
  by_cases hvo : tcbVcpuOf σ t = none
  · simp only [NonDet.when, if_pos hvo] at h ⊢
    exact clock_report hk hal h
  · simp only [NonDet.when, if_neg hvo] at h ⊢
    change ({((), σ)}, False) = ({((), σ')}, False) at h
    have hσ := congrArg Prod.snd (v3_out_eq h)
    cases hσ
    rfl

private theorem clock_check_pending {clock σ σ' : State Unit} {t v : ObjRef}
    {x : Tcb} {vs : VcpuState}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .runningVM)
    (hvo : tcbVcpuOf σ t = some v) (hkv : σ.kheap v = some (.archObj (.vcpu vs)))
    (hp : vs.exit.pending = true)
    (hal : ∀ r : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs r,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ)
    (h : vmCheckF t σ = ({((), σ')}, False)) :
    vmCheckF t (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) := by
  have hk' : (VMEntryClock clock σ).kheap t = some (.tcb x) := hk
  have hvo' : tcbVcpuOf (VMEntryClock clock σ) t = some v := hvo
  have hkv' : (VMEntryClock clock σ).kheap v = some (.archObj (.vcpu vs)) := hkv
  rw [v3_vmCheckF_pend hk hs hvo hkv hp] at h
  rw [v3_vmCheckF_pend hk' hs hvo' hkv' hp]
  exact clock_report hk hal h

private theorem clock_check_active {clock σ σ' : State Unit} {t n : ObjRef}
    {x : Tcb} {y : Notification} {b : Badge}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .runningVM) (hnp : NoPend σ t)
    (hbn : x.tcbBoundNotification = some n) (hkn : σ.kheap n = some (.notification y))
    (hy : y.ntfnObj = .activeNtfn b)
    (hr : vmReportF t b (updK σ n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y))) =
      ({((), σ')}, False)) (hcur : σ'.curThread = t)
    (hal : ∀ r : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs r,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1)
        (updK σ n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y)))) :
    vmCheckF t (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) := by
  have hn : n ≠ t := fun e => by rw [e, hk] at hkn; cases hkn
  have hkr : (updK σ n (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y))).kheap t =
      some (.tcb x) := by simp [updK, Ne.symm hn, hk]
  have hk' : (VMEntryClock clock σ).kheap t = some (.tcb x) := hk
  have hkn' : (VMEntryClock clock σ).kheap n = some (.notification y) := hkn
  refine v3_vmCheckF_act hk' hs (clock_noPend hnp) hbn hkn' hy ?_ hcur
  rw [clock_updK]
  exact clock_report hkr hal hr

/-- The buffer agreement needed by the existing deterministic report
calculation. -/
private theorem JAtZB.reportBufAligned
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64}
    (ht : Z.th t = some .tcb) {x : Tcb} (hk : σ.kheap t.bv = some (.tcb x)) :
    ∀ ms : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs ms,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ := by
  have hBC := bufCover_of_frameCover (T := Z.T) B.bok B.fcov
  intro ms p hp q hq
  have hmr := (List.of_mem_zip hq).1
  simp at hmr
  have hm : BufMap Z.B ({ bv := p } : U64) p :=
    hBC t (B.thT t ht) x true p hk hp { bv := p } rfl
  exact ⟨bufAddr_aligned B.xtop.fin.1.2.ep hm _, buf_frame_of_ok B.bok hk hp _ (by omega)⟩

/-- The scheduler values and hardware fields read by the timestamp and
the budget proof across the intervening VCPU report. -/
private def exitCheckFields (σ : State Unit) :=
  (σ.curSc, σ.kheap σ.curSc, σ.releaseQueue, σ.curThread, σ.idleThread, σ.idleSc, σ.curTime,
    σ.consumedTime, σ.readyQueues, σ.archState, σ.interruptStates,
    { σ.machineState with underlyingMemory := fun _ => 0 })

private theorem exitCheckFields_updK (σ : State Unit) (p : ObjRef) (o : KernelObject)
    (hne : σ.curSc ≠ p) :
    exitCheckFields (updK σ p o) = exitCheckFields σ := by
  simp [exitCheckFields, updK, hne]

private theorem exitCheckFields_stsAct (σ : State Unit) (t : ObjRef) :
    exitCheckFields (stsAct σ t) = exitCheckFields σ := by
  unfold stsAct
  split <;> rfl

private theorem exitCheckFields_jMrSt (σ : State Unit) (t : ObjRef) (x : Tcb)
    (b : Option ObjRef) (ms : List Word) (hne : σ.curSc ≠ t) :
    exitCheckFields (jMrSt σ t x b ms) = exitCheckFields σ := by
  cases b <;> simp [exitCheckFields, jMrSt, Endp.mrState, Endp.mrStateN, setUm, updK, hne]

private theorem exitCheckFields_repTail (σ : State Unit) (t : ObjRef) (x : Tcb) (mi badge : Word)
    (hne : σ.curSc ≠ t) :
    exitCheckFields (repTail σ t x mi badge) = exitCheckFields σ := by
  unfold repTail
  rw [exitCheckFields_updK _ _ _ (by
    rw [stsAct_rec]
    exact hne)]
  rw [exitCheckFields_stsAct]
  repeat' rw [exitCheckFields_updK _ _ _ (by change σ.curSc ≠ t; exact hne)]

/-- A report returns the current thread to Running with the same active
scheduling context, so the state update keeps ResumeCurrentThread. -/
private theorem repTail_action {σ : State Unit} {t sc : ObjRef} {x : Tcb}
    {ctx : SchedContext} {n : Nat} (hsc : x.tcbSchedContext = some sc)
    (hks : σ.kheap sc = some (.schedContext ctx n)) (ha : scActive ctx = true)
    (hne : sc ≠ t) (hr : t ∉ σ.releaseQueue) (mi badge : Word) :
    (repTail σ t x mi badge).schedulerAction = σ.schedulerAction := by
  let x' := { setReg (setReg x msg_info_register mi) badge_register badge with tcbState := .running }
  let σ' := updK (updK (updK σ t (.tcb (setReg x msg_info_register mi))) t
    (.tcb (setReg (setReg x msg_info_register mi) badge_register badge))) t (.tcb x')
  have hkt : σ'.kheap t = some (.tcb x') := by simp [σ', updK]
  have hk' : σ'.kheap sc = some (.schedContext ctx n) := by simp [σ', updK, hne, hks]
  have hS : schedulable t σ' = true := schedulable_of hkt hsc rfl hk' ha hr
  change (stsAct σ' t).schedulerAction = _
  simp only [stsAct, hS, not_true_eq_false, and_false, ↓reduceIte]
  rfl

/-- The report keeps the clock, scheduling context, ready queues
and scheduler action for the current thread. -/
private theorem vmReportExitFields {σ σ' : State Unit} {t : ObjRef} {x : Tcb} {b : Word}
    (ht : σ.kheap t = some (.tcb x))
    (hal : ∀ ms : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs ms,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ)
    {sc : SchedContext} {n : Nat}
    (hSc : σ.kheap σ.curSc = some (.schedContext sc n))
    (hRef : x.tcbSchedContext = some σ.curSc) (hA : scActive sc = true) (hRel : t ∉ σ.releaseQueue)
    (hr : vmReportF t b σ = ({((), σ')}, False)) :
    exitCheckFields σ' = exitCheckFields σ ∧ σ'.schedulerAction = σ.schedulerAction := by
  have hne : σ.curSc ≠ t := fun e => by rw [e, ht] at hSc; cases hSc
  have done {σ0 : State Unit} (ef : exitCheckFields σ0 = exitCheckFields σ)
      (ea : σ0.schedulerAction = σ.schedulerAction) (ms : List Word) (mi badge : Word) :
      exitCheckFields (repTail σ0 t (repX x ms) mi badge) = exitCheckFields σ ∧
        (repTail σ0 t (repX x ms) mi badge).schedulerAction = σ.schedulerAction := by
    have ec := congrArg Prod.fst ef
    have ek := congrArg (fun f => f.2.1) ef
    have er := congrArg (fun f => f.2.2.1) ef
    change σ0.curSc = σ.curSc at ec
    change σ0.kheap σ0.curSc = σ.kheap σ.curSc at ek
    change σ0.releaseQueue = σ.releaseQueue at er
    have hks0 : σ0.kheap σ.curSc = some (.schedContext sc n) := by
      change σ0.kheap σ.curSc = _
      rw [← ec]
      exact ek.trans hSc
    have hrel0 : t ∉ σ0.releaseQueue := by rwa [er]
    have hRef0 : (repX x ms).tcbSchedContext = some σ.curSc := hRef
    exact ⟨(exitCheckFields_repTail _ _ _ _ _ (ec.symm ▸ hne)).trans ef,
      (repTail_action hRef0 hks0 hA hne hrel0 mi badge).trans ea⟩
  cases hv : tcbVcpuOf σ t with
  | none =>
    rw [v3_vmReportF_none ht hv b (hal _)] at hr
    have e := congrArg Prod.snd (v3_out_eq hr)
    dsimp only at e
    rw [← e]
    exact done (exitCheckFields_jMrSt _ _ _ _ _ hne)
      (by cases ipcBufOf true x <;> rfl) _ _ _
  | some v =>
    obtain ⟨vs, hkv⟩ := v3_tcbVcpuOf_some hv
    have hnev : σ.curSc ≠ v := fun e => by rw [e, hkv] at hSc; cases hSc
    rw [v3_vmReportF_some ht hv hkv b (hal _)] at hr
    have e := congrArg Prod.snd (v3_out_eq hr)
    dsimp only at e
    rw [← e]
    split
    · apply done
      · rw [exitCheckFields_updK _ _ _ (by cases ipcBufOf true x <;> exact hnev)]
        exact exitCheckFields_jMrSt _ _ _ _ _ hne
      · cases ipcBufOf true x <;> rfl
    · exact done (exitCheckFields_jMrSt _ _ _ _ _ hne) (by cases ipcBufOf true x <;> rfl) _ _ _

/-- Checking the current VCPU commutes with substituting the clock fields
of the same timestamp update. -/
private theorem VmEptState.vmCheckClock
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {clock σ' : State Unit} {t : U64} (ht : Z.th t = some .tcb)
    (hcur : σ.curThread = t.bv) (hni : Entered σ)
    (h : vmCheckF t.bv σ = ({((), σ')}, False)) :
    vmCheckF t.bv (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) ∧
      exitCheckFields σ' = exitCheckFields σ ∧ σ'.schedulerAction = σ.schedulerAction := by
  have B := J.1.1
  obtain ⟨x, hk, _⟩ := B.specTcb ht
  by_cases hs : x.tcbState = .runningVM
  swap
  · rw [VirtReportEq.vmCheckF_not_runningVM hk hs] at h
    have eq := congrArg Prod.snd (v3_out_eq h)
    dsimp only at eq
    subst σ'
    exact ⟨VirtReportEq.vmCheckF_not_runningVM hk hs, rfl, rfl⟩
  have hCore : CurInv σ := B.cur.resolve_left (by rw [hni.2]; intro he; cases he)
  obtain ⟨sc, nsc, hSc⟩ := hCore.sc
  have hRef : x.tcbSchedContext = some σ.curSc := by
    obtain ⟨x', hk', h, _⟩ := hCore.tcb
    rw [hcur, hk] at hk'
    cases hk'
    exact h
  have hA := hCore.active (B.curSc_ne_idle hCore hni.1) sc nsc hSc
  have hRel : t.bv ∉ σ.releaseQueue := fun he => hCore.notRel (by rwa [hcur])
  have hal := B.reportBufAligned ht hk
  by_cases hPending : ∃ v vs, tcbVcpuOf σ t.bv = some v ∧
      σ.kheap v = some (.archObj (.vcpu vs)) ∧ vs.exit.pending = true
  · obtain ⟨v, vs, hvo, hkv, hp⟩ := hPending
    refine ⟨clock_check_pending hk hs hvo hkv hp hal h, ?_⟩
    rw [v3_vmCheckF_pend hk hs hvo hkv hp] at h
    exact vmReportExitFields hk hal hSc hRef hA hRel h
  have hnp : NoPend σ t.bv := by
    cases hvo : tcbVcpuOf σ t.bv with
    | none => exact Or.inl hvo
    | some v =>
      obtain ⟨vs, hkv⟩ := v3_tcbVcpuOf_some hvo
      exact Or.inr ⟨v, vs, hvo, hkv, Bool.eq_false_iff.mpr
        (fun hp => hPending ⟨v, vs, hvo, hkv, hp⟩)⟩
  have noact (hna : NoAct σ x) :
      vmCheckF t.bv (VMEntryClock clock σ) = ({((), VMEntryClock clock σ')}, False) ∧
        exitCheckFields σ' = exitCheckFields σ ∧ σ'.schedulerAction = σ.schedulerAction := by
    refine ⟨clock_check_noact hk hs hnp hna hal h, ?_⟩
    rw [v3_vmCheckF_noact hk hs hnp hna] at h
    by_cases hvo : tcbVcpuOf σ t.bv = none
    · rw [NonDet.when, if_pos hvo] at h
      exact vmReportExitFields hk hal hSc hRef hA hRel h
    · rw [NonDet.when, if_neg hvo] at h
      change ({((), σ)}, False) = ({((), σ')}, False) at h
      have hEq := congrArg Prod.snd (v3_out_eq h)
      cases hEq
      exact ⟨rfl, rfl⟩
  obtain ⟨x', hk', hR⟩ := B.xtop.ipc.tcb t (B.thT t ht)
  rw [hk] at hk'
  cases hk'
  set n := L.mem s (P1.boundA t) with hn
  have hbn : x.tcbBoundNotification = optRef n := hR.bound
  by_cases he : n = 0#u64
  · exact noact (Or.inl (by rw [hbn, he, Notif.optRef_zero]))
  obtain ⟨-, -, hX, -, -⟩ := B.blk
  have hnH : n ∈ P1.Heap.ntfns H := hX.2.2.bnd t (B.zH.1 t (B.thT t ht)) he
  have hnN : n ∈ Z.N := B.hset.2.1 n hnH
  obtain ⟨y, hkn, _⟩ := B.xtop.ipc.toN.ntfn n hnN
  have hbn' : x.tcbBoundNotification = some n.bv := by rw [hbn, Notif.optRef_ne he]
  by_cases hActive : ∃ badge, y.ntfnObj = .activeNtfn badge
  swap
  · exact noact (Or.inr ⟨n.bv, y, hbn', hkn, fun b hb => hActive ⟨b, hb⟩⟩)
  obtain ⟨badge, hact⟩ := hActive
  let σn := updK σ n.bv (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y))
  have hne : t.bv ≠ n.bv := fun e => by rw [e, hkn] at hk; cases hk
  have hkt : σn.kheap t.bv = some (.tcb x) := by simp [σn, updK, hne, hk]
  have hAn : ∀ ms : List Word, ∀ p, ipcBufOf true x = some p → ∀ q ∈ mrPairs ms,
      (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σn := by
    intro ms p hp q hq
    obtain ⟨ha, hU⟩ := hal ms p hp q hq
    exact ⟨ha, inUserFrame_updK hkn (fun _ e => by cases e) _ hU⟩
  obtain ⟨σr, hr⟩ : ∃ σr, vmReportF t.bv badge σn = ({((), σr)}, False) := by
    cases hvo : tcbVcpuOf σn t.bv with
    | none => exact ⟨_, v3_vmReportF_none hkt hvo badge (hAn _)⟩
    | some v =>
      obtain ⟨vs, hkv⟩ := v3_tcbVcpuOf_some hvo
      exact ⟨_, v3_vmReportF_some hkt hvo hkv badge (hAn _)⟩
  obtain ⟨s1, _, J1⟩ := spec_exists (J.ntfnIdle hnN hkn hact)
  have hcur' : σr.curThread = t.bv := (J1.1.1.repCur ht hkt hr).trans hcur
  have he := congrArg Prod.snd (v3_out_eq ((v3_vmCheckF_act hk hs hnp hbn' hkn hact hr hcur').symm.trans h))
  dsimp only at he
  subst σ'
  refine ⟨clock_check_active hk hs hnp hbn' hkn hact hr hcur' hAn, ?_⟩
  have hneSc : σ.curSc ≠ n.bv := fun e => by rw [e, hkn] at hSc; cases hSc
  have hScN : σn.kheap σn.curSc = some (.schedContext sc nsc) := by simp [σn, updK, hneSc, hSc]
  obtain ⟨f, e⟩ := vmReportExitFields hkt hAn hScN hRef hA hRel hr
  exact ⟨f.trans (exitCheckFields_updK _ _ _ hneSc), e⟩

/-- The two per-core scheduler words written by the entry timestamp. -/
private def timestampWords (s : S) (b : U64) : Prop :=
  b = P1.ctA (L := L) s ∨ b = P1.cnA (L := L) s

/-- Off-clock addresses for the VCPU check and its report. -/
private def offEntryClock (s : S) (b : U64) : Prop :=
  P1.Aligned b ∧ ¬ timestampWords (L := L) s b

/-- A closed-store replay needs a range-free run, but does not require
read-once restrictions for changing user memory. -/
private theorem once_serial {Y : Type} (p : PathObl.SProg Y) (h : PathObl.NoZero p) :
    ∀ (s : S) (a : A) (wd touched : Set U64),
      E2E.Once st arI (fun _ => True) (fun _ => False) wd touched p s a := by
  induction p with
  | ret | err => intros; trivial
  | zero | clr => exact h.elim
  | rd q k ih =>
    intro s a wd touched
    refine ⟨fun he => ?_, fun v _ => ih v (h v) _ _ _ _⟩
    simp [E2E.Racy] at he
  | rdp q k ih =>
    intro s a wd touched
    refine ⟨fun he => ?_, fun he => ?_, fun v _ => ih v (h v) _ _ _ _⟩ <;>
      simp [E2E.Racy] at he
  | wr q v k ih => intro s a wd touched s' _; exact ih h _ _ _ _
  | ksb k ih | cpu k ih | masks k ih =>
    intro s a wd touched v _
    exact ih v (h v) _ _ _ _
  | arch op k ih =>
    intro s a wd touched v a' _
    exact ih v (h v) _ _ _ _

/-- Every successful range-free run changes aligned memory only in
its guarded write footprint. -/
private theorem writesIn_of_within {Y : Type} {G W : U64 → Prop}
    (hW : ∀ w, W w → P1.Aligned w) (p : PathObl.SProg Y)
    (h : PathObl.NoZero p) :
    ∀ (s : S) (a : A) (r : Y × S × A), PathObl.Within st arI G W p s a →
      PathObl.interp st arI p s a = ok r → P1.WritesIn st s r.2.1 W := by
  induction p with
  | ret x =>
    intro s a r _ hr
    simp only [PathObl.interp] at hr
    obtain rfl := Result.ok_injective hr
    exact P1.WritesIn.refl _ _
  | err e =>
    intro s a r _ hr
    exact absurd hr fail_not_ok
  | zero | clr => exact h.elim
  | wr q v k ih =>
    intro s a r hw hr
    obtain ⟨s1, hs1, hk⟩ := PathObl.bok.mp hr
    rw [L.write_eq] at hs1
    obtain rfl := Result.ok_injective hs1
    have hw1 : P1.WritesIn st s (L.wr s q v) W :=
      (P1.writesIn_wr (st := st) (s := s) (v := v) (hW q hw.1)).mono (fun _ e => e ▸ hw.1)
    exact hw1.trans1 (ih h _ _ _ (hw.2 _ (L.write_eq _ _ _)) hk)
  | rd q k ih =>
    intro s a r hw hr
    obtain ⟨v, hv, hk⟩ := PathObl.bok.mp hr
    exact ih v (h v) _ _ _ (hw.2 _ hv) hk
  | rdp q k ih =>
    intro s a r hw hr
    obtain ⟨v, hv, hk⟩ := PathObl.bok.mp hr
    exact ih v (h v) _ _ _ (hw.2.2 _ hv) hk
  | ksb k ih | cpu k ih | masks k ih =>
    intro s a r hw hr
    obtain ⟨v, hv, hk⟩ := PathObl.bok.mp hr
    exact ih v (h v) _ _ _ (hw _ hv) hk
  | arch op k ih =>
    intro s a r hw hr
    obtain ⟨⟨v, a1⟩, hv, hk⟩ := PathObl.bok.mp hr
    exact ih v (h v) _ _ _ (hw _ _ hv) hk

/-- Replay the checked guest on the real post-timestamp store. The two
time words remain as written by the timestamp, and all other aligned
words match the pre-timestamp run. -/
private theorem replay_vcpuCheck [P1.PlainStore st]
    {s sTime sCheck : S} {a aCheck : A} {t : U64}
    (hAg : E2EV.AgOff st (timestampWords (L := L) s) sTime s)
    (hc : vcpu.check st arI s a t = ok (sCheck, aCheck))
    (hR : PathObl.Within st arI
      (fun b => P1.Aligned b ∧ ¬ timestampWords (L := L) s b)
      (fun b => P1.Aligned b ∧ ¬ timestampWords (L := L) s b)
      (PathObl.R.vcpu.check t) s a) :
    ∃ sReal, vcpu.check st arI sTime a t = ok (sReal, aCheck) ∧
      E2EV.AgOff st (timestampWords (L := L) s) sReal sCheck ∧
      ∀ b, P1.Aligned b → timestampWords (L := L) s b →
        L.mem sReal b = L.mem sTime b := by
  let p := PathObl.R.vcpu.check t
  have hn : PathObl.NoZero p := PathObl.R.vcpu.check_nz _
  have he : PathObl.interp st arI p s a = ok ((), sCheck, aCheck) := by
    rw [show p = PathObl.R.vcpu.check t from rfl, PathObl.R.vcpu.check_eq, hc]
    exact bind_ok _ _
  obtain ⟨hW, hC⟩ := E2EV.sim_off (E := timestampWords (L := L) s) (st := st)
    (P2.E2EP.masksWr_plain st) (fun _ h => h) (fun _ h => h.1)
    p sTime s a ∅ ∅ hAg hR (once_serial p hn _ _ _ _)
  obtain ⟨sReal, hReal, hA⟩ := hC _ he
  have hw := writesIn_of_within (fun _ h => h.1) p hn _ _ _ hW hReal
  refine ⟨sReal, ?_, hA, fun b hal hb => hw.mem_eq hal (fun h => h.2 hb)⟩
  rw [show p = PathObl.R.vcpu.check t from rfl, PathObl.R.vcpu.check_eq] at hReal
  obtain ⟨r, hr, hh⟩ := PathObl.bok.mp hReal
  cases Result.ok_injective hh
  exact hr

/-- The real check and the clock writes applied to its pre-timestamp
counterpart agree on aligned memory. -/
private theorem replay_timestamp_agree
    {s sCheck sReal : S} (now : U64)
    (hN : P1.NodePlaced st (P1.Heap.tcbs H) s (L.cpu s))
    (hC : P1.WritesIn st s sCheck (offEntryClock (L := L) s))
    (hAg : E2EV.AgOff st (timestampWords (L := L) s) sReal sCheck)
    (hClock : ∀ b, P1.Aligned b → timestampWords (L := L) s b →
      L.mem sReal b = L.mem (P1.utW (L := L) s now) b) :
    P1.WritesIn st (P1.utW (L := L) sCheck now) sReal (fun _ => False) := by
  have hN1 : P1.NodePlaced st (P1.Heap.tcbs H) sCheck (L.cpu sCheck) :=
    hC.2.1.symm ▸ Sched.nodePlaced_ksb hN hC.1
  have eCt : P1.ctA (L := L) sCheck = P1.ctA (L := L) s := by
    unfold P1.ctA
    rw [hC.2.1, P1.nodeAt_of_ksb hC.1]
  have eCn : P1.cnA (L := L) sCheck = P1.cnA (L := L) s := by
    unfold P1.cnA
    rw [hC.2.1, P1.nodeAt_of_ksb hC.1]
  obtain ⟨ha, hb, hab⟩ := P1.ct_cn hN
  have hk1 := hC.mem_eq ha (fun g => g.2 (Or.inl rfl))
  have hk2 := hC.mem_eq hb (fun g => g.2 (Or.inr rfl))
  refine ⟨hAg.ksb.trans (P1.utW_ksb sCheck now).symm,
    hAg.cpu.trans (P1.utW_cpu sCheck now).symm, ?_⟩
  intro b hal _
  by_cases h : timestampWords (L := L) s b
  · rw [hClock b hal h]
    rcases h with h | h
    · rw [h]
      unfold P1.utW
      rw [eCt, eCn, P1.mem_wr_ne' hb ha hab.symm, P1.mem_wr_ne' hb ha hab.symm,
        P1.LawfulStore.mem_wr_same ha, P1.LawfulStore.mem_wr_same ha]
    · rw [h]
      unfold P1.utW
      rw [eCt, eCn, P1.LawfulStore.mem_wr_same hb, P1.LawfulStore.mem_wr_same hb, hk1, hk2]
  · rw [hAg.mem b hal h]
    exact (P1.utW_mem hN1 now hal (fun h' => h (Or.inl (h'.trans eCt)))
      (fun h' => h (Or.inr (h'.trans eCn)))).symm

private theorem offEntryClock_of_keep {s s' : S} (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s) :
    offEntryClock (L := L) s' = offEntryClock (L := L) s := by
  funext b
  unfold offEntryClock timestampWords P1.ctA P1.cnA
  simp only [hc, nodeAt_ksb hk]

private theorem offClock_tcb {T : Set U64} {s : S} {t o : U64}
    (hN : P1.NodePlaced st T s (L.cpu s)) (ht : t ∈ T) (hT : P1.TcbAddr t)
    (ho : o.val < 4096) (ha : o.val % 8 = 0) :
    offEntryClock (L := L) s (core.num.U64.wrapping_add t o) := by
  refine ⟨P1.field_aligned hT ho ha, ?_⟩
  rintro (h | h)
  · exact P1.node_ne_field hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) ht hT ho h.symm
  · exact P1.node_ne_field hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) ht hT ho h.symm

private theorem offClock_node {T : Set U64} {s : S} {o : U64}
    (hN : P1.NodePlaced st T s (L.cpu s)) (ho : o.val < 4288) (ha : o.val % 8 = 0)
    (h40 : o.val ≠ 40) (h48 : o.val ≠ 48) :
    offEntryClock (L := L) s (L.nodeAt s (L.cpu s) o) := by
  refine ⟨P1.nodeAt_aligned hN ho ha, ?_⟩
  rintro (h | h)
  · have e := congrArg UScalar.val h
    rw [P1.nodeAt_val hN ho, P1.nodeAt_val hN (by simp [layout.node.CUR_TIME])] at e
    simp [layout.node.CUR_TIME] at e
    exact h48 (by omega)
  · have e := congrArg UScalar.val h
    rw [P1.nodeAt_val hN ho, P1.nodeAt_val hN (by simp [layout.node.CONSUMED])] at e
    simp [layout.node.CONSUMED] at e
    exact h40 (by omega)

private theorem offClock_user {s : S} {b : U64}
    (hN : P1.NodePlaced st (P1.Heap.tcbs H) s (L.cpu s)) (hc : L.cpu s ∈ Cs)
    (hb : P1.OutsideObjs st (P1.Heap.tcbs H) Cs s b) :
    offEntryClock (L := L) s b := by
  refine ⟨hb.1, ?_⟩
  rintro (h | h)
  · exact P1.out_ne_node hb hc hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
      (congrArg UScalar.val h.symm)
  · exact P1.out_ne_node hb hc hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
      (congrArg UScalar.val h.symm)

private theorem offClock_ntfn (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {n o : U64} (hn : H n = some .ntfn) (ho : o.val < 64) (ha : o.val % 8 = 0) :
    offEntryClock (L := L) s (core.num.U64.wrapping_add n o) := by
  have hN := B.nodePl
  have hNa := B.kern.heap.align n _ hn
  have hNf := B.kern.heap.fits n _ hn
  simp only [P1.HKind.bits] at hNa hNf
  have hVal := P1.ntfn_word_val hNa hNf ho
  have hOut := B.kern.hnd n _ hn _ B.kern.cpuCs
  simp only [P1.HKind.bits] at hOut
  refine ⟨by unfold P1.Aligned; rw [hVal]; omega, ?_⟩
  rintro (h | h)
  · have e := congrArg UScalar.val h
    rw [hVal, P1.nodeAt_val hN (by simp [layout.node.CUR_TIME])] at e
    simp [layout.node.CUR_TIME] at e
    omega
  · have e := congrArg UScalar.val h
    rw [hVal, P1.nodeAt_val hN (by simp [layout.node.CONSUMED])] at e
    simp [layout.node.CONSUMED] at e
    omega

private theorem VmBase.vcpuOffClock (J : VmBase (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    {v : U64} (hv : v ∈ V) : P2.PathObl.VW (offEntryClock (L := L) s) v := by
  have B := J.base
  have hN := B.nodePl
  have hOut := B.kern.hnd v _ (J.vm.heap v hv) _ B.kern.cpuCs
  simp only [P1.HKind.bits] at hOut
  obtain ⟨hVa, hVf⟩ := (B.jvLay J.vm).vfit v hv
  intro o ho ha
  have hVal := lay_vw_val hVf ho
  refine ⟨by unfold P1.Aligned; rw [hVal]; omega, ?_⟩
  rintro (h | h)
  · have e := congrArg UScalar.val h
    rw [hVal, P1.nodeAt_val hN (by simp [layout.node.CUR_TIME])] at e
    simp [layout.node.CUR_TIME] at e
    omega
  · have e := congrArg UScalar.val h
    rw [hVal, P1.nodeAt_val hN (by simp [layout.node.CONSUMED])] at e
    simp [layout.node.CONSUMED] at e
    omega

/-- The report reads the bound VCPU, current TCB and scheduling context.
Its IPC-buffer and register writes are covered by the same placement
facts as the existing report refinement. -/
private theorem VmEptState.reportOffClock
    (hA : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : Z.th t = some .tcb) (hct : σ.curThread = t.bv)
    (hVM : L.mem s (P1.stA t) = sched.TS_RUNNING_VM) (hCore : CurInv σ) (badge : U64) :
    vcpu.report (PathObl.guard st (offEntryClock (L := L) s) (offEntryClock (L := L) s)) arI s a t badge =
      vcpu.report st arI s a t badge := by
  have B := J.1.1
  have hN := B.nodePl
  have hT := (B.detPl J.1.2.vm).ta t ht
  have htT := B.thT t ht
  have htH : t ∈ P1.Heap.tcbs H := B.zH.1 t htT
  have hWord (o : U64) (ho : o.val < 4096) (ha : o.val % 8 = 0) :
      offEntryClock (L := L) s (core.num.U64.wrapping_add t o) := offClock_tcb hN htH hT ho ha
  have hReg : PathObl.Regs (offEntryClock (L := L) s) t := by
    intro r hr
    obtain ⟨off, e, h⟩ := P1.regA_eq hT hr
    rw [h]
    exact hWord off (by omega) (by omega)
  let v := L.mem s (tVcpuA t)
  have hv0 : v ≠ 0#u64 := J.1.2.rvm t ht
    (by rw [hVM]; unfold sched.TS_RUNNING_VM; rfl)
  have hv := ((J.toB.extv.bnd t ht).resolve_left hv0).1
  have hVW := J.toB.vcpuOffClock hv
  let U := BufU Z σ ∪ {pendA v}
  obtain ⟨⟨Q, R, hq⟩, -, hX, -, -⟩ := B.blk
  have hU : ∀ b ∈ U, P1.UsrW st (P1.Heap.tcbs H) Cs H (P1.Heap.frame H)
      (P1.Heap.scs H) (P1.Heap.scBits H) s b := by
    intro b hb
    rcases hb with hb | hb
    · exact B.usrWJ hb
    · have e : b = pendA v := hb
      subst b
      exact P2.Stall.usrW_vcpu B.kern.heap
        (fun c hc => by obtain ⟨n, hn⟩ := hc; simpa [P1.Heap.scBits, hn] using hn)
        B.kern.hksIn hq (J.1.2.vm.heap v hv)
  obtain ⟨b, hb, hbU⟩ := spec_exists (B.bufOK htH)
  have hBU : P1.BufOK U b := fun nz i hi => Or.inl (hbU nz i hi)
  have hBW : PathObl.BufW (offEntryClock (L := L) s) b := fun nz i hi =>
    offClock_user hN B.kern.cpuCs (hU _ (hBU nz i hi)).out
  have hSt : offEntryClock (L := L) s (P1.stA t) := by
    rw [P1.stA_eq]
    exact hWord _ (by decide) (by decide)
  have hSc := B.xtop.fin.1.1.1
  obtain ⟨qs, rs, hkC, hkS⟩ := hSc.lists
  have et : t = nodeW st s Z.c layout.node.CUR_THREAD :=
    VirtSanEq.u64_ext (hct.symm.trans hkS.curThread)
  have hCoreFacts := hCore.facts hSc B.inv
  have hScC : L.mem s (P1.scA t) ∈ Z.C := by
    rw [et, hCoreFacts.2.2.2.1]
    exact hCoreFacts.1
  obtain ⟨x, n, hx, hsr⟩ := hkS.scs _ hScC
  have hMax : offEntryClock (L := L) s (P1.maxA (L.mem s (P1.scA t))) := by
    rw [maxA_eq]
    obtain ⟨ha, hi⟩ := hsr.hdr (K := 72#u64) (by decide) (by decide)
    obtain ⟨_, hOut, _, _⟩ := hSc.scOutIn hScC hi
    have hc := hkC.cur
    refine ⟨ha, ?_⟩
    rintro (h | h)
    · have e := congrArg UScalar.val h
      rw [P1.nodeAt_val hN (by simp [layout.node.CUR_TIME]), hc] at e
      simp [layout.node.CUR_TIME] at e
      omega
    · have e := congrArg UScalar.val h
      rw [P1.nodeAt_val hN (by simp [layout.node.CONSUMED]), hc] at e
      simp [layout.node.CONSUMED] at e
      omega
  have hn : PathObl.NodeSt (L := L) (offEntryClock (L := L) s) (offEntryClock (L := L) s) s := by
    have hr : offEntryClock (L := L) s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
      offClock_node hN (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
    exact ⟨offClock_node hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]), hr, hr⟩
  have hNoSc : P1.scA t ∉ U := by
    intro h
    exact P1.out_ne_field (hU _ h).out htH hT (K := 3464#u64) (by decide) rfl
  have hSteps := P2.repFr_steps (Ω := P1.Heap.omega H) (Rp := P1.Heap.replies H)
    (Nt := P1.Heap.ntfns H) (Ac := Ac) htH hU hBU
  have hFin := P2.repFr_fin
    (gS := PathObl.guard st (offEntryClock (L := L) s) (offEntryClock (L := L) s))
    (T := H.tcbs) (Cs := Cs) (H := H) (Sg := H.frame) (Scs := H.scs) (Z := H.scBits)
    (U := U) (Ω := P1.Heap.omega H) (Rp := P1.Heap.replies H)
    (Nt := P1.Heap.ntfns H) (Ac := Ac) hT hNoSc hn hSt hSt
    (by rw [P1.scA_eq]; exact hWord _ (by decide) (by decide)) hMax
    (by rw [P1.inqA_eq]; exact hWord _ (by decide) (by decide))
  have hLookup := PathObl.msg.lookup_ipc_buffer.guard (st := st)
    (gS := PathObl.guard st (offEntryClock (L := L) s) (offEntryClock (L := L) s)) s true t
    (P2.tcb_slot_buf t) (hWord _ (by decide) (by decide))
    (by rw [P1.sbWordA_eq]; exact hWord _ (by decide) (by decide))
    (by rw [P1.sbWordA8_eq]; exact hWord _ (by decide) (by decide))
  refine PathObl.vcpu.report.guardP hA s a t badge v b hSteps hFin
    ⟨B.blk, hVM, P1.WritesIn.refl _ _⟩ (hWord _ (by decide) (by decide)) rfl
    hLookup hb (fun _ => Or.inr rfl) ?_
  exact ⟨hReg, hReg, hBW, fun _ => hVW, fun _ f w he => by
    have hw := P1.vcpu.vmcs_addr.off v f
    rw [he, WP.spec_ok] at hw
    obtain ⟨off, hlt, ha, rfl⟩ := hw
    exact hVW off (by omega) ha,
    fun _ => hVW _ (by unfold vcpu.PENDING; decide) (by unfold vcpu.PENDING; decide)⟩

/-- The VCPU check does not consult either word written by the
timestamp, including when reporting an exit or an active notification. -/
private theorem VmEptState.checkOffClock
    (hA : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : Z.th t = some .tcb) (hct : σ.curThread = t.bv)
    (hres : σ.schedulerAction = .resumeCurThread) :
    PathObl.Within st arI (offEntryClock (L := L) s) (offEntryClock (L := L) s)
      (PathObl.R.vcpu.check t) s a := by
  let G := offEntryClock (L := L) s
  let g := PathObl.guard st G G
  have B := J.1.1
  have htH : t ∈ P1.Heap.tcbs H := B.zH.1 t (B.thT t ht)
  have hT := (B.detPl J.1.2.vm).ta t ht
  have hG (o : U64) (ho : o.val < 4096) (ha : o.val % 8 = 0) :
      G (core.num.U64.wrapping_add t o) := offClock_tcb B.nodePl htH hT ho ha
  have hSt : G (P1.stA t) := by rw [P1.stA_eq]; exact hG _ (by decide) (by decide)
  have hCore : CurInv σ := B.cur.resolve_left (by rw [hres]; intro h; cases h)
  have hg : vcpu.check g arI s a t = vcpu.check st arI s a t := by
    unfold vcpu.check
    rw [PathObl.obj.Tcb.state.guard t s hSt, PathObl.state_ok']
    simp only [bind_ok]
    by_cases hRaw : L.mem s (P1.stA t) = sched.TS_RUNNING_VM
    swap
    · simp only [if_pos (bne_iff_ne.mpr hRaw)]
    simp only [hRaw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    let v := L.mem s (tVcpuA t)
    have hv0 : v ≠ 0#u64 := J.1.2.rvm t ht
      (by rw [hRaw]; unfold sched.TS_RUNNING_VM; rfl)
    have hv := ((J.toB.extv.bnd t ht).resolve_left hv0).1
    have hp : G (core.num.U64.wrapping_add v vcpu.PENDING) :=
      J.toB.vcpuOffClock hv _ (by simp [vcpu.PENDING]) (by simp [vcpu.PENDING])
    have ev : vcpu.bound st s t = ok v := P1.eq_of_spec_fd (v3_bound (L := L) s t)
    rw [P2.vcpu.bound.guardT s t (hG _ (by decide) (by decide)), ev]
    simp only [bind_ok]
    have ev0 : (v != 0#u64) = true := bne_iff_ne.mpr hv0
    simp only [if_pos ev0]
    rw [P2.vcpu.get.guard s v _ hp]
    unfold vcpu.get
    simp only [lift, L.read_eq, bind_ok]
    by_cases hp0 : L.mem s (core.num.U64.wrapping_add v vcpu.PENDING) = 0#u64
    swap
    · simp only [if_pos (bne_iff_ne.mpr hp0)]
      rw [J.reportOffClock hA ht hct hRaw hCore]
    simp only [hp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    let n := L.mem s (P1.boundA t)
    have en : obj.Tcb.bound_ntfn st t s = ok n :=
      P1.eq_of_spec_fd (P1.obj.Tcb.bound_ntfn.val (L := L) s t)
    rw [PathObl.obj.Tcb.bound_ntfn.guard t s (hG _ (by decide) (by decide)), en]
    simp only [bind_ok]
    by_cases hn0 : n = 0#u64
    · simp only [hn0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_neg hv0]
    simp only [if_pos (bne_iff_ne.mpr hn0)]
    obtain ⟨-, -, hX, -, -⟩ := B.blk
    have hnH : n ∈ P1.Heap.ntfns H := hX.2.2.bnd t htH hn0
    have hnN : n ∈ Z.N := B.hset.2.1 n hnH
    have hTail : G (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) :=
      offClock_ntfn B hnH (by simp [layout.ntfn.TAIL_STATE]) (by simp [layout.ntfn.TAIL_STATE])
    obtain ⟨ns, hns, eNs⟩ := spec_exists (P1.obj.Ntfn.state.spec (L := L) s n)
    rw [PathObl.obj.Ntfn.state.guard n s hTail, hns]
    simp only [bind_ok]
    by_cases hAct : ns = obj.NTFN_ACTIVE
    swap
    · simp only [if_neg hAct, if_neg hv0]
    simp only [if_pos hAct]
    obtain ⟨y, hy, _⟩ := B.xtop.ipc.toN.ntfn n hnN
    have hnRel := (B.xtop.irelK B.ks B.buf).1.toN.at_ntfn hnN hy
    have hAct' : ∃ badge, y.ntfnObj = .activeNtfn badge := by
      rw [epState_eq] at eNs
      cases ho : y.ntfnObj with
      | activeNtfn b => exact ⟨b, rfl⟩
      | idleNtfn =>
        rw [eNs, stOf_idle hnRel.obj ho] at hAct
        exact ((by unfold obj.NTFN_IDLE obj.NTFN_ACTIVE; decide : obj.NTFN_IDLE ≠ obj.NTFN_ACTIVE) hAct).elim
      | waitingNtfn q =>
        rw [eNs, stOf_waiting hnRel.obj ho] at hAct
        exact ((by unfold obj.NTFN_WAITING obj.NTFN_ACTIVE; decide : obj.NTFN_WAITING ≠ obj.NTFN_ACTIVE) hAct).elim
    obtain ⟨badge, hBadge⟩ := hAct'
    have hBadgeG : G (core.num.U64.wrapping_add n layout.ntfn.BADGE) :=
      offClock_ntfn B hnH (by simp [layout.ntfn.BADGE]) (by simp [layout.ntfn.BADGE])
    rw [PathObl.obj.Ntfn.badge.guard n s hBadgeG,
      PathObl.lv_ntfn_set_state s n obj.NTFN_IDLE hTail hTail]
    obtain ⟨bd, eBd, _⟩ := spec_exists (Notif.obj.Ntfn.badge.spec (L := L) s n)
    obtain ⟨sN, eN, JN⟩ := spec_exists (J.ntfnIdle hnN hy hBadge)
    rw [eBd, eN]
    simp only [bind_ok]
    have hN := Result.ok_injective (eN.symm.trans (spec_eq_ok (P1.obj.Ntfn.set_state.val (L := L) s n obj.NTFN_IDLE)))
    have hDef : offEntryClock (L := L) sN = G :=
      offEntryClock_of_keep (by rw [hN, L.ksb_wr]) (by rw [hN, L.cpu_wr])
    obtain ⟨x, hx, hxCode⟩ := B.specTcb ht
    have hxRun : x.tcbState = .runningVM := by
      rw [hRaw] at hxCode
      cases he : x.tcbState <;> simp [he, Notif.tsCode, sched.TS_RUNNING_VM] at hxCode ⊢
    have hneq : t.bv ≠ n.bv := fun e => by rw [e, hy] at hx; cases hx
    have hxN : (updK σ n.bv (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y))).kheap t.bv =
        some (.tcb x) := by simp [updK, hneq, hx]
    obtain ⟨xN, hKN, hC⟩ := JN.1.1.specTcb ht
    rw [hxN] at hKN
    cases hKN
    have hRawN : L.mem sN (P1.stA t) = sched.TS_RUNNING_VM :=
      UScalar.eq_of_val_eq (by rw [hC, hxRun]; unfold tsCode sched.TS_RUNNING_VM; rfl)
    have hCoreN := JN.1.1.cur.resolve_left
      (fun h => by change σ.schedulerAction = .chooseNewThread at h; rw [hres] at h; cases h)
    have hRep := JN.reportOffClock hA ht hct hRawN hCoreN bd
    rw [hDef] at hRep
    rw [hRep]
  obtain ⟨⟨sc, ac⟩, he, _⟩ := spec_exists (P0.vcpu.check.p0 st arI s a t L.total hA)
  have hs : PathObl.interp g arI (PathObl.R.vcpu.check t) s a = ok ((), sc, ac) := by
    rw [PathObl.R.vcpu.check_eq, hg, he]
    exact bind_ok _ _
  exact (PathObl.interp_guard (PathObl.R.vcpu.check t) s a _ hs).2

/-- Transfer the timestamp hole to a store with the same aligned words
and node addresses. The execution can therefore retain the actual
store produced by the VCPU check. -/
private theorem JHole.agreeStore
    {s0 s1 s2 : S} {a0 a1 : A} {σ0 σ1 : State Unit}
    (hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s1 a1 σ1)
    (he : P1.WritesIn st s1 s2 (fun _ => False)) :
    JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s2 a1 σ1 := by
  have hS := hh.xtop.fin.1.1.1
  obtain ⟨Q, R, hc, hs⟩ := hS.lists
  have hmem : ∀ b, P1.Aligned b → L.mem s2 b = L.mem s1 b :=
    fun _ hb => he.mem_eq hb (fun h => h)
  have hsa : SAgree st Z.T Z.C Z.c s1 s2 :=
    ⟨he.1, he.2.1,
      fun _ ho h8 _ _ _ _ _ => hmem _ (P1.nodeAt_aligned hc.node ho h8),
      fun t ht o ho => by
        obtain ⟨ho1, ho2, _⟩ := schedField_ok ho
        exact hmem _ (P1.field_aligned (hc.tcbs t ht) ho1 ho2),
      hmem _ (curDomA_aligned hc.node), hmem _ (dtA_aligned hc.node),
      fun _ _ b hb _ => hmem b hb⟩
  have hnode (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
      nodeW st s2 Z.c o = nodeW st s1 Z.c o := by
    unfold nodeW
    rw [nodeAt_ksb he.1]
    exact hmem _ (P1.nodeAt_aligned hc.node ho h8)
  have hS2 := hS.of_sagree hsa
    (hnode _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    (hnode _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]))
    (show NtfnStepW σ1 σ1 from ⟨rfl, by cases σ1; rfl, fun _ => Or.inl rfl⟩)
  have hR2 := hh.xtop.fin.1.1.2.2.1.frame hS.placed
    (fun b hb _ => hmem b hb) (KView.refl σ1)
  have hK : ScTKw (fun _ => False) σ1 σ1 :=
    ⟨fun p => OTK.refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hN : ∀ n ∈ Z.N, n.val + 40 ≤ (L.ksb s1).val ∨ (L.ksb s1).val + 13568 ≤ n.val := by
    rw [hh.ws.1]
    exact hh.j0.nk
  have hX := xtop_sc_step hh.xtop hh.j0.ip hN (he.mono fun _ h => h.elim)
    (ct := σ1.curThread) (hK.mono fun _ h => h.elim) hS2 hR2 id
  obtain ⟨⟨Q1, R1, q1⟩, _, hX1, _, _⟩ := hh.blk
  have hD : P1.DbgTz st (P1.Heap.tcbs H) Cs s2 :=
    P1.DbgTz.of_writes q1.tcbs q1.nodes he (fun _ _ h => h.elim) hX1.dbg
  have hB := hh.blk.agreeD (P1.agreeD_of_writes hh.blk he (fun _ h => h.elim)) hD
  have hDbg : L.mem s2 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) =
      L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) :=
    (hmem _ hh.j0.kern.dwAl).trans hh.dbg
  have hDkeep : P1.DbgKeep st (P1.Heap.tcbs H) Cs s1 s2 :=
    ⟨he.1, fun b hb => hmem b (P1.dbgW_aligned hh.blk hb)⟩
  exact ⟨hh.j0, hh.spec, hh.ws.trans1 (he.mono fun _ h => h.elim), hX,
    hh.nsc, hh.inv, hh.cur, hh.act, hB, hDbg, hh.dbgK.trans hDkeep⟩

/-- A VCPU check keeps the oracle words for every thread in the post-state. -/
private theorem VmEptState.checkVmOrc
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hA : P0.ArchTotal arI) (hres : σ.schedulerAction = .resumeCurThread)
    {sc : S} {a' : A} {σc : State Unit} {Ac' : Set U64} {Lst' : U64 → List U64}
    (hc : vcpu.check st arI s a (L.curW s) = ok (sc, a'))
    (Jc : VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D sc a' σc) :
    VmOrc st (v3OnCore st s) (v3RemCur st s) sc σc := by
  have B := J.1.1
  let U := BufU Z σ ∪ {b | ∃ v ∈ V, b = pendA v}
  obtain ⟨⟨Q, R, hq⟩, _, _, _, _⟩ := B.blk
  have hU : ∀ b ∈ U, P1.UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := by
    rintro b (hb | ⟨v, hv, rfl⟩)
    · exact B.usrWJ hb
    · exact P2.Stall.usrW_vcpu B.kern.heap (fun c hc => by obtain ⟨n, hn⟩ := hc; simpa [P1.Heap.scBits, hn] using hn)
        B.kern.hksIn hq (J.1.2.vm.heap v hv)
  have hbuf : msg.lookup_ipc_buffer st s true (L.curW s) ⦃ b => P1.BufOK U b ⦄ :=
    WP.spec_mono (B.bufOK B.kern.curH) fun _ h hne i hi => Or.inl (h hne i hi)
  have hpw (hne : L.mem s (tVcpuA (L.curW s)) ≠ 0#u64) :
      pendA (L.mem s (tVcpuA (L.curW s))) ∈ U :=
    Or.inr ⟨_, ((J.toB.extv.bnd _ B.kern.curT).resolve_left hne).1, rfl⟩
  have hInv := B.entryInv hres
  have hW := P1.vcpu.check.vck hA (fun _ hn => hn) s a hInv hU hbuf hpw
  rw [hc, WP.spec_ok] at hW
  obtain ⟨hcpu, _, _, _, hfld, hnode⟩ := P1.VckW.frames hq B.kern.curH hW.2.1
  intro t y hk _
  obtain ⟨u, hu, rfl⟩ := Jc.1.1.obj.tcb t y hk
  have huH : u ∈ H.tcbs := B.zH.1 u hu
  have haf : L.mem sc (P1.affA u) = L.mem s (P1.affA u) :=
    hfld u huH 3520#u64 (by decide) (by decide) (fun _ => Or.inr (by decide))
  have hOn : v3OnCore st s u.bv = v3OnCore st sc u.bv := by
    unfold v3OnCore
    change decide (L.mem s (P1.affA u) = L.cpu s) = decide (L.mem sc (P1.affA u) = L.cpu sc)
    rw [haf, hcpu]
  refine ⟨hOn, fun hoff => ?_⟩
  have hne : L.mem s (P1.affA u) ≠ L.cpu s := by
    intro he
    change decide (L.mem s (P1.affA u) = L.cpu s) = false at hoff
    simp [he] at hoff
  have hcc := hq.aff u huH
  unfold v3RemCur
  change decide (L.mem s (L.nodeAt s (L.mem s (P1.affA u)) layout.node.CUR_THREAD) = u) =
    decide (L.mem sc (L.nodeAt sc (L.mem sc (P1.affA u)) layout.node.CUR_THREAD) = u)
  rw [haf, P1.nodeAt_of_ksb hW.2.1.1,
    hnode _ hcc layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (fun he => (hne he).elim)]

def checkAfterTimestamp (st : machine.Store S) (arI : machine.Arch A) (s : S) (a : A) :
    Result (S × A) := do
  let (s1, a1) ← sched.update_timestamp st arI s a
  let ct ← sched.cur_thread st s1
  vcpu.check st arI s1 a1 ct

def specCheckAfterTimestamp (σ : State Unit) : Set (Unit × State Unit) × Prop :=
  (updateTimeStamp (Z := Unit) >>= fun _ =>
    NonDet.gets (fun s : State Unit => s.curThread) >>= vmCheckF) σ

theorem VmEptState.checkTimestampHole [P1.PlainStore st]
    {MR : A → MachineState → Prop}
    (hK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : numDomains = 1) (hM : MachPlat arI MR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hMR : MR a σ.machineState) (hVTime : ValidMachineTime σ) (hOff : OffReady σ) :
    checkAfterTimestamp st arI s a ⦃ r => ∃ sc σc Ac' Lst' σr,
      specCheckAfterTimestamp σ = ({((), σr)}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D sc a σc ∧
      JHole (L := L) arI AR Z H Cs Ac' Lst' D sc a σc r.1 r.2 σr ∧
      P1.WritesIn st sc r.1 (timestampWords (L := L) sc) ∧
      VmOrc st (v3OnCore st s) (v3RemCur st s) sc σc ∧
      MR r.2 σr.machineState ∧ OffReady σr ∧ Entered σr ∧
        (∀ d p, σr.curThread ∉ σr.readyQueues d p) ⦄ := by
  have B := J.1.1
  have hN := B.nodePl
  let ct := L.curW s
  have ht : Z.th ct = some .tcb := B.kern.curT
  have hcur : σ.curThread = ct.bv := B.kern.cur
  obtain ⟨⟨now, a1⟩, hn, hNow, ⟨hv, hMR1⟩, hAR⟩ := spec_exists
    (WP.spec_and (hM.nowAgree hMR hVTime)
      (WP.spec_and (hM.now a σ.machineState hMR) (hK.now a σ.archState.x64CurrentCr3 B.ar)))
  obtain ⟨ms, hm, hLe, hu⟩ := hNow
  change now.bv = gctVal σ.machineState at hv
  let σ1 : State Unit := { σ with
    curTime := now.bv
    consumedTime := σ.consumedTime + (now.bv - σ.curTime)
    machineState := gctState σ.machineState }
  have hTime : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) := by
    have he := updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ.machineState))
    simpa only [σ1, hv] using he
  let s1 := P1.utW (L := L) s now
  have hUt : sched.update_timestamp st arI s a = ok (s1, a1) :=
    P1.update_timestamp_ok arI hN hn
  have hUtW := update_timestamp_fr arI hK s a B.ar hN
  rw [hUt, WP.spec_ok] at hUtW
  have hAg : E2EV.AgOff st (timestampWords (L := L) s) s1 s :=
    ⟨hUtW.1.2.1, hUtW.1.1, by simp [P1.PlainStore.frame_masks_eq],
      fun _ hb he => hUtW.1.mem_eq hb he⟩
  have hC := (J.archV hAR).checkJ hA hVA ht hcur
  obtain ⟨⟨sc, aC⟩, hc, σc, Ac', Lst', hSpec, JC, haC⟩ := spec_exists hC
  dsimp only at haC
  subst aC
  have hR := (J.archV hAR).checkOffClock hA ht hcur hni.2
  obtain ⟨sReal, hReal, hAgReal, hClk⟩ := replay_vcpuCheck hAg hc hR
  have hI : PathObl.interp st arI (PathObl.R.vcpu.check ct) s a1 = ok ((), sc, a1) := by
    rw [PathObl.R.vcpu.check_eq, hc]
    exact bind_ok _ _
  have hWC := writesIn_of_within (fun _ h => h.1) _ (PathObl.R.vcpu.check_nz ct) _ _ _ hR hI
  have hAgree := replay_timestamp_agree now hN hWC hAgReal hClk
  obtain ⟨hCheck, hFields, hAct⟩ := J.vmCheckClock (clock := σ1) ht hcur hni hSpec
  have fields := hFields
  simp only [exitCheckFields, Prod.mk.injEq] at fields
  obtain ⟨eSC, eHeap, eRel, eCur, eIdle, eIdleSc, eTime, eCons, eQ, eArch, eIRQ, eMachine⟩ := fields
  have eTS := congrArg MachineState.timeState eMachine
  change σc.machineState.timeState = σ.machineState.timeState at eTS
  have eLM := congrArg MachineState.lastMachineTime eMachine
  change σc.machineState.lastMachineTime = σ.machineState.lastMachineTime at eLM
  have eVal : gctVal σc.machineState = gctVal σ.machineState := by simp [gctVal, gctNat, eTS, eLM]
  let σr := VMEntryClock σ1 σc
  have hTR : updateTimeStamp (Z := Unit) σc = ({((), σr)}, False) := by
    have hOne := updateTimeStamp_eq' hnd (doMachineOp_single
      (getCurrentTime_eq σc.machineState))
    simpa only [σr, σ1, VMEntryClock, gctState, eVal, eTS, eLM, eTime, eCons, hv] using hOne
  have ARc : AR a σc.archState.x64CurrentCr3 := by rw [eArch]; exact B.ar
  have Jc := JC.archV ARc
  have hnc : NowAgree arI a σc := by
    unfold NowAgree
    rw [hn, WP.spec_ok]
    refine ⟨gctState σc.machineState, ?_, ?_, rfl⟩
    · rw [hv, ← eVal]
      exact doMachineOp_single (getCurrentTime_eq _)
    · rw [eTime]
      exact hLe
  have hUtC := P1.update_timestamp_ok arI Jc.1.1.nodePl hn
  have hUtCW := update_timestamp_fr arI hK sc a ARc Jc.1.1.nodePl
  rw [hUtC, WP.spec_ok] at hUtCW
  have hFr : P1.WritesIn st sc sReal (timestampWords (L := L) sc) :=
    (hUtCW.1.trans hAgree).mono fun _ h => h.elim id False.elim
  have hOrc := (J.archV hAR).checkVmOrc hA hni.2 hc JC
  have hHC := Jc.1.1.timestampJH hK hA hnd hnc
  rw [hUtC, WP.spec_ok] at hHC
  obtain ⟨σu, hSu, _, _, _, _, _, hMem, hOffC, hH⟩ := hHC
  have eσ := congrArg Prod.snd (v3_out_eq (hSu.symm.trans hTR))
  dsimp only at eσ
  subst σu
  have hHole := (hH σr.machineState a1 hMem id).agreeStore hAgree
  have hOff' : OffReady σc := by
    intro x n hk
    rw [eHeap] at hk
    rw [eCons, eTime]
    exact hOff x n hk
  have hRState : MR a1 σr.machineState := by
    refine hM.frame _ _ _ hMR1 ?_ ?_ rfl rfl
    · have he := congrArg MachineState.irqMasks eMachine
      exact he
    · have he := congrArg MachineState.irqState eMachine
      exact he
  have hSpecR : specCheckAfterTimestamp σ = ({((), σr)}, False) := by
    unfold specCheckAfterTimestamp
    rw [nd_bind_one hTime, nd_gets_bind]
    change vmCheckF σ.curThread σ1 = _
    rw [hcur]
    exact hCheck
  unfold checkAfterTimestamp
  rw [hUt, bind_ok, uncurry_apply_pair, P1.cur_thread_ok, P1.lvm_curW_utW hN, bind_ok, hReal, WP.spec_ok]
  exact ⟨sc, σc, Ac', Lst', σr, hSpecR, Jc, hHole, hFr, hOrc, hRState, hOffC hOff',
    ⟨by change σc.curThread ≠ σc.idleThread; rw [eCur, eIdle]; exact hni.1,
      hAct.trans hni.2⟩,
    fun d p => by change σc.curThread ∉ σc.readyQueues d p; rw [eCur, eQ]; exact hnq d p⟩

end

end Fl4Proofs.P3
