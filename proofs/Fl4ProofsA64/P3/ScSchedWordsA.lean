import Fl4ProofsA64.P3.ScSchedCtxA
import Fl4ProofsA64.P3.ScSelectA
import Fl4ProofsA64.P3.ScYieldQueueA

/-! Frame the local scheduler's cursor and timer word writes.
The ready bitmap, release list and all TCB/SC objects keep their views. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

private theorem nodeWriteReadsA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {o : U64} (oh : o.val < 4288)
    (aligned : o.val % 8 = 0) (v : U64) :
    let addr := L.nodeA s o
    let s' := L.wr s addr v
    WritesIn st s s' (· = addr) ∧
    (∀ c ∈ Z.Cs, ∀ k : U64, k.val < 4288 → k.val % 8 = 0 →
      L.mem s' (L.nodeAt s c k) = if c = L.cpu s ∧ k = o then v else L.mem s (L.nodeAt s c k)) ∧
    (L.ksb s).val ≤ addr.val ∧ addr.val < (L.ksb s).val + ksSizeA := by
  dsimp only
  obtain ⟨n, _, hn, cs⟩ := H.csN
  have lt c (hc : c ∈ Z.Cs) : c.val < 128 := by have := (cs c).1 hc; omega
  have ha := nodeAt_valSc (s := s) H.ksFit (lt _ H.sch.cpuCs) oh
  have kb := H.ksb_al
  have al : Aligned (L.nodeA s o) := by
    change Aligned (L.nodeAt s (L.cpu s) o)
    unfold Aligned
    rw [ha]
    omega
  refine ⟨writesIn_wr al, ?_, ?_, ?_⟩
  · intro c hc k hk hka
    by_cases eq : c = L.cpu s ∧ k = o
    · rw [if_pos eq, eq.1, eq.2]
      exact L.mem_wr_same al
    · rw [if_neg eq]
      have val := nodeAt_valSc (s := s) H.ksFit (lt _ hc) hk
      apply L.mem_wr_ne al (by unfold Aligned; rw [val]; omega)
      change (L.nodeAt s (L.cpu s) o).val ≠ (L.nodeAt s c k).val
      rw [ha, val]
      intro e
      apply eq
      exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  · change (L.ksb s).val ≤ (L.nodeAt s (L.cpu s) o).val
    rw [ha]; omega
  · change (L.nodeAt s (L.cpu s) o).val < _
    rw [ha]
    have := lt (L.cpu s) H.sch.cpuCs
    unfold ksSizeA; omega

private def nodeGhostA (Z : XSetsA) (m : McState) (o v : U64) : XSetsA :=
  { Z with
    curOf := if o = layout.node.CUR_THREAD then Function.update Z.curOf m.curCore (specPtr v) else Z.curOf
    curScOf := if o = layout.node.CUR_SC then Function.update Z.curScOf m.curCore (scNameA m v) else Z.curScOf }

private def nodeStateA (σ : State Unit) (m : McState) (o v : U64) : State Unit :=
  { σ with
    curThread := if o = layout.node.CUR_THREAD then specPtr v else σ.curThread
    curSc := if o = layout.node.CUR_SC then scNameA m v else σ.curSc
    reprogramTimer := if o = layout.node.REPROGRAM then decide (v ≠ 0#u64) else σ.reprogramTimer }

/-- [J] The selected words come from typed local threads and related SCs.
A cursor update only changes the local core's ghost cursor. The other
three writes keep both cursors. -/
theorem SchedSRA.finishNodeWriteA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {o : U64}
    (scope : o = layout.node.CUR_THREAD ∨ o = layout.node.CUR_SC ∨ o = layout.node.REPROGRAM ∨ o = layout.node.ARMED)
    (v : U64)
    (thread : o = layout.node.CUR_THREAD → v ∈ Z.T ∧ L.mem s (affA v) = L.cpu s)
    (sc : o = layout.node.CUR_SC → v ∈ Z.C) :
    let s' := L.wr s (L.nodeA s o) v
    SchedSRA st (nodeGhostA Z m o v) m κ s' (nodeStateA σ m o v) ∧
      WritesIn st s s' (· = L.nodeA s o) := by
  let s' := L.wr s (L.nodeA s o) v
  have os : o.val = 0 ∨ o.val = 24 ∨ o.val = 56 ∨ o.val = 80 := by
    rcases scope with e | e | e | e <;>
      simp [e, layout.node.CUR_THREAD, layout.node.CUR_SC, layout.node.REPROGRAM, layout.node.ARMED]
  obtain ⟨w, read, ain, aout⟩ := nodeWriteReadsA H.toSchedSRN (o := o) (by omega) (by omega) v
  have ks := w.1
  have cpu := w.2.1
  have nr (k : U64) (h : k.val < 4288) (hal : k.val % 8 = 0) :
      L.mem s' (L.nodeA s' k) = if k = o then v else L.mem s (L.nodeA s k) := by
    unfold LawfulStore.nodeA
    rw [cpu, nodeAt_of_ksb ks, read _ H.sch.cpuCs k h hal]
    simp
  obtain ⟨nK, gK, tK⟩ := H.toSchedSRN.keepW w (o0 := o) (by omega) (fun _ h => Or.inr h)
  have tw (t : U64) (ht : t ∈ Z.T) (k : U64) (h : k.val ≤ 4088) (hal : k.val % 8 = 0) :=
    tK t ht k (by omega) hal
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree ks (fun t ht => ⟨tw t ht 3480#u64 (by decide) (by decide), tw t ht 3488#u64 (by decide) (by decide)⟩)
      (fun c hc k h hal outside => nK c hc k h hal (by omega))
      (fun t ht => tw t ht 3592#u64 (by decide) (by decide)) (fun t ht => tw t ht 3520#u64 (by decide) (by decide))
      (fun t ht => tw t ht 3448#u64 (by decide) (by decide))
  simp only
  let T := if o = layout.node.CUR_THREAD then Function.update Z.curOf m.curCore (specPtr v) else Z.curOf
  let C := if o = layout.node.CUR_SC then Function.update Z.curScOf m.curCore (scNameA m v) else Z.curScOf
  let τ := { σ with
    curThread := if o = layout.node.CUR_THREAD then specPtr v else σ.curThread
    curSc := if o = layout.node.CUR_SC then scNameA m v else σ.curSc
    reprogramTimer := if o = layout.node.REPROGRAM then decide (v ≠ 0#u64) else σ.reprogramTimer }
  change SchedSRA st {Z with curOf := T, curScOf := C} m κ s' τ ∧ _
  have nt (k : U64) (h : k.val < 4288) (hal : k.val % 8 = 0) (ne : k ≠ o) :
      L.mem s' (L.nodeA s' k) = L.mem s (L.nodeA s k) := by rw [nr k h hal, if_neg ne]
  have outside (k : U64) (hk : k.val ≠ 0 ∧ k.val ≠ 24 ∧ k.val ≠ 56 ∧ k.val ≠ 80) : k ≠ o := by
    intro e
    subst e
    omega
  have ntc (c : U64) (hc : c ∈ Z.Cs) (k : U64) (h : k.val < 4288) (hal : k.val % 8 = 0) (ne : k ≠ o) :
      L.mem s' (L.nodeAt s' c k) = L.mem s (L.nodeAt s c k) := by
    rw [nodeAt_of_ksb ks, read c hc k h hal, if_neg (fun e => ne e.2)]
  have curRead : L.curW s' = if o = layout.node.CUR_THREAD then v else L.curW s := by
    change L.mem s' (L.nodeA s' layout.node.CUR_THREAD) = _
    rw [nr _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
    by_cases e : o = layout.node.CUR_THREAD <;> simp [e, Ne.symm] <;> rfl
  have scRead : L.cscW s' = if o = layout.node.CUR_SC then v else L.cscW s := by
    change L.mem s' (L.nodeA s' layout.node.CUR_SC) = _
    rw [nr _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
    by_cases e : o = layout.node.CUR_SC <;> simp [e, Ne.symm] <;> rfl
  have hcur : L.curW s' ∈ Z.T ∧ L.mem s (affA (L.curW s')) = L.cpu s := by
    rw [curRead]; split
    · exact thread ‹_›
    · exact ⟨H.curT, H.curOn⟩
  have hnew : L.cscW s' ∈ Z.C := by
    rw [scRead]; split
    · exact sc ‹_›
    · exact H.cscC
  have hc : (L.cpu s).val < 128 := by
    obtain ⟨n, _, hn, cs⟩ := H.csN
    have := (cs _).1 H.sch.cpuCs
    omega
  have scs : ScStateRelA st Z.C m s' τ := by
    have after := H.scr.wr_ks H.scp (b := L.nodeA s o) (by
      have eq := nodeAt_valSc (s := s) (c := L.cpu s) (o := o) H.ksFit hc (by omega : o.val < 4288)
      change (L.nodeAt s (L.cpu s) o).val % 8 = 0
      rw [eq]
      have := H.ksb_al
      omega) ⟨ain, aout⟩ v
    exact ⟨after.sc⟩
  have rd : RdA τ := RdA.of_eq H.rd rfl rfl rfl
  have actWord := nt layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
    (outside _ (by simp [layout.node.SCHED_ACTION]))
  have timeWord := nt layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    (outside _ (by simp [layout.node.CUR_TIME]))
  have idleWord := nt layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
    (outside _ (by simp [layout.node.IDLE_THREAD]))
  refine ⟨⟨{
    sch := ?_
    rest := ?_
    scr := scs
    scp := ?_
    thT := H.thT
    place := by rw [ks]; exact H.place
    csN := H.csN
    ksFit := by rw [ks]; exact H.ksFit
    curT := hcur.1
    core := hcore
    curOn := ?_
    run := H.run
    actOn := ?_
    cscC := hnew
    inv := H.inv.of_kheap rfl rfl
    scCore := ?_
    cscAll := fun c hc => by
      rw [nodeAt_of_ksb ks, read c hc _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
      split
      · rename_i e; exact sc e.2.symm
      · exact H.cscAll c hc }, rd⟩, w⟩
  · refine {
      core := by rw [cpu]; exact H.sch.core
      cpuCs := by rw [cpu]; exact H.sch.cpuCs
      curOfW := ?_
      curScOfW := ?_
      cur := ?_
      csc := ?_
      idle := ?_
      idleOf := ?_
      idleScOf := ?_
      act := ?_
      time := ?_
      aff := ?_
      affT := H.sch.affT
      tcb := ?_
      sc := ScStateRelA.schedSc scs
      scOff := H.sch.scOff }
    · intro c hc
      change T c.val = _
      rw [nodeAt_of_ksb ks, read c hc _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
      have ce : c.val = m.curCore ↔ c = L.cpu s := by
        rw [H.sch.core]; exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      unfold T
      by_cases e : o = layout.node.CUR_THREAD
      · rw [if_pos e]
        by_cases hc' : c = L.cpu s
        · rw [if_pos ⟨hc', e.symm⟩, (ce.2 hc'), Function.update_self]
        · rw [if_neg (fun h => hc' h.1), Function.update_of_ne (fun h => hc' (ce.1 h))]
          exact H.sch.curOfW c hc
      · rw [if_neg e, if_neg (fun h => e h.2.symm)]
        exact H.sch.curOfW c hc
    · intro c hc
      change C c.val = _
      rw [nodeAt_of_ksb ks, read c hc _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
      have ce : c.val = m.curCore ↔ c = L.cpu s := by
        rw [H.sch.core]; exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      unfold C
      by_cases e : o = layout.node.CUR_SC
      · rw [if_pos e]
        by_cases hc' : c = L.cpu s
        · rw [if_pos ⟨hc', e.symm⟩, (ce.2 hc'), Function.update_self]; rfl
        · rw [if_neg (fun h => hc' h.1), Function.update_of_ne (fun h => hc' (ce.1 h))]
          exact H.sch.curScOfW c hc
      · rw [if_neg e, if_neg (fun h => e h.2.symm)]
        exact H.sch.curScOfW c hc
    · change T m.curCore = τ.curThread
      unfold T τ
      by_cases e : o = layout.node.CUR_THREAD
      · simp only [if_pos e, Function.update_self]
      · simp only [if_neg e]
        exact H.sch.cur
    · change C m.curCore = τ.curSc
      unfold C τ
      by_cases e : o = layout.node.CUR_SC
      · simp only [if_pos e, Function.update_self]
      · simp only [if_neg e]
        exact H.sch.csc
    · change σ.idleThread = specPtr (L.mem s' (L.nodeA s' layout.node.IDLE_THREAD))
      rw [idleWord]; exact H.sch.idle
    · intro c hc
      rw [ntc c hc _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (outside _ (by simp [layout.node.IDLE_THREAD]))]
      exact H.sch.idleOf c hc
    · intro c hc
      rw [ntc c hc _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]) (outside _ (by simp [layout.node.IDLE_SC]))]
      exact H.sch.idleScOf c hc
    · change σ.schedulerAction = actOfA (L.mem s' (L.nodeA s' layout.node.SCHED_ACTION))
      rw [actWord]; exact H.sch.act
    · change σ.curTime = (L.mem s' (L.nodeA s' layout.node.CUR_TIME)).bv
      rw [timeWord]; exact H.sch.time
    · intro t ht
      rw [show affA t = wa t 3520#u64 from rfl, tw t ht _ (by decide) (by decide)]
      exact H.sch.aff t ht
    · intro t ht
      obtain ⟨x, hx, hsc⟩ := H.sch.tcb t ht
      refine ⟨x, hx, ?_⟩
      rw [scA_eq, tw t ht _ (by decide) (by decide), ← scA_eq]
      exact hsc
  · refine {
      rq := ?_
      rqDom := H.rest.rqDom
      rel := ?_
      consumed := ?_
      repr := ?_
      curDom := ?_
      domTime := ?_
      prio := ?_
      scMem := ?_
      refillMax := ScStateRelA.refillMax scs }
    · intro p hp
      rw [cpu]; exact H.rest.rq p hp
    · rw [cpu]; exact H.rest.rel
    · change σ.consumedTime = (L.mem s' (L.nodeA s' layout.node.CONSUMED)).bv
      rw [nt _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) (outside _ (by simp [layout.node.CONSUMED]))]
      exact H.rest.consumed
    · change (if o = layout.node.REPROGRAM then decide (v ≠ 0#u64) else σ.reprogramTimer) =
        decide (L.mem s' (L.nodeA s' layout.node.REPROGRAM) ≠ 0#u64)
      rw [nr _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]
      by_cases e : o = layout.node.REPROGRAM
      · simp [e]
      · rw [if_neg e, if_neg (Ne.symm e)]; exact H.rest.repr
    · rw [ks, gK 8#u64 (by decide) (by decide)]; exact H.rest.curDom
    · rw [ks, gK 16#u64 (by decide) (by decide)]; exact H.rest.domTime
    · intro t ht
      obtain ⟨x, hx, d, wd, wp⟩ := H.rest.prio t ht
      exact ⟨x, hx, d, (tw t ht 3432#u64 (by decide) (by decide)).trans wd,
        (congrArg UScalar.val (tw t ht 3448#u64 (by decide) (by decide))).trans wp⟩
    · intro t ht
      rw [scA_eq, tw t ht _ (by decide) (by decide), ← scA_eq]
      exact H.rest.scMem t ht
  · rw [ks]
    exact H.scp.of_kheap (fun _ _ => rfl)
  · rw [cpu, show affA (L.curW s') = wa (L.curW s') 3520#u64 from rfl, tw _ hcur.1 _ (by decide) (by decide)]
    exact hcur.2
  · intro t eq
    obtain ⟨ht, localT⟩ := H.actOn t eq
    exact ⟨ht, by rw [cpu, show affA t = wa t 3520#u64 from rfl, tw t ht _ (by decide) (by decide)]; exact localT⟩
  · intro c hc
    exact (w.mem_eq (H.scCoreFoot hc).1 (fun e => by
      have out := H.scp.ks_out (H.scCoreFoot hc).2
      change scCoreA c = L.nodeA s o at e
      rw [e] at out
      omega)).trans (H.scCore c hc)

private theorem finishNodeYieldA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {o : U64} (scope : o = layout.node.CUR_THREAD ∨ o = layout.node.CUR_SC ∨ o = layout.node.REPROGRAM ∨ o = layout.node.ARMED)
    (v : U64)
    (thread : o = layout.node.CUR_THREAD → v ∈ Z.T ∧ L.mem s (affA v) = L.cpu s)
    (sc : o = layout.node.CUR_SC → v ∈ Z.C) :
    let s' := L.wr s (L.nodeA s o) v
    let τ := nodeStateA σ m o v
    YieldQueueRelA (st := st) (nodeGhostA Z m o v) m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ := by
  obtain ⟨after, write⟩ := H.sched.finishNodeWriteA scope v thread sc
  let τ := nodeStateA σ m o v
  let s' := L.wr s (L.nodeA s o) v
  have h : o.val < 4288 := by
    rcases scope with rfl | rfl | rfl | rfl <;>
      simp [layout.node.REPROGRAM, layout.node.ARMED, layout.node.CUR_THREAD, layout.node.CUR_SC]
  have hI : o.val ≠ 120 ∧ o.val ≠ 128 := by
    rcases scope with rfl | rfl | rfl | rfl <;>
      simp [layout.node.REPROGRAM, layout.node.ARMED, layout.node.CUR_THREAD, layout.node.CUR_SC]
  have inside := H.sched.node_sks (o := o) H.sched.sch.cpuCs h hI
  have wf : WritesIn st s s' (SWrA (st := st) Z s) := by
    refine write.mono ?_
    rintro b rfl
    exact Or.inl inside
  obtain ⟨states, mcp, links⟩ := yieldQueueFrameA (σ' := τ) H.sched H.states H.mcp H.links rfl
    (wf.mono fun _ w => Or.inr w)
  exact ⟨⟨after, states, mcp, links⟩, MFrA.of_sw rfl wf⟩

private theorem threadNodeOffsetsA :
    layout.node.CUR_THREAD ≠ layout.node.CUR_SC ∧ layout.node.CUR_THREAD ≠ layout.node.REPROGRAM := by
  have zero : layout.node.CUR_THREAD.val = 0 := by unfold layout.node.CUR_THREAD; rfl
  have sc : layout.node.CUR_SC.val = 24 := by unfold layout.node.CUR_SC; rfl
  have timer : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  constructor
  · intro e
    have v : layout.node.CUR_THREAD.val = layout.node.CUR_SC.val := congrArg UScalar.val e
    omega
  · intro e
    have v : layout.node.CUR_THREAD.val = layout.node.REPROGRAM.val := congrArg UScalar.val e
    omega

private theorem threadNodeStateA (σ : State Unit) (m : McState) (t : U64) :
    nodeStateA σ m layout.node.CUR_THREAD t = {σ with curThread := specPtr t} := by
  unfold nodeStateA
  rw [if_pos rfl, if_neg threadNodeOffsetsA.1, if_neg threadNodeOffsetsA.2]

private theorem threadNodeCursorsA (Z : XSetsA) (m : McState) (t : U64) :
    nodeGhostA Z m layout.node.CUR_THREAD t =
      {Z with curOf := Function.update Z.curOf m.curCore (specPtr t)} := by
  unfold nodeGhostA
  rw [if_pos rfl, if_neg threadNodeOffsetsA.1]

set_option maxHeartbeats 45000 in
/-- Preserve the scheduler and yield relations when installing a typed,
local thread in the current cursor. -/
theorem setCurrentThreadWriteA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) :
    let s' := L.wr s (L.nodeA s layout.node.CUR_THREAD) t
    let τ := {σ with curThread := specPtr t}
    YieldQueueRelA (st := st) {Z with curOf := Function.update Z.curOf m.curCore (specPtr t)} m κ s' τ ∧
      MFrA (st := st) Z m s s' σ τ := by
  have h := finishNodeYieldA H (o := layout.node.CUR_THREAD) (Or.inl rfl) t
    (fun _ => ⟨ht, hon⟩) (fun e => (threadNodeOffsetsA.1 e).elim)
  rw [threadNodeCursorsA, threadNodeStateA] at h
  exact h

private theorem scNodeTimerA : layout.node.CUR_SC ≠ layout.node.REPROGRAM := by
  have sc : layout.node.CUR_SC.val = 24 := by unfold layout.node.CUR_SC; rfl
  have timer : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  intro e
  have v : layout.node.CUR_SC.val = layout.node.REPROGRAM.val := congrArg UScalar.val e
  omega

private theorem scNodeStateA (σ : State Unit) (m : McState) (c : U64) :
    nodeStateA σ m layout.node.CUR_SC c = {σ with curSc := scNameA m c} := by
  unfold nodeStateA
  rw [if_neg (Ne.symm threadNodeOffsetsA.1), if_pos rfl, if_neg scNodeTimerA]

private theorem scNodeCursorsA (Z : XSetsA) (m : McState) (c : U64) :
    nodeGhostA Z m layout.node.CUR_SC c =
      {Z with curScOf := Function.update Z.curScOf m.curCore (scNameA m c)} := by
  unfold nodeGhostA
  rw [if_neg (Ne.symm threadNodeOffsetsA.1), if_pos rfl]

/-- Install the selected SC after completing the outgoing charge. -/
theorem setCurrentScWriteA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {c : U64} (hc : c ∈ Z.C) :
    let s' := L.wr s (L.nodeA s layout.node.CUR_SC) c
    let τ := {σ with curSc := scNameA m c}
    YieldQueueRelA (st := st) {Z with curScOf := Function.update Z.curScOf m.curCore (scNameA m c)}
        m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ := by
  have h := finishNodeYieldA H (o := layout.node.CUR_SC) (Or.inr (Or.inl rfl)) c
    (fun e => ((Ne.symm threadNodeOffsetsA.1) e).elim) (fun _ => hc)
  rw [scNodeCursorsA, scNodeStateA] at h
  exact h

set_option maxHeartbeats 100000 in
set_option maxRecDepth 180 in
/-- The timer and armed words are in the current node and preserve the
ready queues, cursor, SCs, TCB states and yield links. -/
theorem writeSchedulerTimerA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {o : U64} (scope : o = layout.node.REPROGRAM ∨ o = layout.node.ARMED) (v : U64) :
    let s' := L.wr s (L.nodeA s o) v
    let τ := {σ with reprogramTimer := if o = layout.node.REPROGRAM then decide (v ≠ 0#u64) else σ.reprogramTimer}
    YieldQueueRelA (st := st) Z m κ s' τ ∧ MFrA (st := st) Z m s s' σ τ := by
  have h : o ≠ layout.node.CUR_THREAD ∧ o ≠ layout.node.CUR_SC := by
    rcases scope with rfl | rfl <;> simp [layout.node.REPROGRAM, layout.node.ARMED,
      layout.node.CUR_THREAD, layout.node.CUR_SC]
  have out := finishNodeYieldA H (Or.inr (Or.inr scope)) v (fun e => (h.1 e).elim) (fun e => (h.2 e).elim)
  simpa only [nodeGhostA, nodeStateA, if_neg h.1, if_neg h.2] using out

end

end Fl4ProofsA64.P3.Sched
