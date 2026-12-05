/-
P3 (AArch64, delete hooks W3, contract §77): **the Thread finaliser's `timer.remove` at the record** (slice 2,
step 1).

FL4's TCB timers have no spec counterpart (`Ext/Timer`: the spec does not keep the timer tree), so `timer.remove t` is
a concrete-only step. A64 P1's `timer.remove.tw` writes only the timer words `TW` (a TCB's words 3528–3575 and the
cores' node words 104 / 112, `TIMER_ROOT` / `TIMER_MIN`). These words are in `SchedStepNWA`, and the record holds
again at the same spec state.

Step 4's `objects.debug_remove t` is the same kind of step: the debug list has no spec counterpart, and P1's
`debug_remove.x` writes only `DbgW` (`DEBUG_NEXT` / `DEBUG_PREV`, +3576 / +3584, and the nodes' `DEBUG_TCBS`, +88).
Both write sets lie in `TDWA`.

* `TDWA`, `JStage3TA.tw_*A`: a `TDWA` word misses every word the record reads, except the three node words.
* `JStage3TA.sr_twA`: `SchedSRA` across timer writes. `SchedSRA.stable` does not apply because `SReadA` names every
  node word; `SchedSRN.rebuildG` reads only the node words below 56.
* `JStage3TA.rec_tdwA`: the record after a `TDWA` step, with its write set, `OSKeep` and the kept TCB words;
  `timerRm_recA` (`timer.remove t`) and `debugRm_recA` (`objects.debug_remove t`) instantiate it.

No new premise.
-/
import Fl4ProofsA64.P3.DelThrFrontA
import Fl4ProofsA64.P3.DelRvVrA
import Fl4ProofsA64.P1.QueueTimerSet
import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.QueueIpc
import Fl4ProofsA64.P1.QueueFinRvSt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- **The timer and debug-list words**: `timer.remove`'s `TW` and `debug_remove`'s `DbgW` together, a TCB's words
3528–3591 and a core's node words 88 / 104 / 112 (`DEBUG_TCBS`, `TIMER_ROOT`, `TIMER_MIN`). -/
def TDWA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (s : S) (b : U64) : Prop :=
  (∃ y ∈ Z.T, ∃ K : U64, 3528 ≤ K.val ∧ K.val < 3592 ∧ b = wa y K) ∨
    ∃ c ∈ Z.Cs, ∃ o : U64, (o.val = 88 ∨ o.val = 104 ∨ o.val = 112) ∧ b = L.nodeAt s c o

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A timer word's value: a TCB's word 3528–3575, or a core's node word 104 / 112. -/
theorem JStage3TA.tw_valA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) :
    (∃ y ∈ Z.T, y.val + 3528 ≤ b.val ∧ b.val < y.val + 3592) ∨
    ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 ∧
      ∃ c ∈ Z.Cs, ∃ o : U64, (o.val = 88 ∨ o.val = 104 ∨ o.val = 112) ∧ c.val < 128 ∧
        b.val = (L.ksb s).val + 223488 + c.val * 4288 + o.val) := by
  rcases hb with ⟨y, hy, K, k1, k2, rfl⟩ | ⟨c, hc, o, ho, rfl⟩
  · have hfit := (J.sr.core.tcbs y hy).fits
    have hv : (wa y K).val = y.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨y, hy, by omega, by omega⟩
  · obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
    have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
    have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl (o := o) (by omega)
    exact Or.inr ⟨by omega, by omega, c, hc, o, ho, hcl, hv⟩

/-- A timer word is no word of a TCB outside the timer fields. -/
theorem JStage3TA.tw_tcbA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) {u : U64} (hu : u ∈ Z.T) (h1 : u.val ≤ b.val)
    (h2 : b.val < u.val + 3528 ∨ (u.val + 3592 ≤ b.val ∧ b.val < u.val + 4096)) : False := by
  have hks := J.sr.tcb_ks hu
  have hksz : ksSizeA = 788736 := rfl
  rcases J.tw_valA hb with ⟨y, hy, y1, y2⟩ | ⟨k1, k2, -⟩
  · by_cases e : u = y
    · subst e; omega
    · have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  · omega

/-- A timer word of the TCB form, by offset. -/
theorem JStage3TA.tw_tcbKA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {u : U64} (hu : u ∈ Z.T)
    {K : U64} (hK : K.val < 4096) (hK' : K.val < 3528 ∨ 3592 ≤ K.val)
    (hb : TDWA st Z s (wa u K)) : False := by
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  exact J.tw_tcbA hb hu (by omega) (by omega)

/-- A timer word is in no typed `other` object (IPC objects, IPC buffers). -/
theorem JStage3TA.tw_otherA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) {e : U64} {len : Nat} (he : Z.th e = some (.other len))
    (h1 : e.val ≤ b.val) (h2 : b.val < e.val + len) : False := by
  have P := J.sr.place
  have hsz : ObjKindA.size (.other len) = len := rfl
  rcases J.tw_valA hb with ⟨y, hy, y1, y2⟩ | ⟨k1, k2, -⟩
  · have hth : Z.th y = some .tcb := (J.sr.thT y).2 hy
    have hne : y ≠ e := fun h => by subst h; rw [hth] at he; cases he
    have := P.apart y e .tcb (.other len) hth he hne
    have hsz' : ObjKindA.size .tcb = 4096 := rfl
    omega
  · have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
    have hksz : ksSizeA = 788736 := rfl
    omega

theorem JStage3TA.tw_ipcA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) (h : IpcObjWA N E Rp b) : False := by
  rcases h with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
  · exact J.tw_otherA hb (J.ipcPlace.notification q hq) h1 h2
  · exact J.tw_otherA hb (J.ipcPlace.endpoint q hq) h1 h2
  · exact J.tw_otherA hb (J.ipcPlace.reply q hq) h1 h2

theorem JStage3TA.tw_bufA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) (h : BufW Bf b) : False := by
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b h
  exact J.tw_otherA hb he e1 e2

theorem JStage3TA.tw_scA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) (h : ScFootA Z.C m σ b) : False := by
  have hksz : ksSizeA = 788736 := rfl
  rcases J.tw_valA hb with ⟨y, hy, y1, y2⟩ | ⟨k1, k2, -⟩
  · have := J.sr.scp.th_out h ((J.sr.thT y).2 hy)
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  · have := J.sr.scp.ks_out h
    omega

/-- A timer word is no other node word. -/
theorem JStage3TA.tw_nodeA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288) (h0 : o.val ≠ 88)
    (h1 : o.val ≠ 104) (h2 : o.val ≠ 112) (e : b = L.nodeAt s c o) : False := by
  obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
  have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
  have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
  rw [← e] at hv
  have hksz : ksSizeA = 788736 := rfl
  rcases J.tw_valA hb with ⟨y, hy, y1, y2⟩ | ⟨k1, k2, c', hc', o', ho', hcl', hv'⟩
  · have := J.sr.tcb_ks hy
    omega
  · omega

/-- A timer word is not in the global words below the nodes. -/
theorem JStage3TA.tw_ksLowA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64}
    (hb : TDWA st Z s b) (h1 : (L.ksb s).val ≤ b.val)
    (h2 : b.val < (L.ksb s).val + 223488) : False := by
  have hksz : ksSizeA = 788736 := rfl
  rcases J.tw_valA hb with ⟨y, hy, y1, y2⟩ | ⟨k1, k2, -⟩
  · have := J.sr.tcb_ks hy
    omega
  · omega

/-- **`SchedSRA` across timer writes** (module docstring). -/
theorem JStage3TA.sr_twA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (TDWA st Z s)) : SchedSRA st Z m κ s' σ := by
  have H := J.sr
  have kp : ∀ b, Aligned b → (TDWA st Z s b → False) → L.mem s' b = L.mem s b :=
    fun b hb hn => w.mem_eq hb hn
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h8 h2 =>
    kp _ (field_aligned (H.core.tcbs t ht) h1 h8) (J.tw_tcbKA ht h1 h2)
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 → o.val ≠ 104 → o.val ≠ 112 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) :=
    fun c hc o ho h8 h0 h1 h2 => kp _ (nodeAt_aligned (H.core.nodes c hc) ho h8) fun hb =>
      J.tw_nodeA hb hc ho h0 h1 h2 rfl
  have hkb := H.ksb_al
  have hf := H.ksFit
  have gK : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    exact kp _ (by unfold Aligned; rw [hv]; omega) fun hb => J.tw_ksLowA hb (by omega) (by omega)
  have scK : ∀ b, Aligned b → ScFootA Z.C m σ b → L.mem s' b = L.mem s b :=
    fun b hb hs => kp b hb fun h => J.tw_scA h hs
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree w.1 (fun y hy => ⟨tK y hy 3480#u64 (by simp) (by simp) (by simp),
        tK y hy 3488#u64 (by simp) (by simp) (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by omega) (by omega) (by omega))
      (fun y hy => tK y hy 3592#u64 (by simp) (by simp) (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp) (by simp) (by simp))
      (fun y hy => tK y hy 3448#u64 (by simp) (by simp) (by simp))
  have e3464 : ∀ t ∈ Z.T, L.mem s' (scA t) = L.mem s (scA t) :=
    fun t ht => tK t ht 3464#u64 (by simp) (by simp) (by simp)
  refine ⟨H.toSchedSRN.rebuildG (Q' := Z.Q) (R' := Z.R) w.1 w.2.1
    (fun c hc o h1 h2 _ _ => nK c hc o (by omega) h2 (by omega) (by omega) (by omega)) gK
    (fun t ht K hK => by
      rcases hK with rfl | rfl | rfl
      · exact tK t ht _ (by simp) (by simp) (by simp)
      · exact tK t ht _ (by simp) (by simp) (by simp)
      · exact tK t ht _ (by simp) (by simp) (by simp))
    (H.scr.frame scK (fun _ _ => rfl)) H.scp (fun t ht x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by
      obtain ⟨x, h1, h3⟩ := H.sch.tcb t ht
      exact ⟨x, h1, by rw [e3464 t ht]; exact h3⟩)
    (fun t ht h => by
      rw [e3464 t ht] at h ⊢
      exact H.rest.scMem t ht h)
    (SFixA.refl σ) ?_ ?_ H.actOn H.inv hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun c hc => scK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2), H.rd⟩
  · rw [nK _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
      (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]
    exact H.rest.repr
  · rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
    exact H.sch.act

set_option maxHeartbeats 1000000 in
/-- **The record across a step writing only `TDWA` words** (`timer.remove`, `debug_remove`), given P1's `BlkOK` and
the run-VCPU words at the end. The spec state is unchanged. -/
theorem JStage3TA.rec_tdwA [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) {s' : S}
    (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (rv : RvSt st Z.T s s') (w0 : WritesIn st s s' (TDWA st Z s)) :
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ m ∧
      WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ OSKeep st OS s s' ∧
      (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
        L.mem s' (wa u K) = L.mem s (wa u K)) := by
  have hP := J.iplaced
  have kp : ∀ b, Aligned b → (TDWA st Z s b → False) → L.mem s' b = L.mem s b :=
    fun b hb hn => w0.mem_eq hb hn
  have tK : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h8 h2 =>
    kp _ (field_aligned (J.sr.core.tcbs u hu) h1 h8) (J.tw_tcbKA hu h1 h2)
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w0.mono fun b hb => by
    rcases hb with ⟨y, hy, K, k1, k2, rfl⟩ | ⟨c, hc, o, ho, rfl⟩
    · have hfit := (J.sr.core.tcbs y hy).fits
      have hv : ∀ K' : U64, K'.val < 4096 → (wa y K').val = y.val + K'.val := fun K' h => by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have v1 := hv K (by omega)
      have v2 := hv 3664#u64 (by simp)
      have v3 := hv 3672#u64 (by simp)
      have c1 : (3664#u64 : U64).val = 3664 := by simp
      have c2 : (3672#u64 : U64).val = 3672 := by simp
      refine Or.inl (Or.inr ⟨y, hy, by omega, by omega, fun e => ?_, fun e => ?_⟩)
      · have := congrArg UScalar.val e
        omega
      · unfold runVcpuA at e
        have := congrArg UScalar.val e
        omega
    · exact Or.inl (Or.inl (Or.inr (Or.inl (J.sr.node_sks hc (by omega)))))
  have kb : L.ksb s' = L.ksb s := w.1
  have H2 : SchedSRA st Z m κ s' σ := J.sr_twA w0
  have rv' : RunVcpuInv st Z.T s' := J.runVcpu.rvSt rv
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨Q0, R0, h⟩ := blk'.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H2.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ := by
    refine J.ep.frame hP.e (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl⟩, fun p x hk => ⟨x, hk, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rcases hf with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, ⟨h1, h2⟩ | h⟩ | h
    · exact J.tw_ipcA htw (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact J.tw_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · unfold TOffN at h2
      exact J.tw_tcbA htw hu h1 (Or.inl (by omega))
    · unfold TL at h
      exact J.tw_tcbA htw hu (by omega) (Or.inl (by omega))
    · exact J.tw_bufA htw h
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ := by
    refine J.ntfn.frame hP.n (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl, rfl, rfl⟩⟩
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, e⟩
    · exact J.tw_ipcA htw (Or.inl ⟨q, hq, h1, by omega⟩)
    · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [tBlockA_eq] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [badgeRegA_eq] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [prioA_eq'] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [nextEp_eq] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [prevEp_eq] at htw; exact J.tw_tcbKA hu (by simp) (Or.inl (by simp)) htw
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x n hk => ⟨x, n, hk, rfl⟩) (fun r _ x hk => ⟨x, hk, rfl⟩)
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o o1 o2
      have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine kp _ ?_ fun htw => J.tw_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
      show (wa r o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have buf : BufCover st Z.T Bf s' σ :=
    J.bufCover_wA w0 (fun u hu K hK htw => J.tw_tcbKA hu (by omega) (Or.inl (by omega)) htw)
      (fun q z h => ⟨z, h, rfl, rfl⟩)
  have mcp : McpRelA Z.T m (L.mem s') σ := fun u hu => by
    obtain ⟨x, hx, he, hf⟩ := J.mcp u hu
    have e : L.mem s' (mcpA u) = L.mem s (mcpA u) := tK u hu 3440#u64 (by simp) (by simp) (by simp)
    have ef : L.mem s' (flagsA u) = L.mem s (flagsA u) := tK u hu 3456#u64 (by simp) (by simp) (by simp)
    exact ⟨x, hx, by rw [e]; exact he, fun g => (hf g).keep ef rfl⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ := by
    have k : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) :=
      fun u hu => tK u hu 3472#u64 (by simp) (by simp) (by simp)
    refine ⟨fun u hu => ?_, fun u hu hnz => ?_, fun c hc y n hy p hp => ?_⟩
    · obtain ⟨x, hx, he⟩ := J.yieldRel.tcb u hu
      exact ⟨x, hx, by rw [k u hu]; exact he⟩
    · rw [k u hu] at hnz ⊢
      exact J.yieldRel.toSc u hu hnz
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc y n hy p hp
      exact ⟨u, hu, e1, by rw [k u hu]; exact e2⟩
  have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack sc, RBlk st s' q :=
    J.vr_specA blk' (fun _ _ h => h) (fun _ _ _ _ _ _ _ x0 _ hx0 _ => ⟨x0, hx0, rfl⟩) ep
      (fun c hc => tK c hc 3360#u64 (by simp) (by simp) (by simp))
  have bq : BlkQueuedA Z.T E N (L.mem s') σ :=
    J.blkQ.keepA (fun u hu => by rw [Notif.tBlockA_eq]; exact tK u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u hu x' hx' => Or.inr ⟨x', hx', rfl⟩) (fun _ _ h => h) (fun _ _ h => h)
  have j := J.j57_stepNWA w σ
  exact ⟨JStage3TA.of_schedWrN (blkQ := bq) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
      (s' := s') (a' := a) (σ' := σ) w (SpecSchedA.refl _) (SSzA.refl _) (QKeepA.refl _) rfl J.j.1.ar (fun _ _ => rfl) J.bufAl
      (J.ent_stepNWA w blk') sq poolOff H2 J.scCov ep ntfn reply buf J.idleNoFault mcp yr J.sinv J.sidle rv' hvr
      J.noSwitch J.sact j.1 j.2,
    w, J.sigW_osKeepA w, tK⟩


/-- **The record across `timer.remove t`** (module docstring). The spec state is unchanged. -/
theorem JStage3TA.timerRm_recA [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) :
    timer.remove st s t ⦃ s' =>
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ m ∧
      WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ OSKeep st OS s s' ∧
      (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
        L.mem s' (wa u K) = L.mem s (wa u K)) ⦄ := by
  have blk := J.blkA
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  refine WP.spec_mono (WP.spec_and (Fl4ProofsA64.P1.timer.remove.tw (st := st) s t blk.tinv htH)
    (Fl4ProofsA64.P1.timer.remove.rvst (st := st) s t blk.tinv htH)) ?_
  rintro s' ⟨⟨blk', w0⟩, -, rv⟩
  rw [J.tcbs] at w0 rv
  exact J.rec_tdwA blk' rv (w0.mono fun b hb => by
    rcases hb with ⟨y, hy, K, k1, k2, e⟩ | ⟨c, hc, o, ho, e⟩
    · exact Or.inl ⟨y, hy, K, k1, by omega, e⟩
    · exact Or.inr ⟨c, hc, o, by omega, e⟩)

/-- **The record across `objects.debug_remove t`** (slice 2, step 4): the debug list has no spec counterpart, and
`debug_remove` writes only `DbgW` words (`DEBUG_NEXT` +3576, `DEBUG_PREV` +3584, the nodes' `DEBUG_TCBS` +88). -/
theorem JStage3TA.debugRm_recA [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) :
    objects.debug_remove st s t ⦃ s' =>
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ m ∧
      WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ OSKeep st OS s s' ∧
      (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
        L.mem s' (wa u K) = L.mem s (wa u K)) ⦄ := by
  have blk := J.blkA
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  refine WP.spec_mono (WP.spec_and (Fl4ProofsA64.P1.objects.debug_remove.x (st := st) (X := ∅) s t blk htH)
    (Fl4ProofsA64.P1.objects.debug_remove.rvst (st := st) s t blk htH)) ?_
  rintro s' ⟨⟨blk', -, w0⟩, rv⟩
  rw [J.tcbs] at w0 rv
  have h88 : layout.node.DEBUG_TCBS = 88#u64 := by simp [layout.node.DEBUG_TCBS]
  exact J.rec_tdwA blk' rv (w0.mono fun b hb => by
    rcases hb with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
    · exact Or.inl ⟨y, hy, 3576#u64, by simp, by simp, e⟩
    · exact Or.inl ⟨y, hy, 3584#u64, by simp, by simp, e⟩
    · exact Or.inr ⟨c, hc, layout.node.DEBUG_TCBS, Or.inl (by rw [h88]; simp), e⟩)

end

end

end Fl4ProofsA64.P3
