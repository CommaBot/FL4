/-
Machine-checked equivalence between `L4vRefA64.Spec.SchedContext_A` and `Fl4SpecA64.SchedContext`.

- All non-`reply_from_kernel` operations in `SchedContext_A` are proved directly against
  unmodified `L4vRefA64.Spec.SchedContext_A`.
- The 4 operations downstream of `reply_from_kernel` (Delta #2: `set_consumed`,
  `complete_yield_to`, `sched_context_unbind_yield_from`, `unbind_from_sc`) are proved
  parameterized by any equivalent `reply_from_kernel` (instantiated with
  `Patched.reply_from_kernel`).
- For `update_refill_tl`, `refill_budget_check_round_robin`, `refill_update`, and
  `merge_nonoverlapping_head_refill` / `head_insufficient_loop`, we state the exact
  l4v refill-list side conditions (`HasNonEmptyRefills` / `HeadInsuffSafe`) because
  `holHd [] = holUndefined` vs `the [].head? = undefined` inhabit distinct types
  (`Structures_A.refill` vs `Refill`).
-/
import L4vRefA64.Spec.SchedContext_A
import L4vRefA64.Patched
import Fl4SpecA64.SchedContext

namespace L4vRefA64.Equiv.SchedContext

open L4vRefA64.Prim
open L4vRefA64.Rel
open L4vRefA64.Spec
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Patched
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Pure Helpers -/

theorem refillsSum_eq (rf : List Structures_A.refill) :
    Fl4SpecA64.refillsSum (rf.map embRefill) = SchedContext_A.refills_sum rf := by
  unfold Fl4SpecA64.refillsSum SchedContext_A.refills_sum
  induction rf with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, holListMap, holSumList] at ih ⊢
    change r.r_amount + (List.map Refill.rAmount (List.map embRefill rs)).sum =
      HolAdd.addVal r.r_amount (holSumList (List.map Structures_A.refill_ext.r_amount rs))
    rw [ih]; rfl

theorem maxRefillsCap_eq (cap : Structures_A.cap) :
    Fl4SpecA64.maxRefillsCap (embCap cap) = SchedContext_A.max_refills_cap cap := by
  cases cap with
  | SchedContextCap sc sz =>
    unfold Fl4SpecA64.maxRefillsCap SchedContext_A.max_refills_cap
    simp only [embCap, Structures_A.case_cap]
    rw [minSchedContextBits_eq, maxNumRefills_eq]
    rfl
  | _ => rfl

/-! ## Monadic `SchedContext_A` Operations -/

section SchedContextMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem readReadyTime_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (SchedContext_A.read_ready_time scPtr) (Fl4SpecA64.readReadyTime scPtr) := by
  unfold SchedContext_A.read_ready_time Fl4SpecA64.readReadyTime
  refine lookup_bind (readRefillHead_equiv scPtr) fun hH hL hh => ?_
  subst hh
  exact lookup_oreturn (by cases hH; rfl)

theorem readTcbReadyTime_equiv (tcbPtr : ObjRef) :
    LookupRel SR Eq
      (SchedContext_A.read_tcb_ready_time tcbPtr) (Fl4SpecA64.readTcbReadyTime tcbPtr) := by
  unfold SchedContext_A.read_tcb_ready_time Fl4SpecA64.readTcbReadyTime
  refine lookup_bind
    (threadRead_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      (fH := Structures_A.tcb_ext.tcb_sched_context) (fL := Tcb.tcbSchedContext) (fun _ => rfl) tcbPtr)
    fun oH oL ho => ?_
  subst ho
  refine lookup_bind (lookup_oassert' (by simp [holNot_eq_true, ne_eq, holEq_eq_true]))
    fun _ _ _ => ?_
  have hthe : holTheOpt oH = the oH := by cases oH <;> rfl
  rw [hthe]
  exact readReadyTime_equiv (the oH)

theorem readyTimesAppend_equiv (tptr : ObjRef) (qs : List ObjRef) :
    MRel SR Eq
      (SchedContext_A.ready_times_append tptr qs) (Fl4SpecA64.readyTimesAppend tptr qs) := by
  unfold SchedContext_A.ready_times_append Fl4SpecA64.readyTimesAppend
  exact orderedInsert_equiv (β := BitVec 64) tptr qs
    (fun x => readTcbReadyTime_equiv x)
    (fun x y => by unfold holLe HolOrd.leVal; rfl)

theorem tcbReleaseEnqueue_equiv (tcbPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.tcb_release_enqueue tcbPtr) (Fl4SpecA64.tcbReleaseEnqueue tcbPtr) := by
  unfold SchedContext_A.tcb_release_enqueue Fl4SpecA64.tcbReleaseEnqueue
  refine mrel_bind (mrel_gets fun _ _ hs => hs.releaseQueue_eq.symm) fun qH qL hq => ?_
  subst hq
  refine mrel_bind (readyTimesAppend_equiv tcbPtr qH) fun q'H q'L hq' => ?_
  subst hq'
  refine mrel_kbind (setReleaseQueue_equiv q'H) ?_
  have hhd1 : holHd q'H = the q'H.head? := by cases q'H <;> rfl
  have hhd2 : holHd qH = the qH.head? := by cases qH <;> rfl
  refine mrel_when (by simp [holDisj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true, hhd1, hhd2])
    fun _ => mrel_modify fun _ _ hs => { hs with reprogramTimer_eq := rfl }

theorem refillSize_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.refill_size scPtr) (Fl4SpecA64.refillSize scPtr) := by
  unfold SchedContext_A.refill_size Fl4SpecA64.refillSize
  refine mrel_bind (getRefills_equiv scPtr) fun rH rL hr => ?_
  rw [listRel_funRel] at hr; subst hr
  exact mrel_return (by simp [holSize_list])

theorem refillFull_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.refill_full scPtr) (Fl4SpecA64.refillFull scPtr) := by
  unfold SchedContext_A.refill_full Fl4SpecA64.refillFull
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  exact mrel_return (by
    apply Bool.eq_iff_iff.mpr
    simp [holEq_eq_true, holSize_list, embSchedContext])

theorem refillSingle_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.refill_single scPtr) (Fl4SpecA64.refillSingle scPtr) := by
  unfold SchedContext_A.refill_single Fl4SpecA64.refillSingle
  refine mrel_bind (refillSize_equiv scPtr) fun szH szL hsz => ?_
  subst hsz
  exact mrel_return (by
    apply Bool.eq_iff_iff.mpr
    simp [holEq_eq_true, HolOne.oneVal])

theorem refillSum_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.refill_sum scPtr) (Fl4SpecA64.refillSum scPtr) := by
  unfold SchedContext_A.refill_sum Fl4SpecA64.refillSum
  refine mrel_bind (getRefills_equiv scPtr) fun rH rL hr => ?_
  rw [listRel_funRel] at hr; subst hr
  exact mrel_return (by simp only [refillsSum_eq])

theorem setRefills_equiv (scPtr : ObjRef) (refills : List Structures_A.refill) :
    MRel SR Eq
      (SchedContext_A.set_refills scPtr refills)
      (Fl4SpecA64.setRefills scPtr (refills.map embRefill)) := by
  unfold SchedContext_A.set_refills Fl4SpecA64.setRefills Fl4SpecA64.setScObjRef
  exact updateSchedContext_equiv (fun _ => rfl) scPtr

theorem refillAddTail_equiv (scPtr : ObjRef) (newRefill : Structures_A.refill) :
    MRel SR Eq
      (SchedContext_A.refill_add_tail scPtr newRefill)
      (Fl4SpecA64.refillAddTail scPtr (embRefill newRefill)) := by
  unfold SchedContext_A.refill_add_tail Fl4SpecA64.refillAddTail
  exact updateSchedContext_equiv (fun sc => by
    simp [embSchedContext, Structures_A.sched_context.sc_refills_update,
      Fl4SpecA64.scRefillsUpdate, holListAppend]) scPtr

private theorem setObject_kheap {p : ObjRef} {obj : Structures_A.kernel_object}
    {sH sH' : Structures_A.state ZH} {a : Unit}
    (hm : (a, sH') ∈ (KHeap_A.set_object p obj sH).1) :
    sH' = Structures_A.abstract_state.kheap_update (fun _ => holFunUpd sH.kheap p (some obj)) sH := by
  unfold KHeap_A.set_object KHeap_A.get_object KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap p with
  | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail] at hm
  | some kobj =>
    cases ha : holEq (Structures_A.a_type kobj) (Structures_A.a_type obj) with
    | false =>
      simp only [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holAssert, holReturn] at hm
      rcases hm with ⟨⟨k1, s1⟩, hm1, _, ⟨hfalse, _⟩, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨rfl, rfl⟩
      rw [ha] at hfalse
      exact absurd hfalse Bool.false_ne_true
    | true =>
      simp [hk, ha, holFunApp, holBind, holGetsThe, holAssertOpt, holAssert, holGet, holPut,
        holReturn, holKBind] at hm
      exact hm.2

private theorem updateSchedContext_kheap {p : ObjRef}
    {f : Structures_A.sched_context → Structures_A.sched_context}
    {sH sH' : Structures_A.state ZH} {a : Unit}
    (hm : (a, sH') ∈ (KHeap_A.update_sched_context p f sH).1) :
    ∃ sc n, sH.kheap p = some (.SchedContext sc n) ∧
      sH' = Structures_A.abstract_state.kheap_update
        (fun _ => holFunUpd sH.kheap p (some (.SchedContext (f sc) n))) sH := by
  unfold KHeap_A.update_sched_context KHeap_A.get_object KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap p with
  | none => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holFail] at hm
  | some ko =>
    cases ko with
    | SchedContext sc n =>
      simp only [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn,
        Structures_A.case_kernel_object, Set.mem_singleton_iff] at hm
      rcases hm with ⟨⟨_, _⟩, hm1, hset⟩
      cases hm1
      exact ⟨sc, n, rfl, setObject_kheap hset⟩
    | _ => simp [hk, holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, holFail,
        Structures_A.case_kernel_object] at hm

theorem updateRefillTl_equiv_nonEmpty (scPtr : ObjRef)
    {fH : Structures_A.refill → Structures_A.refill} {fL : Refill → Refill}
    (hf : ∀ r, fL (embRefill r) = embRefill (fH r)) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (SchedContext_A.update_refill_tl scPtr fH) (Fl4SpecA64.updateRefillTl scPtr fL) := by
  intro sH sL ⟨hs, sc, n, hkh, hne⟩
  have hkhL : sL.kheap scPtr = some (.schedContext (embSchedContext sc) n) := by
    rw [hs.kheap_eq scPtr, hkh]; rfl
  have hlast : ∀ (l : List Structures_A.refill), l ≠ [] →
      (l.map embRefill).dropLast ++ [fL (the (l.map embRefill).getLast?)] =
      (l.dropLast ++ [fH (holLast l)]).map embRefill := by
    intro l hl
    have hgl : (l.map embRefill).getLast? = (l.getLast?).map embRefill := by
      induction l with
      | nil => exact absurd rfl hl
      | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs =>
          simp only [List.map_cons, List.getLast?_cons_cons]
          exact ih (by simp)
    have hdl : (l.map embRefill).dropLast = l.dropLast.map embRefill := by
      rw [List.map_dropLast]
    rw [hdl, hgl, List.map_append, List.map_cons, List.map_nil]
    congr 1; congr 1
    cases hg : l.getLast? with
    | none =>
      exfalso; apply hl
      exact List.getLast?_eq_none_iff.mp hg
    | some r =>
      simp [holLast, holTheOpt, the, hg, hf]
  let sc'H := Structures_A.sched_context.sc_refills_update
    (fun refills => holListAppend (holButlast refills) [fH (holLast refills)]) sc
  let sc'L := scRefillsUpdate
    (fun refills => refills.dropLast ++ [fL (the refills.getLast?)]) (embSchedContext sc)
  have hsc' : sc'L = embSchedContext sc'H := by
    simp only [sc'L, sc'H, embSchedContext, scRefillsUpdate,
      Structures_A.sched_context.sc_refills_update, holListAppend, holButlast]
    congr 1
    exact hlast sc.sc_refills hne
  have hne' : sc'H.sc_refills ≠ [] := by
    simp [sc'H, Structures_A.sched_context.sc_refills_update, holListAppend]
  have hstep := setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
    scPtr (.SchedContext sc'H n) sH sL hs
  have hH_eq : SchedContext_A.update_refill_tl scPtr fH sH =
      KHeap_A.set_object scPtr (.SchedContext sc'H n) sH := by
    unfold SchedContext_A.update_refill_tl KHeap_A.update_sched_context
      KHeap_A.get_object KHeap_A.read_object holSwp
    simp [holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, hkh,
      Structures_A.case_kernel_object, sc'H]
  have hL_eq : Fl4SpecA64.updateRefillTl scPtr fL sL =
      Fl4SpecA64.setObject scPtr (.schedContext sc'L n) sL := by
    unfold Fl4SpecA64.updateRefillTl Fl4SpecA64.updateSchedContext
      Fl4SpecA64.getObject Fl4SpecA64.readObject
    simp [Bind.bind, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, hkhL, sc'L]
  rw [hH_eq, hL_eq, hsc']
  refine ⟨hstep.1, ?_, ?_⟩
  · intro aH sH' hmH
    obtain ⟨aL, sL', hmL, ha, hs'⟩ := hstep.2.1 aH sH' hmH
    have heq := setObject_kheap hmH
    have hkh' : sH'.kheap scPtr = some (.SchedContext sc'H n) := by
      rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq]
    exact ⟨aL, sL', hmL, ha, hs', ⟨sc'H, n, hkh', hne'⟩⟩
  · intro aL sL' hmL
    obtain ⟨aH, sH', hmH, ha, hs'⟩ := hstep.2.2 aL sL' hmL
    have heq := setObject_kheap hmH
    have hkh' : sH'.kheap scPtr = some (.SchedContext sc'H n) := by
      rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq]
    exact ⟨aH, sH', hmH, ha, hs', ⟨sc'H, n, hkh', hne'⟩⟩

theorem setRefillHd_equiv_nonEmpty (scPtr : ObjRef) (new : Structures_A.refill) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (SchedContext_A.set_refill_hd scPtr new)
      (Fl4SpecA64.setRefillHd scPtr (embRefill new)) :=
  updateRefillHd_equiv_nonEmpty scPtr (fun _ => rfl)

theorem setRefillTl_equiv_nonEmpty (scPtr : ObjRef) (new : Structures_A.refill) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (SchedContext_A.set_refill_tl scPtr new)
      (Fl4SpecA64.setRefillTl scPtr (embRefill new)) :=
  updateRefillTl_equiv_nonEmpty scPtr (fun _ => rfl)

theorem maybeAddEmptyTail_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.maybe_add_empty_tail scPtr) (Fl4SpecA64.maybeAddEmptyTail scPtr) := by
  unfold SchedContext_A.maybe_add_empty_tail Fl4SpecA64.maybeAddEmptyTail
  refine mrel_bind (isRoundRobin_equiv scPtr) fun rH rL hr => ?_
  subst hr
  simp only [holFunApp]
  refine mrel_when (by simp) fun _ => ?_
  refine mrel_bind (getRefillHead_equiv scPtr) fun hH hL hh => ?_
  subst hh
  refine mrel_bind (mrel_return (Ra := FunRel embRefill) (by rfl)) fun eH eL he => ?_
  subst he
  exact refillAddTail_equiv scPtr eH

theorem refillNew_equiv (scPtr : ObjRef) (maxRefills : Nat) (budget period : Ticks) :
    MRel SR Eq
      (SchedContext_A.refill_new scPtr maxRefills budget period)
      (Fl4SpecA64.refillNew scPtr maxRefills budget period) := by
  unfold SchedContext_A.refill_new Fl4SpecA64.refillNew Fl4SpecA64.setScObjRef
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curTime_eq.symm) fun tH tL ht => ?_
  subst ht
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  refine mrel_bind (mrel_return (Ra := FunRel embRefill) (by rfl)) fun rH rL hr => ?_
  subst hr
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  exact maybeAddEmptyTail_equiv scPtr

/-- Pointwise monad relation step (used by `mrel_bind_post` to thread state postconditions). -/
def MRelStep {σH σL αH αL : Type} (Rs : σH → σL → Prop) (Ra : αH → αL → Prop)
    (rH : Set (αH × σH) × Bool) (rL : Set (αL × σL) × Prop) : Prop :=
  (rH.2 = true ↔ rL.2) ∧
  (∀ aH sH', (aH, sH') ∈ rH.1 → ∃ aL sL', (aL, sL') ∈ rL.1 ∧ Ra aH aL ∧ Rs sH' sL') ∧
  (∀ aL sL', (aL, sL') ∈ rL.1 → ∃ aH sH', (aH, sH') ∈ rH.1 ∧ Ra aH aL ∧ Rs sH' sL')

theorem mrelStep_bind {σH σL αH αL βH βL : Type}
    {Rs Rs' : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs' Ra (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH' sL', Rs' sH' sL' → MRelStep Rs Rb (fH aH sH') (fL aL sL')) :
    MRelStep Rs Rb (holBind mH fH sH) (NonDet.bind mL fL sL) := by
  obtain ⟨hfm, hm1, hm2⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · simp only [holBind, NonDet.bind, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨aH, sH'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mp h)
      · obtain ⟨aL, sL', hmemL, ha, hs'⟩ := hm1 aH sH' hmem
        exact Or.inr ⟨(aL, sL'), hmemL, (hf aH aL ha sH' sL' hs').1.mp hfail⟩
    · rintro (h | ⟨⟨aL, sL'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mpr h)
      · obtain ⟨aH, sH', hmemH, ha, hs'⟩ := hm2 aL sL' hmem
        exact Or.inr ⟨(aH, sH'), hmemH, (hf aH aL ha sH' sL' hs').1.mpr hfail⟩
  · intro bH sH'' hmem
    simp only [holBind, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨⟨aH, sH'⟩, hmem1, hmem2⟩
    obtain ⟨aL, sL', hmem1L, ha, hs'⟩ := hm1 aH sH' hmem1
    obtain ⟨bL, sL'', hmem2L, hb, hs''⟩ := (hf aH aL ha sH' sL' hs').2.1 bH sH'' hmem2
    exact ⟨bL, sL'', by simp only [NonDet.bind]; exact ⟨(aL, sL'), hmem1L, hmem2L⟩, hb, hs''⟩
  · intro bL sL'' hmem
    simp only [NonDet.bind] at hmem
    rcases hmem with ⟨⟨aL, sL'⟩, hmem1, hmem2⟩
    obtain ⟨aH, sH', hmem1H, ha, hs'⟩ := hm2 aL sL' hmem1
    obtain ⟨bH, sH'', hmem2H, hb, hs''⟩ := (hf aH aL ha sH' sL' hs').2.2 bL sL'' hmem2
    exact ⟨bH, sH'', by simp only [holBind]; exact ⟨(aH, sH'), hmem1H, hmem2H⟩, hb, hs''⟩

theorem mrelStep_bind_mem {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    {sH : σH} {sL : σL}
    (hm : MRelStep Rs Ra (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH' sL', Rs sH' sL' → (aH, sH') ∈ (mH sH).1 →
      MRelStep Rs Rb (fH aH sH') (fL aL sL')) :
    MRelStep Rs Rb (holBind mH fH sH) (NonDet.bind mL fL sL) := by
  obtain ⟨hfm, hm1, hm2⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · simp only [holBind, NonDet.bind, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨aH, sH'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mp h)
      · obtain ⟨aL, sL', hmemL, ha, hs'⟩ := hm1 aH sH' hmem
        exact Or.inr ⟨(aL, sL'), hmemL, (hf aH aL ha sH' sL' hs' hmem).1.mp hfail⟩
    · rintro (h | ⟨⟨aL, sL'⟩, hmem, hfail⟩)
      · exact Or.inl (hfm.mpr h)
      · obtain ⟨aH, sH', hmemH, ha, hs'⟩ := hm2 aL sL' hmem
        exact Or.inr ⟨(aH, sH'), hmemH, (hf aH aL ha sH' sL' hs' hmemH).1.mpr hfail⟩
  · intro bH sH'' hmem
    simp only [holBind, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨⟨aH, sH'⟩, hmem1, hmem2⟩
    obtain ⟨aL, sL', hmem1L, ha, hs'⟩ := hm1 aH sH' hmem1
    obtain ⟨bL, sL'', hmem2L, hb, hs''⟩ := (hf aH aL ha sH' sL' hs' hmem1).2.1 bH sH'' hmem2
    exact ⟨bL, sL'', by simp only [NonDet.bind]; exact ⟨(aL, sL'), hmem1L, hmem2L⟩, hb, hs''⟩
  · intro bL sL'' hmem
    simp only [NonDet.bind] at hmem
    rcases hmem with ⟨⟨aL, sL'⟩, hmem1, hmem2⟩
    obtain ⟨aH, sH', hmem1H, ha, hs'⟩ := hm2 aL sL' hmem1
    obtain ⟨bH, sH'', hmem2H, hb, hs''⟩ := (hf aH aL ha sH' sL' hs' hmem1H).2.2 bL sL'' hmem2
    exact ⟨bH, sH'', by simp only [holBind]; exact ⟨(aH, sH'), hmem1H, hmem2H⟩, hb, hs''⟩

theorem mrelStep_when {σH σL : Type} {Rs : σH → σL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P)
    {mH : HolNonDet σH Unit} {mL : NonDet σL Unit}
    {sH : σH} {sL : σL} (hs : Rs sH sL)
    (hm : P → MRelStep Rs Eq (mH sH) (mL sL)) :
    MRelStep Rs Eq (holWhen b mH sH) (NonDet.when P mL sL) := by
  unfold holWhen NonDet.when
  by_cases hp : P
  · have hb : b = true := h.mpr hp; simp [hp, hb]; exact hm hp
  · have hb : b ≠ true := fun h1 => hp (h.mp h1); simp [hp, hb]; exact mrel_return rfl sH sL hs

theorem mrel_bind_post {σH σL αH αL βH βL : Type}
    {Rs Rs' : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    {fH : αH → HolNonDet σH βH} {fL : αL → NonDet σL βL}
    (hm : ∀ sH sL, Rs sH sL → MRelStep Rs' Ra (mH sH) (mL sL))
    (hf : ∀ aH aL, Ra aH aL → ∀ sH sL, Rs' sH sL → MRelStep Rs Rb (fH aH sH) (fL aL sL)) :
    MRel Rs Rb (holBind mH fH) (NonDet.bind mL fL) :=
  fun sH sL hs => mrelStep_bind (hm sH sL hs) hf

theorem mrel_strengthen_post {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {P : σH → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (hm : MRel Rs Ra mH mL)
    (hP : ∀ sH aH sH', (aH, sH') ∈ (mH sH).1 → P sH') :
    ∀ sH sL, Rs sH sL → MRelStep (fun sH sL => Rs sH sL ∧ P sH) Ra (mH sH) (mL sL) := by
  intro sH sL hs
  obtain ⟨hf, h1, h2⟩ := hm sH sL hs
  exact ⟨hf,
    fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := h1 aH sH' m; ⟨aL, sL', mL, ha, hs', hP sH aH sH' m⟩,
    fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := h2 aL sL' m; ⟨aH, sH', mH, ha, hs', hP sH aH sH' mH⟩⟩

theorem mrel_drop_post {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {P : σH → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (hm : MRel (fun sH sL => Rs sH sL ∧ P sH) Ra mH mL) :
    ∀ sH sL, Rs sH sL ∧ P sH → MRelStep Rs Ra (mH sH) (mL sL) := by
  intro sH sL hs
  obtain ⟨hf, h1, h2⟩ := hm sH sL hs
  exact ⟨hf,
    fun aH sH' m => let ⟨aL, sL', mL, ha, hs', _⟩ := h1 aH sH' m; ⟨aL, sL', mL, ha, hs'⟩,
    fun aL sL' m => let ⟨aH, sH', mH, ha, hs', _⟩ := h2 aL sL' m; ⟨aH, sH', mH, ha, hs'⟩⟩

theorem mrel_lift_preserves_state {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {P : σH → Prop}
    {mH : HolNonDet σH αH} {mL : NonDet σL αL}
    (hm : MRel Rs Ra mH mL)
    (hstay : ∀ sH aH sH', (aH, sH') ∈ (mH sH).1 → sH' = sH) :
    MRel (fun sH sL => Rs sH sL ∧ P sH) Ra mH mL := by
  intro sH sL ⟨hs, hp⟩
  obtain ⟨hf, h1, h2⟩ := hm sH sL hs
  exact ⟨hf,
    fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := h1 aH sH' m; ⟨aL, sL', mL, ha, hs', hstay sH aH sH' m ▸ hp⟩,
    fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := h2 aL sL' m; ⟨aH, sH', mH, ha, hs', hstay sH aH sH' mH ▸ hp⟩⟩

omit [Nonempty ZH] [Deterministic_A.state_ext_class ZH] in
private theorem holGetsThe_state_eq {α : Type}
    {f : Structures_A.state ZH → Option α} {sH sH' : Structures_A.state ZH} {a : α}
    (hm : (a, sH') ∈ (holGetsThe f sH).1) : sH' = sH := by
  unfold holGetsThe at hm
  cases h : f sH with
  | none => simp [h, holAssertOpt, holFail] at hm
  | some v => simp [h, holAssertOpt, holReturn] at hm; exact hm.2

private theorem getRefillTail_preserves_nonEmpty {scPtr : ObjRef}
    {sH : Structures_A.state ZH} {r : Structures_A.refill} {sH' : Structures_A.state ZH}
    (hm : (r, sH') ∈ (KHeap_A.get_refill_tail scPtr sH).1) :
    HasNonEmptyRefills scPtr sH' := by
  unfold KHeap_A.get_refill_tail KHeap_A.read_refill_tail KHeap_A.read_sched_context
    KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap scPtr with
  | none => simp [hk, holGetsThe, holAssertOpt, holOBind, holFail] at hm
  | some ko =>
    cases ko with
    | SchedContext sc n =>
      cases hne : sc.sc_refills with
      | nil =>
        simp [hk, hne, holNot, holEq, holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn, holOFail, holFail,
          Structures_A.case_kernel_object] at hm
      | cons x xs =>
        have hnot : holNot (holEq (x :: xs) []) = true := by simp [holNot, holEq]
        simp [hk, hne, hnot, holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn, holReturn,
          Structures_A.case_kernel_object] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨sc, n, hk, by simp [hne]⟩
    | _ => simp [hk, holGetsThe, holAssertOpt, holOBind, holOFail, holFail,
        Structures_A.case_kernel_object] at hm

private theorem getRefillHead_preserves_nonEmpty {scPtr : ObjRef}
    {sH : Structures_A.state ZH} {r : Structures_A.refill} {sH' : Structures_A.state ZH}
    (hm : (r, sH') ∈ (KHeap_A.get_refill_head scPtr sH).1) :
    HasNonEmptyRefills scPtr sH' := by
  unfold KHeap_A.get_refill_head KHeap_A.read_refill_head KHeap_A.read_sched_context
    KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap scPtr with
  | none => simp [hk, holGetsThe, holAssertOpt, holOBind, holFail] at hm
  | some ko =>
    cases ko with
    | SchedContext sc n =>
      cases hne : sc.sc_refills with
      | nil =>
        simp [hk, hne, holNot, holEq, holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn, holOFail, holFail,
          Structures_A.case_kernel_object] at hm
      | cons x xs =>
        have hnot : holNot (holEq (x :: xs) []) = true := by simp [holNot, holEq]
        simp [hk, hne, hnot, holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn, holReturn,
          Structures_A.case_kernel_object] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨sc, n, hk, by simp [hne]⟩
    | _ => simp [hk, holGetsThe, holAssertOpt, holOBind, holOFail, holFail,
        Structures_A.case_kernel_object] at hm

private theorem getSchedContext_state_eq {scPtr : ObjRef}
    {sH : Structures_A.state ZH} {sc : Structures_A.sched_context} {sH' : Structures_A.state ZH}
    (hm : (sc, sH') ∈ (KHeap_A.get_sched_context scPtr sH).1) : sH' = sH := by
  unfold KHeap_A.get_sched_context KHeap_A.get_object KHeap_A.read_object holSwp at hm
  cases hk : sH.kheap scPtr with
  | none => simp [hk, holBind, holGetsThe, holAssertOpt, holFail] at hm
  | some ko =>
    cases ko with
    | SchedContext sc0 n =>
      simp [hk, holBind, holGetsThe, holAssertOpt, holReturn, Structures_A.case_kernel_object] at hm
      exact hm.2
    | _ => simp [hk, holBind, holGetsThe, holAssertOpt, holReturn, holFail,
        Structures_A.case_kernel_object] at hm

private theorem refillFull_state_eq {scPtr : ObjRef}
    {sH : Structures_A.state ZH} {b : Bool} {sH' : Structures_A.state ZH}
    (hm : (b, sH') ∈ (SchedContext_A.refill_full scPtr sH).1) : sH' = sH := by
  unfold SchedContext_A.refill_full at hm
  simp only [holBind, holReturn, Set.mem_singleton_iff] at hm
  rcases hm with ⟨⟨sc, st⟩, hsc, hm_eq⟩
  cases hm_eq
  exact getSchedContext_state_eq hsc

private theorem refillSingle_state_eq {scPtr : ObjRef}
    {sH : Structures_A.state ZH} {b : Bool} {sH' : Structures_A.state ZH}
    (hm : (b, sH') ∈ (SchedContext_A.refill_single scPtr sH).1) : sH' = sH := by
  unfold SchedContext_A.refill_single SchedContext_A.refill_size KHeap_A.get_refills at hm
  simp only [holBind, holFunApp, holReturn, Set.mem_singleton_iff] at hm
  rcases hm with ⟨⟨sz, s1⟩, ⟨⟨rfs, s2⟩, ⟨⟨sc, s3⟩, hsc, hm3⟩, hm2⟩, hm1⟩
  cases hm3; cases hm2; cases hm1
  exact getSchedContext_state_eq hsc

theorem scheduleUsed_equiv (scPtr : ObjRef) (new : Structures_A.refill) :
    MRel SR Eq
      (SchedContext_A.schedule_used scPtr new)
      (Fl4SpecA64.scheduleUsed scPtr (embRefill new)) := by
  unfold SchedContext_A.schedule_used Fl4SpecA64.scheduleUsed
  refine mrel_bind (getRefills_equiv scPtr) fun rH rL hr => ?_
  rw [listRel_funRel] at hr; subst hr
  refine mrel_kbind (mrel_assert (by simp [holNot_eq_true, ne_eq, holEq_eq_true])) ?_
  refine mrel_bind_post
    (mrel_strengthen_post (getRefillTail_equiv scPtr) (fun _ _ _ hm => getRefillTail_preserves_nonEmpty hm))
    fun tH tL ht => ?_
  subst ht
  refine mrel_drop_post (P := HasNonEmptyRefills scPtr) ?_
  refine mrel_if (canMergeRefill_iff tH new)
    (fun _ => updateRefillTl_equiv_nonEmpty scPtr (fun r => by
      cases r; cases tH; cases new
      simp [embRefill, Structures_A.refill.r_amount_update, HolAdd.addVal]))
    (fun _ => ?_)
  refine mrel_bind (mrel_lift_preserves_state (refillFull_equiv scPtr) (fun _ _ _ hm => refillFull_state_eq hm))
    fun fH fL hf => ?_
  subst hf
  refine mrel_if (by simp [holNot_eq_true]) (fun _ => ?_) (fun _ => ?_)
  · intro sH sL ⟨hs, _⟩
    have hstep := refillAddTail_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr new sH sL hs
    have hpres : ∀ aH sH', (aH, sH') ∈ (SchedContext_A.refill_add_tail scPtr new sH).1 →
        HasNonEmptyRefills scPtr sH' := by
      intro aH sH' hmH
      obtain ⟨sc0, n0, _, heq⟩ := updateSchedContext_kheap hmH
      refine ⟨Structures_A.sched_context.sc_refills_update
          (fun refills => holListAppend refills [new]) sc0, n0, ?_, ?_⟩
      · rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq]
      · simp [Structures_A.sched_context.sc_refills_update, holListAppend]
    exact ⟨hstep.1,
      fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := hstep.2.1 aH sH' m; ⟨aL, sL', mL, ha, hs', hpres aH sH' m⟩,
      fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := hstep.2.2 aL sL' m; ⟨aH, sH', mH, ha, hs', hpres aH sH' mH⟩⟩
  · refine mrel_kbind (updateRefillTl_equiv_nonEmpty scPtr (fun r => by
      cases r; cases tH; cases new
      simp [embRefill, Structures_A.refill.r_time_update, HolSub.subVal])) ?_
    exact updateRefillTl_equiv_nonEmpty scPtr (fun r => by
      cases r; cases tH; cases new
      simp [embRefill, Structures_A.refill.r_amount_update, HolAdd.addVal])

theorem refillBudgetCheckRoundRobin_equiv (usage : Ticks) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills sH.cur_sc sH) Eq
      (SchedContext_A.refill_budget_check_round_robin usage)
      (Fl4SpecA64.refillBudgetCheckRoundRobin usage) := by
  unfold SchedContext_A.refill_budget_check_round_robin Fl4SpecA64.refillBudgetCheckRoundRobin
  intro sH sL ⟨hs, hne⟩
  have hm : MRel (fun stH stL => SR stH stL ∧ HasNonEmptyRefills sH.cur_sc stH) Eq
      (holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
        Structures_A.refill.r_amount_update (fun _ => HolSub.subVal r.r_amount usage) r)
        (holKBind (SchedContext_A.update_refill_tl sH.cur_sc fun r =>
          Structures_A.refill.r_amount_update (fun _ => HolAdd.addVal r.r_amount usage) r)))
      (do
        Fl4SpecA64.updateRefillHd sH.cur_sc fun r => { r with rAmount := r.rAmount - usage }
        Fl4SpecA64.updateRefillTl sH.cur_sc fun r => { r with rAmount := r.rAmount + usage }) := by
    refine mrel_kbind (updateRefillHd_equiv_nonEmpty sH.cur_sc (fun r => by
      cases r; simp [embRefill, Structures_A.refill.r_amount_update, HolSub.subVal])) ?_
    exact updateRefillTl_equiv_nonEmpty sH.cur_sc (fun r => by
      cases r; simp [embRefill, Structures_A.refill.r_amount_update, HolAdd.addVal])
  have hcur : sL.curSc = sH.cur_sc := hs.curSc_eq
  have hH : SchedContext_A.refill_budget_check_round_robin usage sH =
      (holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
        Structures_A.refill.r_amount_update (fun _ => HolSub.subVal r.r_amount usage) r)
        (holKBind (SchedContext_A.update_refill_tl sH.cur_sc fun r =>
          Structures_A.refill.r_amount_update (fun _ => HolAdd.addVal r.r_amount usage) r))) sH := by
    unfold SchedContext_A.refill_budget_check_round_robin
    simp [holBind, holGets]
  have hL : Fl4SpecA64.refillBudgetCheckRoundRobin usage sL =
      (do
        Fl4SpecA64.updateRefillHd sH.cur_sc fun r => { r with rAmount := r.rAmount - usage }
        Fl4SpecA64.updateRefillTl sH.cur_sc fun r => { r with rAmount := r.rAmount + usage }) sL := by
    unfold Fl4SpecA64.refillBudgetCheckRoundRobin
    simp [Bind.bind, NonDet.bind, NonDet.gets, hcur]
  unfold SchedContext_A.refill_budget_check_round_robin at hH
  unfold Fl4SpecA64.refillBudgetCheckRoundRobin at hL
  rw [hH, hL]
  have hstep := hm sH sL ⟨hs, hne⟩
  have hcurPres : ∀ sH' aH, (aH, sH') ∈
      (holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
        Structures_A.refill.r_amount_update (fun _ => HolSub.subVal r.r_amount usage) r)
        (holKBind (SchedContext_A.update_refill_tl sH.cur_sc fun r =>
          Structures_A.refill.r_amount_update (fun _ => HolAdd.addVal r.r_amount usage) r)) sH).1 →
      sH'.cur_sc = sH.cur_sc := by
    intro sH' aH m
    simp only [holBind, holKBind] at m
    rcases m with ⟨⟨_, s1⟩, m1, m2⟩
    obtain ⟨_, _, _, hs1⟩ := updateSchedContext_kheap m1
    obtain ⟨_, _, _, hs2⟩ := updateSchedContext_kheap m2
    rw [hs2, hs1]; rfl
  refine ⟨hstep.1, ?_, ?_⟩
  · intro aH sH' mH
    obtain ⟨aL, sL', mL, ha, hs', hne'⟩ := hstep.2.1 aH sH' mH
    exact ⟨aL, sL', mL, ha, hs', hcurPres sH' aH mH ▸ hne'⟩
  · intro aL sL' mL
    obtain ⟨aH, sH', mH, ha, hs', hne'⟩ := hstep.2.2 aL sL' mL
    exact ⟨aH, sH', mH, ha, hs', hcurPres sH' aH mH ▸ hne'⟩

theorem refillHeadInsufficient_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    LookupRel SR Eq
      (SchedContext_A.refill_head_insufficient scPtr)
      (Fl4SpecA64.refillHeadInsufficient scPtr) := by
  unfold SchedContext_A.refill_head_insufficient Fl4SpecA64.refillHeadInsufficient
  refine lookup_bind (readRefillHead_equiv scPtr) fun hH hL hh => ?_
  subst hh
  exact lookup_oreturn (by
    rw [MIN_BUDGET_eq hop]
    cases hH
    simp only [embRefill, holLt, HolOrd.ltVal]
    exact decide_eq_decide.mpr Iff.rfl)

private theorem holTheOpt_bool_eq (o : Option Bool) : holTheOpt o = the o := by
  cases o with
  | none =>
    unfold holTheOpt holUndefined the Fl4SpecA64.undefined
    congr 1
  | some b => rfl

/-- Side condition ruling out the vacuous singleton-refill case where
`merge_nonoverlapping_head_refill` would call `update_refill_hd` on an empty refill list
(`holHd []` vs `the [].head?`). In seL4, `valid_sched_context` ensures a singleton refill
has `r_amount = refills_sum ≥ MIN_BUDGET`, so the loop never enters on a singleton refill. -/
def NotSingletonRefill (scPtr : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  ¬ ∃ sc n r, sH.kheap scPtr = some (.SchedContext sc n) ∧ sc.sc_refills = [r]

theorem mergeNonoverlappingHeadRefill_equiv_safe (scPtr : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hns : NotSingletonRefill scPtr sH) :
    MRelStep SR Eq
      (SchedContext_A.merge_nonoverlapping_head_refill scPtr sH)
      (Fl4SpecA64.mergeNonoverlappingHeadRefill scPtr sL) := by
  unfold SchedContext_A.merge_nonoverlapping_head_refill Fl4SpecA64.mergeNonoverlappingHeadRefill
  have hpop_ne : ∀ r sH', (r, sH') ∈ (Sporadic_A.refill_pop_head scPtr sH).1 →
      HasNonEmptyRefills scPtr sH' := by
    intro r sH' hm
    unfold Sporadic_A.refill_pop_head at hm
    simp only [holBind, holKBind, holReturn, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨hd, s1⟩, mhd, ⟨_, s2⟩, mupd, _, rfl⟩
    have hs1 : s1 = sH := holGetsThe_state_eq mhd
    subst hs1
    obtain ⟨sc, n, hkh, heq⟩ := updateSchedContext_kheap mupd
    have hne : sc.sc_refills ≠ [] := by
      obtain ⟨sc1, n1, hkh1, hne1⟩ := getRefillHead_preserves_nonEmpty mhd
      rw [hkh] at hkh1; cases hkh1; exact hne1
    cases hrf : sc.sc_refills with
    | nil => exact absurd hrf hne
    | cons r0 rs =>
      cases rs with
      | nil => exact absurd ⟨sc, n, r0, hkh, hrf⟩ hns
      | cons r1 rs' =>
        refine ⟨Structures_A.sched_context.sc_refills_update holTl sc, n, ?_, ?_⟩
        · rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq]
        · simp [Structures_A.sched_context.sc_refills_update, holTl, hrf]
  refine mrelStep_bind_mem (refillPopHead_equiv scPtr sH sL hs)
    fun oldH oldL hold s1H s1L hs1 hm1 => ?_
  subst hold
  have hcont : MRel (fun stH stL => SR stH stL ∧ HasNonEmptyRefills scPtr stH) Eq
      (holBind (Sporadic_A.update_refill_hd scPtr fun head =>
        Structures_A.refill.r_amount_update (fun _ => HolAdd.addVal head.r_amount oldH.r_amount) head)
        (holKBind (Sporadic_A.update_refill_hd scPtr fun head =>
          Structures_A.refill.r_time_update (fun _ => HolSub.subVal head.r_time oldH.r_amount) head)))
      (do
        Fl4SpecA64.updateRefillHd scPtr fun head => { head with rAmount := head.rAmount + (embRefill oldH).rAmount }
        Fl4SpecA64.updateRefillHd scPtr fun head => { head with rTime := head.rTime - (embRefill oldH).rAmount }) := by
    refine mrel_kbind (updateRefillHd_equiv_nonEmpty scPtr (fun r => by
      cases r; cases oldH; simp [embRefill, Structures_A.refill.r_amount_update, HolAdd.addVal])) ?_
    exact updateRefillHd_equiv_nonEmpty scPtr (fun r => by
      cases r; cases oldH; simp [embRefill, Structures_A.refill.r_time_update, HolSub.subVal])
  exact mrel_drop_post hcont s1H s1L ⟨hs1, hpop_ne oldH s1H hm1⟩

/-- Every reachable state of `head_insufficient_loop` where the loop guard holds has
`NotSingletonRefill scPtr` (holds automatically under seL4's `valid_sched_context`). -/
def HeadInsuffLoopSafe (scPtr : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  ∀ sH', HolWhileReach
      (fun _ s => holTheOpt (SchedContext_A.refill_head_insufficient scPtr s))
      (fun _ => SchedContext_A.merge_nonoverlapping_head_refill scPtr) () sH () sH' →
    holTheOpt (SchedContext_A.refill_head_insufficient scPtr sH') = true →
    NotSingletonRefill scPtr sH'

/-- Guarded `whileLoop` bisimulation: only requires the loop body to agree when the loop guard holds. -/
theorem mrel_whileLoop_guarded {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {CH : αH → σH → Bool} {CL : αL → σL → Prop}
    {BH : αH → HolNonDet σH αH} {BL : αL → NonDet σL αL}
    (hC : ∀ rH rL, Ra rH rL → ∀ sH sL, Rs sH sL → (CH rH sH = true ↔ CL rL sL))
    (hB : ∀ rH rL, Ra rH rL → ∀ sH sL, Rs sH sL → CH rH sH = true →
      MRelStep Rs Ra (BH rH sH) (BL rL sL))
    {rH : αH} {rL : αL} (hr : Ra rH rL) :
    MRel Rs Ra (holWhileLoop CH BH rH) (NonDet.whileLoop CL BL rL) := by
  have hRes1 : ∀ {rH sH x}, HolWhileResults CH BH rH sH x →
      ∀ rL sL, Ra rH rL → Rs sH sL →
      ∃ rL' sL', NonDet.WhileResults CL BL rL sL (rL', sL') ∧ Ra x.1 rL' ∧ Rs x.2 sL' := by
    intro rH sH x h
    induction h with
    | @done rH sH hcf =>
      intro rL sL hr hs
      have hnc : ¬CL rL sL := fun hc => by have := (hC rH rL hr sH sL hs).mpr hc; simp [hcf] at this
      exact ⟨rL, sL, .done hnc, hr, hs⟩
    | @step rH sH rH' sH' x hct hmem _ ih =>
      intro rL sL hr hs
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.1 rH' sH' hmem
      obtain ⟨rL'', sL'', hres, ha'', hs''⟩ := ih rL' sL' hr' hs'
      exact ⟨rL'', sL'', .step hcL hmemL hres, ha'', hs''⟩
  have hRes2 : ∀ {rL sL x}, NonDet.WhileResults CL BL rL sL x →
      ∀ rH sH, Ra rH rL → Rs sH sL →
      ∃ rH' sH', HolWhileResults CH BH rH sH (rH', sH') ∧ Ra rH' x.1 ∧ Rs sH' x.2 := by
    intro rL sL x h
    induction h with
    | @done rL sL hnc =>
      intro rH sH hr hs
      have hcf : CH rH sH = false := by
        cases hc : CH rH sH
        · rfl
        · exfalso; exact hnc ((hC rH rL hr sH sL hs).mp hc)
      exact ⟨rH, sH, .done hcf, hr, hs⟩
    | @step rL sL rL' sL' x hcL hmem _ ih =>
      intro rH sH hr hs
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.2 rL' sL' hmem
      obtain ⟨rH'', sH'', hres, ha'', hs''⟩ := ih rH' sH' hr' hs'
      exact ⟨rH'', sH'', .step hct hmemH hres, ha'', hs''⟩
  have hReach1 : ∀ {r0H s0H rH sH}, HolWhileReach CH BH r0H s0H rH sH →
      ∀ r0L s0L, Ra r0H r0L → Rs s0H s0L →
      ∃ rL sL, NonDet.WhileReach CL BL r0L s0L rL sL ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0H s0H rH sH h
    induction h with
    | start => intro r0L s0L hr0 hs0; exact ⟨r0L, s0L, .start, hr0, hs0⟩
    | @step rH sH rH' sH' _ hct hmem ih =>
      intro r0L s0L hr0 hs0
      obtain ⟨rL, sL, hreach, hr, hs⟩ := ih r0L s0L hr0 hs0
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.1 rH' sH' hmem
      exact ⟨rL', sL', .step hreach hcL hmemL, hr', hs'⟩
  have hReach2 : ∀ {r0L s0L rL sL}, NonDet.WhileReach CL BL r0L s0L rL sL →
      ∀ r0H s0H, Ra r0H r0L → Rs s0H s0L →
      ∃ rH sH, HolWhileReach CH BH r0H s0H rH sH ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0L s0L rL sL h
    induction h with
    | start => intro r0H s0H hr0 hs0; exact ⟨r0H, s0H, .start, hr0, hs0⟩
    | @step rL sL rL' sL' _ hcL hmem ih =>
      intro r0H s0H hr0 hs0
      obtain ⟨rH, sH, hreach, hr, hs⟩ := ih r0H s0H hr0 hs0
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.2 rL' sL' hmem
      exact ⟨rH', sH', .step hreach hct hmemH, hr', hs'⟩
  intro sH sL hs
  refine ⟨?_, fun aH sH' hmem => hRes1 hmem rL sL hr hs, fun aL sL' hmem => hRes2 hmem rH sH hr hs⟩
  simp only [holWhileLoop, NonDet.whileLoop, decide_eq_true_eq]
  constructor
  · rintro (⟨rH', sH', hreach, hct, hfail⟩ | ⟨fH, hf0, hfstep⟩)
    · obtain ⟨rL', sL', hreachL, hr', hs'⟩ := hReach1 hreach rL sL hr hs
      exact Or.inl ⟨rL', sL', hreachL, (hC rH' rL' hr' sH' sL' hs').mp hct,
        (hB rH' rL' hr' sH' sL' hs' hct).1.mp hfail⟩
    · let stepL : ∀ n, {p : αL × σL // Ra (fH n).1 p.1 ∧ Rs (fH n).2 p.2} :=
        Nat.rec
          ⟨(rL, sL), by rw [hf0]; exact ⟨hr, hs⟩⟩
          (fun n ih =>
            let h1 := hfstep n
            let ex := (hB (fH n).1 ih.1.1 ih.2.1 (fH n).2 ih.1.2 ih.2.2 h1.1).2.1
              (fH (n + 1)).1 (fH (n + 1)).2 h1.2
            ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
             (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
      refine Or.inr ⟨fun n => (stepL n).1, rfl, fun n => ?_⟩
      have h1 := hfstep n
      refine ⟨(hC (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2).mp h1.1, ?_⟩
      exact (Classical.choose_spec (Classical.choose_spec
        ((hB (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2 h1.1).2.1
          (fH (n + 1)).1 (fH (n + 1)).2 h1.2))).1
  · rintro (⟨rL', sL', hreach, hcL, hfail⟩ | ⟨fL, hf0, hfstep⟩)
    · obtain ⟨rH', sH', hreachH, hr', hs'⟩ := hReach2 hreach rH sH hr hs
      have hct : CH rH' sH' = true := (hC rH' rL' hr' sH' sL' hs').mpr hcL
      exact Or.inl ⟨rH', sH', hreachH, hct, (hB rH' rL' hr' sH' sL' hs' hct).1.mpr hfail⟩
    · let stepH : ∀ n, {p : αH × σH // Ra p.1 (fL n).1 ∧ Rs p.2 (fL n).2} :=
        Nat.rec
          ⟨(rH, sH), by rw [hf0]; exact ⟨hr, hs⟩⟩
          (fun n ih =>
            let h1 := hfstep n
            let hct := (hC ih.1.1 (fL n).1 ih.2.1 ih.1.2 (fL n).2 ih.2.2).mpr h1.1
            let ex := (hB ih.1.1 (fL n).1 ih.2.1 ih.1.2 (fL n).2 ih.2.2 hct).2.2
              (fL (n + 1)).1 (fL (n + 1)).2 h1.2
            ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
             (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
      refine Or.inr ⟨fun n => (stepH n).1, rfl, fun n => ?_⟩
      have h1 := hfstep n
      have hct : CH (stepH n).1.1 (stepH n).1.2 = true :=
        (hC (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2).mpr h1.1
      refine ⟨hct, ?_⟩
      exact (Classical.choose_spec (Classical.choose_spec
        ((hB (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2 hct).2.2
          (fL (n + 1)).1 (fL (n + 1)).2 h1.2))).1

private theorem holWhileReach_trans {σ α : Type}
    {C : α → σ → Bool} {B : α → HolNonDet σ α}
    {r0 r1 r2 : α} {s0 s1 s2 : σ}
    (h01 : HolWhileReach C B r0 s0 r1 s1)
    (h12 : HolWhileReach C B r1 s1 r2 s2) :
    HolWhileReach C B r0 s0 r2 s2 := by
  induction h12 with
  | start => exact h01
  | step _ hc hm ih => exact .step ih hc hm

theorem headInsufficientLoop_equiv_safe (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel (fun sH sL => SR sH sL ∧ HeadInsuffLoopSafe scPtr sH) Eq
      (SchedContext_A.head_insufficient_loop scPtr)
      (Fl4SpecA64.headInsufficientLoop scPtr) := by
  unfold SchedContext_A.head_insufficient_loop Fl4SpecA64.headInsufficientLoop
  refine mrel_whileLoop_guarded (Ra := Eq)
    (Rs := fun sH sL => SR sH sL ∧ HeadInsuffLoopSafe scPtr sH)
    (fun _ _ _ sH sL ⟨hs, _⟩ => by
      have h := refillHeadInsufficient_equiv hop scPtr sH sL hs
      have h' : Fl4SpecA64.refillHeadInsufficient scPtr sL =
          SchedContext_A.refill_head_insufficient scPtr sH := by
        cases h1 : SchedContext_A.refill_head_insufficient scPtr sH <;>
        cases h2 : Fl4SpecA64.refillHeadInsufficient scPtr sL <;>
          simp [h1, h2, OptRel] at h ⊢
        exact h.symm
      rw [h', holTheOpt_bool_eq])
    (fun _ _ _ sH sL ⟨hs, hsafe⟩ hct => ?_) rfl
  have hns : NotSingletonRefill scPtr sH := hsafe sH .start hct
  have hstep := mergeNonoverlappingHeadRefill_equiv_safe (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
    scPtr hs hns
  have hpres : ∀ aH sH', (aH, sH') ∈ (SchedContext_A.merge_nonoverlapping_head_refill scPtr sH).1 →
      HeadInsuffLoopSafe scPtr sH' := by
    intro aH sH' hm sH'' hreach hct'
    exact hsafe sH'' (holWhileReach_trans (.step .start hct hm) hreach) hct'
  exact ⟨hstep.1,
    fun aH sH' hm => let ⟨aL, sL', hmL, ha, hs'⟩ := hstep.2.1 aH sH' hm; ⟨aL, sL', hmL, ha, hs', hpres aH sH' hm⟩,
    fun aL sL' hm => let ⟨aH, sH', hmH, ha, hs'⟩ := hstep.2.2 aL sL' hm; ⟨aH, sH', hmH, ha, hs', hpres aH sH' hmH⟩⟩

theorem headRefillOverrun_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    LookupRel SR Eq
      (SchedContext_A.head_refill_overrun scPtr usage)
      (Fl4SpecA64.headRefillOverrun scPtr usage) := by
  unfold SchedContext_A.head_refill_overrun Fl4SpecA64.headRefillOverrun
  refine lookup_bind (readRefillHead_equiv scPtr) fun hH hL hh => ?_
  subst hh
  exact lookup_oreturn (by
    rw [MAX_RELEASE_TIME_eq hop]
    unfold holConj holLe holLt HolOrd.leVal HolOrd.ltVal instHolOrdBitVec
    cases hH with
    | mk rt ra _ =>
      by_cases h1 : ra ≤ usage <;> by_cases h2 : rt < Time.MAX_RELEASE_TIME <;>
        simp [embRefill, h1, h2])

theorem chargeEntireHeadRefill_equiv (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (SchedContext_A.charge_entire_head_refill scPtr usage)
      (Fl4SpecA64.chargeEntireHeadRefill scPtr usage) := by
  unfold SchedContext_A.charge_entire_head_refill Fl4SpecA64.chargeEntireHeadRefill
  refine mrel_bind_post
    (mrel_strengthen_post (getRefillHead_equiv scPtr) (fun _ _ _ hm => getRefillHead_preserves_nonEmpty hm))
    fun hH hL hh sH sL ⟨hs, hne⟩ => ?_
  subst hh
  refine mrelStep_bind
    (mrel_lift_preserves_state (getSchedContext_equiv scPtr) (fun _ _ _ hm => getSchedContext_state_eq hm) sH sL ⟨hs, hne⟩)
    fun scH scL hsc s1H s1L ⟨hs1, hne1⟩ => ?_
  subst hsc
  refine mrelStep_bind
    (mrel_lift_preserves_state (refillSingle_equiv scPtr) (fun _ _ _ hm => refillSingle_state_eq hm) s1H s1L ⟨hs1, hne1⟩)
    fun sgH sgL hsg s2H s2L ⟨hs2, hne2⟩ => ?_
  subst hsg
  cases sgH with
  | true =>
    simp only [holIf_true, ↓reduceIte]
    refine mrelStep_bind (Rs' := SR) (Ra := Eq)
      (mrel_drop_post (updateRefillHd_equiv_nonEmpty scPtr (fun r => by
        cases r; cases hH; cases scH
        simp [embRefill, embSchedContext, Structures_A.refill.r_time_update, HolAdd.addVal])) s2H s2L ⟨hs2, hne2⟩)
      (fun _ _ _ s3H s3L hs3 => mrel_return (Ra := Eq) (by cases hH; rfl) s3H s3L hs3)
  | false =>
    simp only [holIf_false, Bool.false_eq_true, ↓reduceIte]
    rw [KHeap.holBind_assoc]
    refine mrelStep_bind (Rs' := SR) (Ra := FunRel embRefill)
      (refillPopHead_equiv scPtr s2H s2L hs2)
      (fun oldH oldL hold s2'H s2'L hs2' => by
        subst hold
        refine mrelStep_bind (Rs' := SR) (Ra := Eq)
          (scheduleUsed_equiv scPtr
            (Structures_A.refill.r_time_update (fun _ => HolAdd.addVal oldH.r_time scH.sc_period) oldH) s2'H s2'L hs2')
          (fun _ _ _ s3H s3L hs3 => mrel_return (Ra := Eq) (by cases hH; rfl) s3H s3L hs3))

theorem handleOverrun_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (SchedContext_A.handle_overrun scPtr usage)
      (Fl4SpecA64.handleOverrun scPtr usage) := by
  unfold SchedContext_A.handle_overrun Fl4SpecA64.handleOverrun
  exact mrel_whileLoop (Ra := Eq)
    (fun uH uL hu sH sL hs => by
      subst hu
      have h := headRefillOverrun_equiv hop scPtr uH sH sL hs
      have h' : Fl4SpecA64.headRefillOverrun scPtr uH sL =
          SchedContext_A.head_refill_overrun scPtr uH sH := by
        cases h1 : SchedContext_A.head_refill_overrun scPtr uH sH <;>
        cases h2 : Fl4SpecA64.headRefillOverrun scPtr uH sL <;>
          simp [h1, h2, OptRel] at h ⊢
        exact h.symm
      rw [h', holTheOpt_bool_eq])
    (fun uH uL hu => by subst hu; exact chargeEntireHeadRefill_equiv scPtr uH) rfl

/-- Side condition for `refill_budget_check`: every state reaching `head_insufficient_loop`
satisfies `HeadInsuffLoopSafe sH.cur_sc`. -/
def RefillBudgetCheckSafe (usage : Ticks) (sH : Structures_A.state ZH) : Prop :=
  ∀ robin s1 u' s2 head s3 a s4,
    (robin, s1) ∈ (Sporadic_A.is_round_robin sH.cur_sc sH).1 →
    robin = false →
    (u', s2) ∈ (SchedContext_A.handle_overrun sH.cur_sc usage s1).1 →
    (head, s3) ∈ (KHeap_A.get_refill_head sH.cur_sc s2).1 →
    (a, s4) ∈ (holWhen (holConj (holLt (HolZero.zeroVal (α := BitVec 64)) u')
        (holLt head.r_time Time.MAX_RELEASE_TIME))
      (holBind (KHeap_A.get_sched_context sH.cur_sc) fun sc =>
        holBind (holReturn (Structures_A.refill_ext.mk (HolAdd.addVal head.r_time sc.sc_period) u' ())) fun used =>
          holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
            Structures_A.refill.r_amount_update (fun _ => HolSub.subVal head.r_amount u') r)
            (holKBind (holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
              Structures_A.refill.r_time_update (fun _ => HolAdd.addVal head.r_time u') r)
              (holKBind (SchedContext_A.schedule_used sH.cur_sc used))))) s3).1 →
    HeadInsuffLoopSafe sH.cur_sc s4

theorem refillBudgetCheck_equiv (hop : OpaqueRel RestRel) (usage : Ticks)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : RefillBudgetCheckSafe usage sH) :
    MRelStep SR Eq
      (SchedContext_A.refill_budget_check usage sH)
      (Fl4SpecA64.refillBudgetCheck usage sL) := by
  unfold SchedContext_A.refill_budget_check Fl4SpecA64.refillBudgetCheck
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun scH scL hsc s0H s0L hs0 hm0 => ?_
  subst hsc
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm0
  obtain ⟨hsc0, hs0eq⟩ := hm0
  subst hsc0
  rw [hs0eq] at hs0 ⊢
  refine mrelStep_bind_mem (isRoundRobin_equiv sH.cur_sc sH s0L hs0)
    fun robH robL hrob s1H s1L hs1 hm1 => ?_
  subst hrob
  refine mrelStep_bind_mem (mrel_assert (by simp [holNot_eq_true]) s1H s1L hs1)
    fun _ _ _ s1'H s1'L hs1' hm1' => ?_
  have hrf : robH = false ∧ s1'H = s1H := by
    cases robH with
    | true => simp [holAssert, holNot] at hm1'
    | false => simp [holAssert, holNot] at hm1'; exact ⟨rfl, hm1'⟩
  rcases hrf with ⟨rfl, hs1eq⟩
  rw [hs1eq] at hs1' ⊢
  refine mrelStep_bind_mem (handleOverrun_equiv hop sH.cur_sc usage s1H s1'L hs1')
    fun u'H u'L hu' s2H s2L hs2 hm2 => ?_
  subst hu'
  refine mrelStep_bind_mem (getRefillHead_equiv sH.cur_sc s2H s2L hs2)
    fun headH headL hhead s3H s3L hs3 hm3 => ?_
  subst hhead
  have hne3 : HasNonEmptyRefills sH.cur_sc s3H := getRefillHead_preserves_nonEmpty hm3
  have hwhenStep : MRelStep SR Eq
      (holFunApp (holWhen (holConj (holLt (HolZero.zeroVal (α := BitVec 64)) u'H)
          (holLt headH.r_time Time.MAX_RELEASE_TIME)))
        (holBind (KHeap_A.get_sched_context sH.cur_sc) fun sc =>
          holBind (holReturn (Structures_A.refill_ext.mk (HolAdd.addVal headH.r_time sc.sc_period) u'H ())) fun used =>
            holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
              Structures_A.refill.r_amount_update (fun _ => HolSub.subVal headH.r_amount u'H) r)
              (holKBind (holBind (Sporadic_A.update_refill_hd sH.cur_sc fun r =>
                Structures_A.refill.r_time_update (fun _ => HolAdd.addVal headH.r_time u'H) r)
                (holKBind (SchedContext_A.schedule_used sH.cur_sc used))))) s3H)
      ((NonDet.when (u'H > 0 ∧ (embRefill headH).rTime < Fl4SpecA64.MAX_RELEASE_TIME) <| do
        let sc ← Fl4SpecA64.getSchedContext sH.cur_sc
        let used ← pure { rTime := (embRefill headH).rTime + sc.scPeriod, rAmount := u'H : Refill }
        Fl4SpecA64.updateRefillHd sH.cur_sc fun r => { r with rAmount := (embRefill headH).rAmount - u'H }
        Fl4SpecA64.updateRefillHd sH.cur_sc fun r => { r with rTime := (embRefill headH).rTime + u'H }
        Fl4SpecA64.scheduleUsed sH.cur_sc used) s3L) := by
    simp only [holFunApp]
    have hcond : holConj (holLt (HolZero.zeroVal (α := BitVec 64)) u'H)
        (holLt headH.r_time Time.MAX_RELEASE_TIME) = true ↔
        (u'H > 0 ∧ (embRefill headH).rTime < Fl4SpecA64.MAX_RELEASE_TIME) := by
      rw [MAX_RELEASE_TIME_eq hop]
      simp [holConj_eq_true, holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal, embRefill]
    refine mrelStep_when hcond hs3 fun _ => ?_
    refine mrelStep_bind
      (mrel_lift_preserves_state (getSchedContext_equiv sH.cur_sc) (fun _ _ _ hm => getSchedContext_state_eq hm) s3H s3L ⟨hs3, hne3⟩)
      fun scH scL hsc s3aH s3aL ⟨hs3a, hne3a⟩ => ?_
    subst hsc
    refine mrelStep_bind (Rs' := fun stH stL => SR stH stL ∧ HasNonEmptyRefills sH.cur_sc stH)
      (mrel_return (Ra := FunRel embRefill) (by cases headH; cases scH; rfl) s3aH s3aL ⟨hs3a, hne3a⟩)
      fun usedH usedL hused s3bH s3bL ⟨hs3b, hne3b⟩ => ?_
    subst hused
    refine mrelStep_bind
      (updateRefillHd_equiv_nonEmpty sH.cur_sc (fun r => by
        cases r; cases headH; simp [embRefill, Structures_A.refill.r_amount_update, HolSub.subVal]) s3bH s3bL ⟨hs3b, hne3b⟩)
      fun _ _ _ s3cH s3cL ⟨hs3c, hne3c⟩ => ?_
    refine mrelStep_bind
      (updateRefillHd_equiv_nonEmpty sH.cur_sc (fun r => by
        cases r; cases headH; simp [embRefill, Structures_A.refill.r_time_update, HolAdd.addVal]) s3cH s3cL ⟨hs3c, hne3c⟩)
      fun _ _ _ s3dH s3dL ⟨hs3d, _⟩ => ?_
    exact scheduleUsed_equiv sH.cur_sc usedH s3dH s3dL hs3d
  refine mrelStep_bind_mem hwhenStep fun aH aL ha s4H s4L hs4 hm4 => ?_
  exact mrel_drop_post (headInsufficientLoop_equiv_safe hop sH.cur_sc) s4H s4L
    ⟨hs4, hsafe false s1H u'H s2H headH s3H aH s4H hm1 rfl hm2 hm3 hm4⟩

theorem refillUpdate_equiv_nonEmpty (scPtr : ObjRef) (newPeriod newBudget : Ticks) (newMaxRefills : Nat) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (SchedContext_A.refill_update scPtr newPeriod newBudget newMaxRefills)
      (Fl4SpecA64.refillUpdate scPtr newPeriod newBudget newMaxRefills) := by
  unfold SchedContext_A.refill_update Fl4SpecA64.refillUpdate
  have h1 : MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (KHeap_A.update_sched_context scPtr (Structures_A.sched_context.sc_refills_update fun rfs => [holHd rfs]))
      (Fl4SpecA64.updateSchedContext scPtr (Fl4SpecA64.scRefillsUpdate fun rfs => [the rfs.head?])) := by
    intro sH sL ⟨hs, sc, n, hkh, hne⟩
    have hkhL : sL.kheap scPtr = some (.schedContext (embSchedContext sc) n) := by
      rw [hs.kheap_eq scPtr, hkh]; rfl
    have hhd : [the ((sc.sc_refills.map embRefill).head?)] = [holHd sc.sc_refills].map embRefill := by
      cases hrf : sc.sc_refills with
      | nil => exact absurd hrf hne
      | cons r rs => simp [holHd, the]
    let sc'H := Structures_A.sched_context.sc_refills_update (fun rfs => [holHd rfs]) sc
    let sc'L := scRefillsUpdate (fun rfs => [the rfs.head?]) (embSchedContext sc)
    have hsc' : sc'L = embSchedContext sc'H := by
      simp only [sc'L, sc'H, embSchedContext, scRefillsUpdate,
        Structures_A.sched_context.sc_refills_update]
      rw [hhd]
    have hne' : sc'H.sc_refills ≠ [] := by
      simp [sc'H, Structures_A.sched_context.sc_refills_update]
    have hstep := setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      scPtr (.SchedContext sc'H n) sH sL hs
    have hH_eq : KHeap_A.update_sched_context scPtr
        (Structures_A.sched_context.sc_refills_update fun rfs => [holHd rfs]) sH =
        KHeap_A.set_object scPtr (.SchedContext sc'H n) sH := by
      unfold KHeap_A.update_sched_context KHeap_A.get_object KHeap_A.read_object holSwp
      simp [holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, hkh,
        Structures_A.case_kernel_object, sc'H]
    have hL_eq : Fl4SpecA64.updateSchedContext scPtr
        (Fl4SpecA64.scRefillsUpdate fun rfs => [the rfs.head?]) sL =
        Fl4SpecA64.setObject scPtr (.schedContext sc'L n) sL := by
      unfold Fl4SpecA64.updateSchedContext Fl4SpecA64.getObject Fl4SpecA64.readObject
      simp [Bind.bind, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, hkhL, sc'L]
    rw [hH_eq, hL_eq, hsc']
    have hkh' : ∀ aH sH', (aH, sH') ∈ (KHeap_A.set_object scPtr (.SchedContext sc'H n) sH).1 →
        HasNonEmptyRefills scPtr sH' := by
      intro aH sH' hmH
      have heq := setObject_kheap hmH
      exact ⟨sc'H, n, by rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq], hne'⟩
    exact ⟨hstep.1,
      fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := hstep.2.1 aH sH' m; ⟨aL, sL', mL, ha, hs', hkh' aH sH' m⟩,
      fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := hstep.2.2 aL sL' m; ⟨aH, sH', mH, ha, hs', hkh' aH sH' mH⟩⟩
  have hupdPres : ∀ (fH : Structures_A.sched_context → Structures_A.sched_context)
      (fL : SchedContext → SchedContext),
      (∀ sc, fL (embSchedContext sc) = embSchedContext (fH sc)) →
      (∀ sc, (fH sc).sc_refills = sc.sc_refills) →
      MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
        (KHeap_A.update_sched_context scPtr fH) (Fl4SpecA64.updateSchedContext scPtr fL) := by
    intro fH fL hf href sH sL ⟨hs, sc, n, hkh, hne⟩
    have hstep := updateSchedContext_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) hf scPtr sH sL hs
    have hkh' : ∀ aH sH', (aH, sH') ∈ (KHeap_A.update_sched_context scPtr fH sH).1 →
        HasNonEmptyRefills scPtr sH' := by
      intro aH sH' hmH
      obtain ⟨sc0, n0, hkh0, heq⟩ := updateSchedContext_kheap hmH
      rw [hkh] at hkh0; cases hkh0
      exact ⟨fH sc, n, by rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq],
        by rw [href]; exact hne⟩
    exact ⟨hstep.1,
      fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := hstep.2.1 aH sH' m; ⟨aL, sL', mL, ha, hs', hkh' aH sH' m⟩,
      fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := hstep.2.2 aL sL' m; ⟨aH, sH', mH, ha, hs', hkh' aH sH' mH⟩⟩
  have hready_stay : ∀ (sH : Structures_A.state ZH) b sH',
      (b, sH') ∈ (KHeap_A.get_sc_refill_ready scPtr sH).1 → sH' = sH :=
    fun _ _ _ hm => holGetsThe_state_eq hm
  have hhead_stay : ∀ (sH : Structures_A.state ZH) r sH',
      (r, sH') ∈ (KHeap_A.get_refill_head scPtr sH).1 → sH' = sH :=
    fun _ _ _ hm => holGetsThe_state_eq hm
  refine mrel_kbind h1 ?_
  refine mrel_kbind (hupdPres _ _ (fun _ => rfl) (fun _ => rfl)) ?_
  refine mrel_kbind (hupdPres _ _ (fun _ => rfl) (fun _ => rfl)) ?_
  refine mrel_kbind (hupdPres _ _ (fun _ => rfl) (fun _ => rfl)) ?_
  refine mrel_bind (mrel_lift_preserves_state (getScRefillReady_equiv scPtr) hready_stay) fun rdH rdL hrd => ?_
  subst hrd
  refine mrel_kbind (mrel_when Iff.rfl fun _ =>
    mrel_bind (mrel_gets fun _ _ h => h.1.curTime_eq.symm) fun ctH ctL hct => by
      subst hct
      exact updateRefillHd_equiv_nonEmpty scPtr (fun r => by
        cases r; simp [embRefill, Structures_A.refill.r_time_update])) ?_
  refine mrel_bind (mrel_lift_preserves_state (getRefillHead_equiv scPtr) hhead_stay) fun hH hL hh => ?_
  subst hh
  refine mrel_if (by cases hH; simp [embRefill, holLe_eq_true, HolOrd.leVal]) (fun _ => ?_) (fun _ => ?_)
  · refine mrel_kbind (updateRefillHd_equiv_nonEmpty scPtr (fun r => by
      cases r; simp [embRefill, Structures_A.refill.r_amount_update])) ?_
    -- `maybeAddEmptyTail` preserves `HasNonEmptyRefills`!
    intro sH sL ⟨hs, sc, n, hkh, hne⟩
    have hstep := maybeAddEmptyTail_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr sH sL hs
    have hpres : ∀ aH sH', (aH, sH') ∈ (SchedContext_A.maybe_add_empty_tail scPtr sH).1 →
        HasNonEmptyRefills scPtr sH' := by
      intro aH sH' hm
      unfold SchedContext_A.maybe_add_empty_tail at hm
      simp only [holBind, holFunApp] at hm
      rcases hm with ⟨⟨rob, s1⟩, m1, m2⟩
      have hs1 : s1 = sH := by
        unfold Sporadic_A.is_round_robin at m1
        simp only [holBind, holReturn, Set.mem_singleton_iff] at m1
        rcases m1 with ⟨⟨sc1, s1'⟩, msc, hm_eq⟩
        cases hm_eq
        exact getSchedContext_state_eq msc
      rw [hs1] at m2
      cases rob with
      | false =>
        simp [holWhen, holReturn] at m2; rcases m2 with ⟨_, rfl⟩; exact ⟨sc, n, hkh, hne⟩
      | true =>
        simp only [holWhen, ↓reduceIte, holBind] at m2
        rcases m2 with ⟨⟨hd, s2⟩, mhd, ⟨_, s3⟩, hm3, madd⟩
        simp only [holReturn, Set.mem_singleton_iff] at hm3
        cases hm3
        have hs2 : s2 = sH := hhead_stay sH hd s2 mhd
        rw [hs2] at madd
        obtain ⟨sc0, n0, _, heq⟩ := updateSchedContext_kheap madd
        refine ⟨Structures_A.sched_context.sc_refills_update
            (fun refills => holListAppend refills [Structures_A.refill_ext.mk hd.r_time 0 ()]) sc0, n0, ?_, ?_⟩
        · rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq, HolZero.zeroVal]
        · cases sc0.sc_refills <;> simp [Structures_A.sched_context.sc_refills_update, holListAppend]
    exact ⟨hstep.1,
      fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := hstep.2.1 aH sH' m; ⟨aL, sL', mL, ha, hs', hpres aH sH' m⟩,
      fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := hstep.2.2 aL sL' m; ⟨aH, sH', mH, ha, hs', hpres aH sH' mH⟩⟩
  · refine mrel_bind (mrel_return (Ra := Eq) (aH := HolSub.subVal newBudget hH.r_amount) (by cases hH; rfl))
      fun uH uL hu => ?_
    subst hu
    refine mrel_bind (mrel_return (Ra := FunRel embRefill) (by cases hH; rfl)) fun nH nL hn => ?_
    subst hn
    intro sH sL ⟨hs, _⟩
    have hstep := refillAddTail_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr nH sH sL hs
    have hpres : ∀ aH sH', (aH, sH') ∈ (SchedContext_A.refill_add_tail scPtr nH sH).1 →
        HasNonEmptyRefills scPtr sH' := by
      intro aH sH' madd
      obtain ⟨sc0, n0, _, heq⟩ := updateSchedContext_kheap madd
      refine ⟨Structures_A.sched_context.sc_refills_update
          (fun refills => holListAppend refills [nH]) sc0, n0, ?_, ?_⟩
      · rw [heq]; simp [Structures_A.abstract_state.kheap_update, holFunUpd_eq]
      · simp [Structures_A.sched_context.sc_refills_update, holListAppend]
    exact ⟨hstep.1,
      fun aH sH' m => let ⟨aL, sL', mL, ha, hs'⟩ := hstep.2.1 aH sH' m; ⟨aL, sL', mL, ha, hs', hpres aH sH' m⟩,
      fun aL sL' m => let ⟨aH, sH', mH, ha, hs'⟩ := hstep.2.2 aL sL' m; ⟨aH, sH', mH, ha, hs', hpres aH sH' mH⟩⟩

theorem postpone_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.postpone scPtr) (Fl4SpecA64.postpone scPtr) := by
  unfold SchedContext_A.postpone Fl4SpecA64.postpone
  refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scPtr) fun oH oL ho => ?_
  subst ho
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases oH <;> simp [OptRel])) fun tH tL ht => ?_
  subst ht
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tH) ?_
  refine mrel_kbind (tcbReleaseEnqueue_equiv tH) ?_
  exact mrel_modify fun _ _ hs => { hs with reprogramTimer_eq := rfl }

theorem schedContextResume_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.sched_context_resume scPtr) (Fl4SpecA64.schedContextResume scPtr) := by
  unfold SchedContext_A.sched_context_resume Fl4SpecA64.schedContextResume
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by
    cases h : scH.sc_tcb <;> simp [h, OptRel, embSchedContext])) fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tH).symm) fun schH schL hsch => ?_
  subst hsch
  refine mrel_when Iff.rfl fun _ => ?_
  refine mrel_bind (threadGet_equiv (Ra := FunRel embThreadState) (fun _ => rfl) tH) fun tsH tsL hts => ?_
  subst hts
  refine mrel_bind (getScRefillReady_equiv scPtr) fun rdH rdL hrd => ?_
  subst hrd
  refine mrel_bind (getScRefillSufficient_equiv hop scPtr 0) fun sfH sfL hsf => ?_
  subst hsf
  refine mrel_when (by
    simp [holConj_eq_true, holNot_eq_true, runnable_eq, Fl4SpecA64.scActive,
      embSchedContext, activeSc_eq]) fun _ => ?_
  refine mrel_bind (threadGet_equiv (fun _ => rfl) tH) fun dH dL hd => ?_
  subst hd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) tH) fun pH pL hp => ?_
  subst hp
  refine mrel_bind (getTcbQueue_equiv dH pH) fun qH qL hq => ?_
  subst hq
  refine mrel_kbind (mrel_assert (by simp [holNot_eq_true, holMember_eq_true, holListSet_eq])) ?_
  exact postpone_equiv scPtr

theorem schedContextUpdateConsumed_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.sched_context_update_consumed scPtr)
      (Fl4SpecA64.schedContextUpdateConsumed scPtr) := by
  unfold SchedContext_A.sched_context_update_consumed Fl4SpecA64.schedContextUpdateConsumed
    Fl4SpecA64.setScObjRef
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  refine mrel_bind (mrel_return (aH := scH.sc_consumed) rfl) fun cH cL hc => ?_
  subst hc
  refine mrel_if (by simp [holLe_eq_true, HolOrd.leVal, hop.maxTicksToUs_eq])
    (fun _ => mrel_kbind (updateSchedContext_equiv (fun sc => by
      cases sc; simp [embSchedContext, Structures_A.sched_context.sc_consumed_update,
        Fl4SpecA64.scConsumedUpdate, hop.maxTicksToUs_eq, HolSub.subVal]) scPtr)
      (mrel_return (by rw [hop.maxTicksToUs_eq, ticksToUs_eq hop])))
    (fun _ => mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr)
      (mrel_return (by rw [ticksToUs_eq hop]; rfl)))

theorem returnConsumed_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.return_consumed scPtr) (Fl4SpecA64.returnConsumed scPtr) := by
  unfold SchedContext_A.return_consumed Fl4SpecA64.returnConsumed
  refine mrel_bind (schedContextUpdateConsumed_equiv hop scPtr) fun cH cL hc => ?_
  subst hc
  exact mrel_return (by simp [wordsFromTime_eq])

theorem schedContextCancelYieldTo_equiv (thread : ObjRef) :
    MRel SR Eq
      (SchedContext_A.sched_context_cancel_yield_to thread)
      (Fl4SpecA64.schedContextCancelYieldTo thread) := by
  unfold SchedContext_A.sched_context_cancel_yield_to Fl4SpecA64.schedContextCancelYieldTo
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thread) fun oH oL ho => ?_
  subst ho
  refine mrel_maybeM (Ra := Eq) (fun scH scL hsc => by
    subst hsc
    exact mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scH none)
      (setTcbObjRef_equiv (fun _ _ => rfl) thread none)) (by cases oH <;> simp [OptRel])

/-- Parameterized `set_consumed` (downstream of Delta #2 `reply_from_kernel`). -/
def set_consumed_p (sc_ptr tcb_ptr : ObjRef) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (SchedContext_A.sched_context_update_consumed sc_ptr) fun consumed =>
    Patched.reply_from_kernel tcb_ptr (HolZero.zeroVal, Arch_Structs_A.words_from_time consumed)

theorem patched_setConsumed_equiv (hop : OpaqueRel RestRel) (scPtr tcbPtr : ObjRef) :
    MRel SR Eq
      (set_consumed_p scPtr tcbPtr) (Fl4SpecA64.setConsumed scPtr tcbPtr) := by
  unfold set_consumed_p Fl4SpecA64.setConsumed
  refine mrel_bind (schedContextUpdateConsumed_equiv hop scPtr) fun cH cL hc => ?_
  subst hc
  rw [wordsFromTime_eq]
  exact patched_replyFromKernel_equiv tcbPtr (0, Arch_Structs_A.words_from_time cH)

/-- Parameterized `complete_yield_to` (downstream of Delta #2 `reply_from_kernel`). -/
def complete_yield_to_p (tcb_ptr : ObjRef) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_yield_to tcb_ptr) fun yt_opt =>
    holMaybeM (fun sc_ptr =>
      holBind (set_consumed_p sc_ptr tcb_ptr)
        (holKBind (SchedContext_A.sched_context_cancel_yield_to tcb_ptr))) yt_opt

theorem patched_completeYieldTo_equiv (hop : OpaqueRel RestRel) (tcbPtr : ObjRef) :
    MRel SR Eq
      (complete_yield_to_p tcbPtr) (Fl4SpecA64.completeYieldTo tcbPtr) := by
  unfold complete_yield_to_p Fl4SpecA64.completeYieldTo
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcbPtr) fun oH oL ho => ?_
  subst ho
  refine mrel_maybeM (Ra := Eq) (fun scH scL hsc => by
    subst hsc
    exact mrel_kbind (patched_setConsumed_equiv hop scH tcbPtr)
      (schedContextCancelYieldTo_equiv tcbPtr)) (by cases oH <;> simp [OptRel])

/-- Parameterized `sched_context_unbind_yield_from` (downstream of Delta #2 `reply_from_kernel`). -/
def sched_context_unbind_yield_from_p (sc_ptr : ObjRef) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_sched_context sc_ptr) fun sc =>
    holMaybeM complete_yield_to_p sc.sc_yield_from

theorem patched_schedContextUnbindYieldFrom_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (sched_context_unbind_yield_from_p scPtr) (Fl4SpecA64.schedContextUnbindYieldFrom scPtr) := by
  unfold sched_context_unbind_yield_from_p Fl4SpecA64.schedContextUnbindYieldFrom
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  refine mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact patched_completeYieldTo_equiv hop tH)
    (by cases h : scH.sc_yield_from <;> simp [h, OptRel, embSchedContext])

theorem testPossibleSwitchTo_equiv (hop : OpaqueRel RestRel) (tcbPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.test_possible_switch_to tcbPtr) (Fl4SpecA64.testPossibleSwitchTo tcbPtr) := by
  unfold SchedContext_A.test_possible_switch_to Fl4SpecA64.testPossibleSwitchTo
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tcbPtr).symm) fun bH bL hb => ?_
  subst hb
  exact mrel_when Iff.rfl fun _ => possibleSwitchTo_equiv hop tcbPtr

theorem schedContextBindTcb_equiv (hop : OpaqueRel RestRel) (scPtr tcbPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.sched_context_bind_tcb scPtr tcbPtr)
      (Fl4SpecA64.schedContextBindTcb scPtr tcbPtr) := by
  unfold SchedContext_A.sched_context_bind_tcb Fl4SpecA64.schedContextBindTcb
  refine mrel_kbind (setTcbObjRef_equiv (fun _ _ => rfl) tcbPtr (some scPtr)) ?_
  refine mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scPtr (some tcbPtr)) ?_
  refine mrel_kbind (ifSporadicActiveCurScTestRefillUnblockCheck_equiv (some scPtr)) ?_
  refine mrel_kbind (schedContextResume_equiv hop scPtr) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tcbPtr).symm) fun bH bL hb => ?_
  subst hb
  exact mrel_when Iff.rfl fun _ =>
    mrel_kbind (tcbSchedAction_equiv tcbSchedEnqueue_eq tcbPtr) (rescheduleRequired_equiv hop)

theorem schedContextSetInactive_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.sched_context_set_inactive scPtr)
      (Fl4SpecA64.schedContextSetInactive scPtr) := by
  unfold SchedContext_A.sched_context_set_inactive Fl4SpecA64.schedContextSetInactive
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  refine mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr) ?_
  exact updateSchedContext_equiv (fun _ => rfl) scPtr

/-- Parameterized `unbind_from_sc` (downstream of Delta #2 `reply_from_kernel`). -/
def unbind_from_sc_p (tcb_ptr : ObjRef) : HolNonDet (Structures_A.state ZH) Unit :=
  holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context tcb_ptr) fun sc_ptr_opt =>
    holBind (holMaybeM IpcCancel_A.sched_context_unbind_tcb sc_ptr_opt)
      (holKBind (holMaybeM (fun scptr =>
        holBind (KHeap_A.get_sched_context scptr) fun sc =>
          holMaybeM complete_yield_to_p sc.sc_yield_from) sc_ptr_opt))

theorem patched_unbindFromSc_equiv (hop : OpaqueRel RestRel) (tcbPtr : ObjRef) :
    MRel SR Eq
      (unbind_from_sc_p tcbPtr) (Fl4SpecA64.unbindFromSc tcbPtr) := by
  unfold unbind_from_sc_p Fl4SpecA64.unbindFromSc
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcbPtr) fun oH oL ho => ?_
  subst ho
  refine mrel_kbind (mrel_maybeM (Ra := Eq) (fun scH scL hsc => by subst hsc; exact schedContextUnbindTcb_equiv hop scH)
      (by cases oH <;> simp [OptRel])) ?_
  refine mrel_maybeM (Ra := Eq) (fun scH scL hsc => by
    subst hsc
    refine mrel_bind (getSchedContext_equiv scH) fun sc0H sc0L hsc0 => ?_
    subst hsc0
    exact mrel_maybeM (Ra := Eq) (fun tH tL ht => by subst ht; exact patched_completeYieldTo_equiv hop tH)
      (by cases h : sc0H.sc_yield_from <;> simp [h, OptRel, embSchedContext]))
    (by cases oH <;> simp [OptRel])

theorem maybeDonateSc_equiv (hop : OpaqueRel RestRel) (tcbPtr ntfnPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.maybe_donate_sc tcbPtr ntfnPtr)
      (Fl4SpecA64.maybeDonateSc tcbPtr ntfnPtr) := by
  unfold SchedContext_A.maybe_donate_sc Fl4SpecA64.maybeDonateSc
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcbPtr) fun oH oL ho => ?_
  subst ho
  refine mrel_when (by simp [holEq_eq_true]) fun _ => ?_
  refine mrel_bind (getNtfnObjRef_equiv (fun _ => rfl) ntfnPtr) fun noH noL hno => ?_
  subst hno
  refine mrel_maybeM (Ra := Eq) (fun scH scL hsc => ?_) (by cases noH <;> simp [OptRel])
  subst hsc
  refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scH) fun toH toL hto => ?_
  subst hto
  refine mrel_when (by simp [holEq_eq_true]) fun _ => ?_
  exact mrel_kbind (schedContextDonate_equiv hop scH tcbPtr) (schedContextResume_equiv hop scH)

theorem maybeReturnSc_equiv (hop : OpaqueRel RestRel) (ntfnPtr tcbPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.maybe_return_sc ntfnPtr tcbPtr)
      (Fl4SpecA64.maybeReturnSc ntfnPtr tcbPtr) := by
  unfold SchedContext_A.maybe_return_sc Fl4SpecA64.maybeReturnSc
  refine mrel_bind (getNtfnObjRef_equiv (fun _ => rfl) ntfnPtr) fun nH nL hn => ?_
  subst hn
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) tcbPtr) fun tH tL ht => ?_
  subst ht
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]) fun _ => ?_
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases nH <;> simp [OptRel])) fun scH scL hsc => ?_
  subst hsc
  refine mrel_kbind (setTcbObjRef_equiv (fun _ _ => rfl) tcbPtr none) ?_
  refine mrel_kbind (setScObjRef_equiv (fun _ _ => rfl) scH none) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_
  subst hct
  exact mrel_when (by simp [holEq_eq_true]) fun _ => rescheduleRequired_equiv hop

/-- Side condition for `commit_time`: when the active non-idle current scheduling context has
positive consumed time, its refill list is non-empty (round-robin) or `RefillBudgetCheckSafe`
(sporadic) — both consequences of seL4's `valid_sched_context`. -/
def CommitTimeSafe (sH : Structures_A.state ZH) : Prop :=
  (∃ sc n, sH.kheap sH.cur_sc = some (.SchedContext sc n) ∧ KHeap_A.active_sc sc.sc_refill_max = true) →
  sH.cur_sc ≠ Machine_A.idle_sc_ptr →
  (0 : BitVec 64) < sH.consumed_time →
  (HasNonEmptyRefills sH.cur_sc sH ∧ RefillBudgetCheckSafe sH.consumed_time sH)

theorem commitTime_equiv (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : CommitTimeSafe sH) :
    MRelStep SR Eq
      (SchedContext_A.commit_time sH) (Fl4SpecA64.commitTime sL) := by
  unfold SchedContext_A.commit_time Fl4SpecA64.commitTime
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun cscH cscL hcsc s0H s0L hs0 hm0 => ?_
  subst hcsc
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm0
  obtain ⟨hcsc0, hs0eq⟩ := hm0
  subst hcsc0
  rw [hs0eq] at hs0 ⊢
  refine mrelStep_bind_mem (getScActive_equiv sH.cur_sc sH s0L hs0)
    fun actH actL hact s1H s1L hs1 hm1 => ?_
  subst hact
  have hact_witness : s1H = sH ∧ (actH = true →
      ∃ sc n, sH.kheap sH.cur_sc = some (.SchedContext sc n) ∧ KHeap_A.active_sc sc.sc_refill_max = true) := by
    unfold KHeap_A.get_sc_active KHeap_A.read_sc_active KHeap_A.read_sched_context
      KHeap_A.read_object holSwp at hm1
    cases hk : sH.kheap sH.cur_sc with
    | none => simp [hk, holGetsThe, holAssertOpt, holOBind, holFail] at hm1
    | some ko =>
      cases ko with
      | SchedContext sc n =>
        simp [hk, holFunApp, holGetsThe, holAssertOpt, holOBind, holOReturn, holReturn,
          Structures_A.case_kernel_object] at hm1
        rcases hm1 with ⟨rfl, rfl⟩
        exact ⟨rfl, fun h => ⟨sc, n, rfl, h⟩⟩
      | _ => simp [hk, holGetsThe, holAssertOpt, holOBind, holOFail, holFail,
          Structures_A.case_kernel_object] at hm1
  obtain ⟨hs1eq, hactW⟩ := hact_witness
  rw [hs1eq] at hs1 ⊢
  change MRelStep SR Eq (holBind _ _ sH) (NonDet.bind _ _ s1L)
  refine mrelStep_bind (Rs' := SR) (Ra := Eq) ?_ (fun _ _ _ s2H s2L hs2 =>
    mrel_modify (fun _ _ h => { h with consumedTime_eq := rfl }) s2H s2L hs2)
  dsimp only [holFunApp]
  refine mrelStep_when (by simp [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true, idleScPtr_eq]) hs1
    fun ⟨hactTrue, hneIdle⟩ => ?_
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.consumedTime_eq.symm) sH s1L hs1)
    fun ctH ctL hct s1aH s1aL hs1a hm1a => ?_
  subst hct
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm1a
  obtain ⟨hct0, hs1aeq⟩ := hm1a
  subst hct0
  rw [hs1aeq] at hs1a ⊢
  change MRelStep SR Eq (holBind _ _ sH) (NonDet.bind _ _ s1aL)
  refine mrelStep_bind (Rs' := SR) (Ra := Eq) ?_ (fun _ _ _ s1bH s1bL hs1b =>
    updateSchedContext_equiv (fun sc => by
      cases sc; simp [embSchedContext, Structures_A.sched_context.sc_consumed_update, HolAdd.addVal])
      sH.cur_sc s1bH s1bL hs1b)
  refine mrelStep_when (by simp [holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal]) hs1a fun hpos => ?_
  have hsafe' := hsafe (hactW hactTrue) (by rw [← idleScPtr_eq]; exact hneIdle) hpos
  refine mrelStep_bind_mem (isRoundRobin_equiv sH.cur_sc sH s1aL hs1a)
    fun robH robL hrob s1cH s1cL hs1c hm1c => ?_
  subst hrob
  have hs1c_eq : s1cH = sH := by
    unfold Sporadic_A.is_round_robin at hm1c
    simp only [holBind, holReturn, Set.mem_singleton_iff] at hm1c
    rcases hm1c with ⟨⟨sc1, s1'⟩, msc, hm_eq⟩
    cases hm_eq
    exact getSchedContext_state_eq msc
  rw [hs1c_eq] at hs1c ⊢
  cases robH with
  | true =>
    simp only [holIf_true, ↓reduceIte]
    exact mrel_drop_post (refillBudgetCheckRoundRobin_equiv sH.consumed_time) sH s1cL ⟨hs1c, hsafe'.1⟩
  | false =>
    simp only [holIf_false, Bool.false_eq_true, ↓reduceIte]
    exact refillBudgetCheck_equiv hop sH.consumed_time hs1c hsafe'.2

theorem updateRestartPc_equiv (threadPtr : ObjRef) :
    MRel SR Eq
      (SchedContext_A.update_restart_pc threadPtr)
      (Fl4SpecA64.updateRestartPc threadPtr) := by
  unfold SchedContext_A.update_restart_pc Fl4SpecA64.updateRestartPc
  refine asUser_equiv ?_ threadPtr
  rw [nextInstructionRegister_eq, faultRegister_eq]
  refine mrel_bind (getRegister_equiv _) fun vH vL hv => ?_
  subst hv
  exact setRegister_equiv _ vH

theorem suspend_equiv (thread : ObjRef) :
    MRel SR Eq
      (SchedContext_A.suspend thread) (Fl4SpecA64.suspend thread) := by
  unfold SchedContext_A.suspend Fl4SpecA64.suspend
  refine mrel_kbind (cancelIpc_equiv thread) ?_
  refine mrel_bind (getThreadState_equiv thread) fun tsH tsL hts => ?_
  subst hts
  refine mrel_kbind (mrel_when (by cases tsH <;> simp [holEq_eq_true, embThreadState])
    fun _ => updateRestartPc_equiv thread) ?_
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq thread) ?_
  refine mrel_kbind (tcbReleaseRemove_equiv thread) ?_
  refine mrel_kbind (schedContextCancelYieldTo_equiv thread) ?_
  exact setThreadState_equiv thread .Inactive

end SchedContextMonad

end
end L4vRefA64.Equiv.SchedContext
