/-
Equivalence proofs for `Fl4SpecA64/KHeap.lean` directly against unmodified
`L4vRefA64.Spec.{KHeap_A, ArchVSpaceAcc_A}`.

Includes:
- Every `KHeap_A` projection, object/TCB/simple_ko/IRQ/SC/refill/scheduler/user-context/preemption op.
- Every `ArchVSpaceAcc_A` ASID/PT/PTE accessor and address helper.
- Full machine-checked graph-to-fuel correspondence for `pt_walk` ↔ `ptWalk`
  (`pt_walk_graph_iff`, `ptWalk_equiv`) and `pt_lookup_from_level` ↔ `ptLookupFromLevel`
  (`pt_lookup_from_level_graph_iff`, `ptLookupFromLevel_equiv`).
-/
import L4vRefA64.Equiv.Deterministic

namespace L4vRefA64.Equiv.KHeap

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## KHeap_A: Pure Projections & Helpers -/

theorem tcbOf_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.tcbOf (embKernelObject ko) = (KHeap_A.tcb_of ko).map embTcb := by
  cases ko <;> rfl

theorem scFieldsOf_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.scFieldsOf (embKernelObject ko) =
      (KHeap_A.sc_fields_of ko).map (fun (sc, n) => (embSchedContext sc, n)) := by
  cases ko <;> rfl

theorem scOf_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.scOf (embKernelObject ko) = (KHeap_A.sc_of ko).map embSchedContext := by
  cases ko <;> rfl

theorem cnodeOf_eq (ko : Structures_A.kernel_object) :
    Fl4SpecA64.cnodeOf (embKernelObject ko) =
      (KHeap_A.cnode_of ko).map (fun (sz, cn) => (sz, embCnodeContents cn)) := by
  cases ko <;> rfl

theorem isSimpleType_iff (ko : Structures_A.kernel_object) :
    KHeap_A.is_simple_type ko = true ↔ Fl4SpecA64.isSimpleType (embKernelObject ko) := by
  unfold KHeap_A.is_simple_type Fl4SpecA64.isSimpleType
  rw [aType_eq]
  cases Structures_A.a_type ko <;> simp [embAType, holInsert_eq]

theorem ntfnSetBoundTcb_eq (n : Structures_A.notification) (t : Option ObjRef) :
    Fl4SpecA64.ntfnSetBoundTcb (embNotification n) t =
      embNotification (KHeap_A.ntfn_set_bound_tcb n t) := rfl

theorem ntfnSetObj_eq (n : Structures_A.notification) (a : Structures_A.ntfn) :
    Fl4SpecA64.ntfnSetObj (embNotification n) (embNtfn a) =
      embNotification (KHeap_A.ntfn_set_obj n a) := rfl

theorem activeSc_eq (n : Nat) : Fl4SpecA64.activeSc n = KHeap_A.active_sc n := by
  unfold Fl4SpecA64.activeSc KHeap_A.active_sc
  apply Bool.eq_iff_iff.mpr
  rw [holLt_eq_true]
  change decide (0 < n) = true ↔ 0 < n
  by_cases h : 0 < n <;> simp [h]

theorem scActive_eq (sc : Structures_A.sched_context) :
    Fl4SpecA64.scActive (embSchedContext sc) = KHeap_A.sc_active sc :=
  activeSc_eq sc.sc_refill_max

theorem refillHd_eq (sc : Structures_A.sched_context) (hne : sc.sc_refills ≠ []) :
    Fl4SpecA64.refillHd (embSchedContext sc) = embRefill (KHeap_A.refill_hd sc) := by
  cases h : sc.sc_refills with
  | nil => exact absurd h hne
  | cons r rs => simp [Fl4SpecA64.refillHd, KHeap_A.refill_hd, embSchedContext, h, holHd, the]

theorem refillTl_eq (sc : Structures_A.sched_context) (hne : sc.sc_refills ≠ []) :
    Fl4SpecA64.refillTl (embSchedContext sc) = embRefill (KHeap_A.refill_tl sc) := by
  unfold Fl4SpecA64.refillTl KHeap_A.refill_tl
  simp only [embSchedContext]
  generalize sc.sc_refills = rs at hne ⊢
  induction rs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [holLast, holTheOpt, the]
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      simpa [holLast, List.getLast?_cons_cons] using ih hne'

theorem refillCapacity_eq (usage : Time) (r : Structures_A.refill) :
    Fl4SpecA64.refillCapacity usage (embRefill r) = KHeap_A.refill_capacity usage r := by
  unfold Fl4SpecA64.refillCapacity KHeap_A.refill_capacity
  simp only [embRefill, holIf_eq, holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal, HolSub.subVal]
  rfl

theorem refillSufficient_eq {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (usage : Time) (r : Structures_A.refill) :
    Fl4SpecA64.refillSufficient usage (embRefill r) = KHeap_A.refill_sufficient usage r := by
  unfold Fl4SpecA64.refillSufficient KHeap_A.refill_sufficient
  rw [refillCapacity_eq, MIN_BUDGET_eq hop]
  apply Bool.eq_iff_iff.mpr
  rw [holLe_eq_true]
  change decide (Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r) = true ↔
    Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r
  by_cases h : Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r <;> simp [h]

theorem refillReady'_eq (usage curtime : Time) (r : Structures_A.refill) :
    Fl4SpecA64.refillReady' usage curtime (embRefill r) = KHeap_A.refill_ready' usage curtime r := by
  unfold Fl4SpecA64.refillReady' KHeap_A.refill_ready'
  apply Bool.eq_iff_iff.mpr
  rw [holLe_eq_true]
  change decide (r.r_time + usage ≤ curtime) = true ↔ r.r_time + usage ≤ curtime
  by_cases h : r.r_time + usage ≤ curtime <;> simp [h]

theorem refillReady_eq (curtime : Time) (r : Structures_A.refill) :
    Fl4SpecA64.refillReady curtime (embRefill r) = KHeap_A.refill_ready curtime r := by
  unfold Fl4SpecA64.refillReady KHeap_A.refill_ready
  exact refillReady'_eq 0 curtime r

theorem scReleased_eq (curtime : Time) (sc : Structures_A.sched_context)
    (hne : sc.sc_refills ≠ []) :
    Fl4SpecA64.scReleased curtime (embSchedContext sc) = KHeap_A.sc_released curtime sc := by
  unfold Fl4SpecA64.scReleased KHeap_A.sc_released
  rw [scActive_eq, KHeap_A.sc_active, refillHd_eq sc hne, KHeap_A.refill_hd, refillReady_eq,
    KHeap_A.refill_ready]
  cases KHeap_A.active_sc sc.sc_refill_max <;> simp [holConj]

theorem tcbSchedEnqueue_eq (t : ObjRef) (q : List ObjRef) :
    Fl4SpecA64.tcbSchedEnqueue t q = KHeap_A.tcb_sched_enqueue t q := by
  unfold Fl4SpecA64.tcbSchedEnqueue KHeap_A.tcb_sched_enqueue
  simp only [holIf_eq, holNot_eq_true, ne_eq, holMember_eq_true, holListSet_eq, Set.mem_ofPred_eq]

theorem tcbSchedAppend_eq (t : ObjRef) (q : List ObjRef) :
    Fl4SpecA64.tcbSchedAppend t q = KHeap_A.tcb_sched_append t q := by
  unfold Fl4SpecA64.tcbSchedAppend KHeap_A.tcb_sched_append
  simp only [holIf_eq, holNot_eq_true, ne_eq, holMember_eq_true, holListSet_eq, Set.mem_ofPred_eq,
    holListAppend_eq]

theorem tcbSchedDequeue_eq (t : ObjRef) (q : List ObjRef) :
    Fl4SpecA64.tcbSchedDequeue t q = KHeap_A.tcb_sched_dequeue t q := by
  unfold Fl4SpecA64.tcbSchedDequeue KHeap_A.tcb_sched_dequeue
  simp only [holListFilter_eq]
  congr 1; funext x
  by_cases h : t = x <;> simp [h, holNot, holEq]

/-! ## KHeap_A: State Projections & Monadic Operations -/

section KHeapMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem tcbsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.tcbsOf sL p = (KHeap_A.tcbs_of sH p).map embTcb := by
  unfold Fl4SpecA64.tcbsOf Fl4SpecA64.tcbsOfKh KHeap_A.tcbs_of KHeap_A.tcbs_of_kh
  unfold Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [tcbOf_eq]

theorem scsFieldsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.scsFieldsOf sL p =
      (KHeap_A.scs_fields_of sH p).map (fun (sc, n) => (embSchedContext sc, n)) := by
  unfold Fl4SpecA64.scsFieldsOf KHeap_A.scs_fields_of Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [scFieldsOf_eq]

theorem scsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.scsOf sL p = (KHeap_A.scs_of sH p).map embSchedContext := by
  unfold Fl4SpecA64.scsOf Fl4SpecA64.scsOfKh KHeap_A.scs_of KHeap_A.scs_of_kh
  unfold Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [scOf_eq]

theorem holBind_return_left {σ α β : Type} (a : α) (f : α → HolNonDet σ β) :
    holBind (holReturn a) f = f a := by
  funext s
  apply Prod.ext
  · ext p
    simp [holBind, holReturn]
  · simp [holBind, holReturn]

theorem holBind_assoc {σ α β γ : Type}
    (m : HolNonDet σ α) (f : α → HolNonDet σ β) (g : β → HolNonDet σ γ) :
    holBind (holBind m f) g = holBind m (fun a => holBind (f a) g) := by
  funext s
  apply Prod.ext
  · ext p
    simp only [holBind, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨b, s'', ⟨a, s', ha, hb⟩, hg⟩
      exact ⟨a, s', ha, b, s'', hb, hg⟩
    · rintro ⟨a, s', ha, b, s'', hb, hg⟩
      exact ⟨b, s'', ⟨a, s', ha, hb⟩, hg⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [holBind, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ((hm | ⟨a, s', ha, hf⟩) | ⟨b, s'', ⟨a, s', ha, hb⟩, hg⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨a, s', ha, Or.inl hf⟩
      · exact Or.inr ⟨a, s', ha, Or.inr ⟨b, s'', hb, hg⟩⟩
    · rintro (hm | ⟨a, s', ha, (hf | ⟨b, s'', hb, hg⟩)⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr ⟨a, s', ha, hf⟩)
      · exact Or.inr ⟨b, s'', ⟨a, s', ha, hb⟩, hg⟩

theorem lookup_bind {σH σL αH αL βH βL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop} {Rb : βH → βL → Prop}
    {fH : HolLookup σH αH} {fL : Lookup σL αL}
    {gH : αH → HolLookup σH βH} {gL : αL → Lookup σL βL}
    (hf : LookupRel Rs Ra fH fL)
    (hg : ∀ aH aL, Ra aH aL → LookupRel Rs Rb (gH aH) (gL aL)) :
    LookupRel Rs Rb (holOBind fH gH) (Bind.bind fL gL) := by
  intro sH sL hs
  have h := hf sH sL hs
  change OptRel Rb (match fH sH with | none => none | some a => gH a sH)
    (Option.bind (fL sL) (fun a => gL a sL))
  cases h1 : fH sH <;> cases h2 : fL sL <;> simp [h1, h2, OptRel] at h ⊢
  exact hg _ _ h sH sL hs

theorem lookup_oassert' {σH σL : Type} {Rs : σH → σL → Prop}
    {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    LookupRel Rs Eq (holOAssert b) (Lookup.oassert P) := by
  intro _ _ _
  unfold holOAssert holOReturn holOFail Lookup.oassert Lookup.oreturn Lookup.ofail
  by_cases hp : P
  · have hb : b = true := h.mpr hp; simp [hp, hb, OptRel]
  · have hb : b ≠ true := fun h1 => hp (h.mp h1); simp [hp, hb, OptRel]

theorem mask_eq {w : Nat} (n : Nat) :
    Fl4SpecA64.mask (w := w) n = holWordMask (w := w) n := rfl

theorem scSizesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.scSizesOf sL p = KHeap_A.sc_sizes_of sH p := by
  unfold Fl4SpecA64.scSizesOf KHeap_A.sc_sizes_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [scsFieldsOf_eq hs p]
  cases KHeap_A.scs_fields_of sH p <;> rfl

theorem cnodesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.cnodesOf sL p =
      (KHeap_A.cnodes_of sH p).map (fun (sz, cn) => (sz, embCnodeContents cn)) := by
  unfold Fl4SpecA64.cnodesOf KHeap_A.cnodes_of Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [cnodeOf_eq]

theorem cnodeSizesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.cnodeSizesOf sL p = KHeap_A.cnode_sizes_of sH p := by
  unfold Fl4SpecA64.cnodeSizesOf KHeap_A.cnode_sizes_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [cnodesOf_eq hs p]
  cases KHeap_A.cnodes_of sH p <;> rfl

theorem cnodeContentsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4SpecA64.cnodeContentsOf sL p = (KHeap_A.cnode_contents_of sH p).map embCnodeContents := by
  unfold Fl4SpecA64.cnodeContentsOf KHeap_A.cnode_contents_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [cnodesOf_eq hs p]
  cases KHeap_A.cnodes_of sH p <;> rfl

theorem readObject_equiv (ptr : ObjRef) :
    LookupRel SR (FunRel embKernelObject)
      (KHeap_A.read_object ptr) (Fl4SpecA64.readObject ptr) := by
  intro sH sL hs
  rw [optRel_funRel]
  exact hs.kheap_eq ptr

theorem getObject_equiv (ptr : ObjRef) :
    MRel SR (FunRel embKernelObject)
      (KHeap_A.get_object ptr) (Fl4SpecA64.getObject ptr) :=
  mrel_getsThe (readObject_equiv ptr)

private theorem embAType_eq_iff (a b : Structures_A.a_type_T) :
    embAType a = embAType b ↔ a = b := by
  constructor
  · intro h; cases a <;> cases b <;> simp [embAType] at h ⊢ <;>
      first | exact h | exact embAAType_injective h
  · rintro rfl; rfl

theorem setObject_equiv (ptr : ObjRef) (obj : Structures_A.kernel_object) :
    MRel SR Eq
      (KHeap_A.set_object ptr obj) (Fl4SpecA64.setObject ptr (embKernelObject obj)) := by
  unfold KHeap_A.set_object Fl4SpecA64.setObject
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, aType_eq, embAType_eq_iff])) ?_
  refine mrel_bind (mrel_get (Rs := SR)) fun sH sL hs => ?_
  refine mrel_put ?_
  refine { hs with kheap_eq := fun p => ?_ }
  by_cases hp : p = ptr
  · subst hp; simp [Structures_A.abstract_state.kheap_update, Function.update, holFunUpd_eq]
  · simp [Structures_A.abstract_state.kheap_update, Function.update, holFunUpd_eq, hp, hs.kheap_eq p]

theorem getTcb_equiv (tcbRef : ObjRef) :
    LookupRel SR (FunRel embTcb)
      (KHeap_A.get_tcb tcbRef) (Fl4SpecA64.getTcb tcbRef) := by
  intro sH sL hs
  rw [optRel_funRel]
  unfold Fl4SpecA64.getTcb KHeap_A.get_tcb Fl4SpecA64.readObject KHeap_A.read_object holSwp
  rw [hs.kheap_eq tcbRef]
  cases sH.kheap tcbRef with
  | none => rfl
  | some ko => cases ko <;> rfl

theorem threadRead_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : Structures_A.tcb → αH} {fL : Tcb → αL}
    (hf : ∀ t, Ra (fH t) (fL (embTcb t))) (tptr : ObjRef) :
    LookupRel SR Ra
      (KHeap_A.thread_read fH tptr) (Fl4SpecA64.threadRead fL tptr) := by
  unfold KHeap_A.thread_read Fl4SpecA64.threadRead holOLiftM Lookup.oliftM
  exact lookup_bind (getTcb_equiv tptr) fun tH tL ht => by
    subst ht; exact lookup_oreturn (hf tH)

theorem threadGet_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : Structures_A.tcb → αH} {fL : Tcb → αL}
    (hf : ∀ t, Ra (fH t) (fL (embTcb t))) (tptr : ObjRef) :
    MRel SR Ra
      (KHeap_A.thread_get fH tptr) (Fl4SpecA64.threadGet fL tptr) := by
  unfold KHeap_A.thread_get Fl4SpecA64.threadGet
  exact mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => by
    subst ht; exact mrel_return (hf tH)

theorem threadSet_equiv
    {fH : Structures_A.tcb → Structures_A.tcb} {fL : Tcb → Tcb}
    (hf : ∀ t, fL (embTcb t) = embTcb (fH t)) (tptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.thread_set fH tptr) (Fl4SpecA64.threadSet fL tptr) := by
  unfold KHeap_A.thread_set Fl4SpecA64.threadSet
  refine mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => ?_
  subst ht
  have heq : KernelObject.tcb (fL (embTcb tH)) = embKernelObject (.TCB (fH tH)) := by
    simp [embKernelObject, hf tH]
  rw [heq]
  exact setObject_equiv tptr (.TCB (fH tH))

theorem archThreadGet_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : Arch_Structs_A.arch_tcb → αH} {fL : ArchTcb → αL}
    (hf : ∀ a, Ra (fH a) (fL (embArchTcb a))) (tptr : ObjRef) :
    MRel SR Ra
      (KHeap_A.arch_thread_get fH tptr) (Fl4SpecA64.archThreadGet fL tptr) := by
  unfold KHeap_A.arch_thread_get Fl4SpecA64.archThreadGet
  exact mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => by
    subst ht; exact mrel_return (hf tH.tcb_arch)

theorem archThreadSet_equiv
    {fH : Arch_Structs_A.arch_tcb → Arch_Structs_A.arch_tcb} {fL : ArchTcb → ArchTcb}
    (hf : ∀ a, fL (embArchTcb a) = embArchTcb (fH a)) (tptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.arch_thread_set fH tptr) (Fl4SpecA64.archThreadSet fL tptr) := by
  unfold KHeap_A.arch_thread_set Fl4SpecA64.archThreadSet
  refine mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => ?_
  subst ht
  have heq : KernelObject.tcb { embTcb tH with tcbArch := fL (embTcb tH).tcbArch } =
      embKernelObject (.TCB (Structures_A.tcb.tcb_arch_update (fun _ => fH tH.tcb_arch) tH)) := by
    simp [embKernelObject, embTcb, Structures_A.tcb.tcb_arch_update, hf tH.tcb_arch]
  rw [heq]
  exact setObject_equiv tptr _

theorem readThreadState_equiv (ref : ObjRef) :
    LookupRel SR (FunRel embThreadState)
      (KHeap_A.read_thread_state ref) (Fl4SpecA64.readThreadState ref) :=
  threadRead_equiv (Ra := FunRel embThreadState) (fun _ => rfl) ref

theorem getThreadState_equiv (ref : ObjRef) :
    MRel SR (FunRel embThreadState)
      (KHeap_A.get_thread_state ref) (Fl4SpecA64.getThreadState ref) :=
  threadGet_equiv (Ra := FunRel embThreadState) (fun _ => rfl) ref

theorem readTcbObjRef_equiv
    {fH : Structures_A.tcb → Option ObjRef} {fL : Tcb → Option ObjRef}
    (hf : ∀ t, fL (embTcb t) = fH t) (ref : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_tcb_obj_ref fH ref) (Fl4SpecA64.readTcbObjRef fL ref) :=
  threadRead_equiv (fun t => (hf t).symm) ref

theorem getTcbObjRef_equiv
    {fH : Structures_A.tcb → Option ObjRef} {fL : Tcb → Option ObjRef}
    (hf : ∀ t, fL (embTcb t) = fH t) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_tcb_obj_ref fH ref) (Fl4SpecA64.getTcbObjRef fL ref) :=
  threadGet_equiv (fun t => (hf t).symm) ref

theorem setTcbObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.tcb → Structures_A.tcb}
    {fL : (Option ObjRef → Option ObjRef) → Tcb → Tcb}
    (hf : ∀ g t, fL g (embTcb t) = embTcb (fH g t))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.set_tcb_obj_ref fH ref new) (Fl4SpecA64.setTcbObjRef fL ref new) :=
  threadSet_equiv (fun t => hf (fun _ => new) t) ref

theorem partialInv_rel {αH αL βH βL : Type} [Nonempty αH] [Nonempty αL] [Nonempty βH]
    {e : αH → αL} {fH : αH → βH} {fL : αL → βL} {bH : βH} {bL : βL}
    (hiff : ∀ aH, fH aH = bH ↔ fL (e aH) = bL)
    (he_inj : ∀ a1 a2, fH a1 = bH → fH a2 = bH → e a1 = e a2 → a1 = a2)
    (hsurj : ∀ aL, fL aL = bL → ∃ aH, aL = e aH) :
    OptRel (FunRel e) (Lib.partial_inv fH bH) (Fl4SpecA64.partialInv fL bL) := by
  rw [optRel_funRel]
  unfold Lib.partial_inv Fl4SpecA64.partialInv
  have hex : (∃! aH, fH aH = bH) ↔ (∃! aL, fL aL = bL) := by
    constructor
    · rintro ⟨a0, ha0, hu0⟩
      refine ⟨e a0, (hiff a0).mp ha0, fun aL haL => ?_⟩
      obtain ⟨aH, rfl⟩ := hsurj aL haL
      rw [hu0 aH ((hiff aH).mpr haL)]
    · rintro ⟨aL0, haL0, huL0⟩
      obtain ⟨a0, rfl⟩ := hsurj aL0 haL0
      refine ⟨a0, (hiff a0).mpr haL0, fun aH haH => ?_⟩
      exact he_inj aH a0 haH ((hiff a0).mpr haL0) (huL0 (e aH) ((hiff aH).mp haH))
  by_cases h1 : ∃! aH, fH aH = bH
  · have h2 : ∃! aL, fL aL = bL := hex.mp h1
    have hhH : (holEx1 fun x => holEq (fH x) bH) = true := by
      unfold holEx1; rw [decide_eq_true_eq]
      rcases h1 with ⟨a0, ha0, hu0⟩
      exact ⟨a0, by simp [holEq_eq_true, ha0], fun y hy => hu0 y (by simpa [holEq_eq_true] using hy)⟩
    simp only [hhH, holIf_true, h2, ↓reduceIte, Option.map_some]
    congr 1
    unfold Fl4SpecA64.The holThe
    split_ifs with hL hH
    · have hspecL : fL (Classical.choose hL) = bL := (Classical.choose_spec hL).1
      have hspecH : fH (Classical.choose hH) = bH := by
        simpa [holEq_eq_true] using (Classical.choose_spec hH).1
      exact (Classical.choose_spec hL).2 (e (Classical.choose hH)) ((hiff _).mp hspecH) |>.symm
    · exfalso; apply hH
      rcases h1 with ⟨a0, ha0, hu0⟩
      exact ⟨a0, by simp [holEq_eq_true, ha0], fun y hy => hu0 y (by simpa [holEq_eq_true] using hy)⟩
    · exact absurd h2 hL
    · exact absurd h2 hL
  · have h2 : ¬∃! aL, fL aL = bL := fun h => h1 (hex.mpr h)
    have hhH : (holEx1 fun x => holEq (fH x) bH) = false := by
      cases hh : (holEx1 fun x => holEq (fH x) bH)
      · rfl
      · exfalso; unfold holEx1 at hh; rw [decide_eq_true_eq] at hh
        rcases hh with ⟨a0, ha0, hu0⟩
        exact h1 ⟨a0, by simpa [holEq_eq_true] using ha0,
          fun y hy => hu0 y (by simp [holEq_eq_true, hy])⟩
    simp only [hhH, holIf_false, h2, ↓reduceIte, Option.map_none]

private theorem partialInv_ko_rel {αH αL : Type} [Nonempty αH] [Nonempty αL]
    {e : αH → αL}
    (he_inj : Function.Injective e)
    {fH : αH → Structures_A.kernel_object} {fL : αL → KernelObject}
    (hfH_inj : Function.Injective fH)
    (hf : ∀ a, fL (e a) = embKernelObject (fH a))
    (hsurj : ∀ ko aL, fL aL = embKernelObject ko → ∃ aH, aL = e aH ∧ fH aH = ko)
    (koH : Structures_A.kernel_object) :
    OptRel (FunRel e) (Lib.partial_inv fH koH) (Fl4SpecA64.partialInv fL (embKernelObject koH)) :=
  partialInv_rel
    (fun aH => ⟨fun h => by rw [hf, h], fun h => by
      obtain ⟨aH', he, hfa⟩ := hsurj koH (e aH) h
      rw [he_inj he]; exact hfa⟩)
    (fun a1 a2 h1 h2 _ => hfH_inj (h1.trans h2.symm))
    (fun aL h => let ⟨aH, he, _⟩ := hsurj koH aL h; ⟨aH, he⟩)

theorem getSimpleKo_equiv {αH αL : Type} [Nonempty αH] [Nonempty αL]
    {e : αH → αL}
    (he_inj : Function.Injective e)
    {fH : αH → Structures_A.kernel_object} {fL : αL → KernelObject}
    (hfH_inj : Function.Injective fH)
    (hf : ∀ a, fL (e a) = embKernelObject (fH a))
    (hsurj : ∀ ko aL, fL aL = embKernelObject ko → ∃ aH, aL = e aH ∧ fH aH = ko)
    (ptr : ObjRef) :
    MRel SR (FunRel e)
      (KHeap_A.get_simple_ko fH ptr) (Fl4SpecA64.getSimpleKo fL ptr) := by
  unfold KHeap_A.get_simple_ko Fl4SpecA64.getSimpleKo
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  have hst : holMember (Structures_A.a_type koH)
      (holInsert Structures_A.a_type_T.AEndpoint
        (holInsert Structures_A.a_type_T.ANTFN
          (holInsert Structures_A.a_type_T.AReply HolCompleteLattice.holBot))) = true ↔
      Fl4SpecA64.isSimpleType (embKernelObject koH) := by
    simpa [KHeap_A.is_simple_type, HolCompleteLattice.holBot] using isSimpleType_iff koH
  refine mrel_kbind (mrel_assert hst) ?_
  have hpi := partialInv_ko_rel he_inj hfH_inj hf hsurj koH
  cases hH : Lib.partial_inv fH koH <;>
    cases hL : Fl4SpecA64.partialInv fL (embKernelObject koH) <;>
    simp [hH, hL, OptRel] at hpi ⊢
  · exact mrel_fail
  · exact mrel_return hpi

theorem setSimpleKo_equiv {αH αL : Type} [Nonempty αH] [Nonempty αL]
    {e : αH → αL}
    (he_inj : Function.Injective e)
    {fH : αH → Structures_A.kernel_object} {fL : αL → KernelObject}
    (hfH_inj : Function.Injective fH)
    (hf : ∀ a, fL (e a) = embKernelObject (fH a))
    (hsurj : ∀ ko aL, fL aL = embKernelObject ko → ∃ aH, aL = e aH ∧ fH aH = ko)
    (ptr : ObjRef) (v : αH) :
    MRel SR Eq
      (KHeap_A.set_simple_ko fH ptr v) (Fl4SpecA64.setSimpleKo fL ptr (e v)) := by
  unfold KHeap_A.set_simple_ko Fl4SpecA64.setSimpleKo
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  have hst : holMember (Structures_A.a_type koH)
      (holInsert Structures_A.a_type_T.AEndpoint
        (holInsert Structures_A.a_type_T.ANTFN
          (holInsert Structures_A.a_type_T.AReply HolCompleteLattice.holBot))) = true ↔
      Fl4SpecA64.isSimpleType (embKernelObject koH) := by
    simpa [KHeap_A.is_simple_type, HolCompleteLattice.holBot] using isSimpleType_iff koH
  refine mrel_kbind (mrel_assert hst) ?_
  have hne : holNot (holEq (Lib.partial_inv fH koH) none) = true ↔
      Fl4SpecA64.partialInv fL (embKernelObject koH) ≠ none := by
    have hpi := partialInv_ko_rel he_inj hfH_inj hf hsurj koH
    rw [optRel_funRel] at hpi
    rw [hpi]
    simp [holNot_eq_true, ne_eq, holEq_eq_true]
  refine mrel_kbind (mrel_assert hne) ?_
  rw [hf v]
  exact setObject_equiv ptr (fH v)

theorem embEndpoint_injective : Function.Injective embEndpoint := by
  intro a b h; cases a <;> cases b <;> simp [embEndpoint] at h <;> try rfl
  · subst h; rfl
  · subst h; rfl

theorem embNotification_injective : Function.Injective embNotification := by
  intro ⟨o1, t1, s1, m1⟩ ⟨o2, t2, s2, m2⟩ h
  cases m1; cases m2
  simp only [embNotification, Notification.mk.injEq] at h
  rcases h with ⟨ho, ht, hs⟩
  have ho' : o1 = o2 := by
    cases o1 <;> cases o2 <;> simp [embNtfn] at ho <;> try rfl
    · subst ho; rfl
    · subst ho; rfl
  subst ho'; subst ht; subst hs; rfl

theorem embReply_injective : Function.Injective embReply := by
  intro ⟨t1, s1, m1⟩ ⟨t2, s2, m2⟩ h
  cases m1; cases m2
  simp only [embReply, Reply.mk.injEq] at h
  rcases h with ⟨ht, hs⟩; subst ht; subst hs; rfl

theorem getEndpoint_equiv (ptr : ObjRef) :
    MRel SR (FunRel embEndpoint)
      (KHeap_A.get_endpoint ptr) (Fl4SpecA64.getEndpoint ptr) := by
  unfold KHeap_A.get_endpoint Fl4SpecA64.getEndpoint
  exact getSimpleKo_equiv embEndpoint_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setEndpoint_equiv (ptr : ObjRef) (ep : Structures_A.endpoint) :
    MRel SR Eq
      (KHeap_A.set_endpoint ptr ep) (Fl4SpecA64.setEndpoint ptr (embEndpoint ep)) := by
  unfold KHeap_A.set_endpoint Fl4SpecA64.setEndpoint
  exact setSimpleKo_equiv embEndpoint_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr ep

theorem getNotification_equiv (ptr : ObjRef) :
    MRel SR (FunRel embNotification)
      (KHeap_A.get_notification ptr) (Fl4SpecA64.getNotification ptr) := by
  unfold KHeap_A.get_notification Fl4SpecA64.getNotification
  exact getSimpleKo_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setNotification_equiv (ptr : ObjRef) (ntfn : Structures_A.notification) :
    MRel SR Eq
      (KHeap_A.set_notification ptr ntfn) (Fl4SpecA64.setNotification ptr (embNotification ntfn)) := by
  unfold KHeap_A.set_notification Fl4SpecA64.setNotification
  exact setSimpleKo_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr ntfn

theorem getReply_equiv (ptr : ObjRef) :
    MRel SR (FunRel embReply)
      (KHeap_A.get_reply ptr) (Fl4SpecA64.getReply ptr) := by
  unfold KHeap_A.get_reply Fl4SpecA64.getReply
  exact getSimpleKo_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setReply_equiv (ptr : ObjRef) (r : Structures_A.reply) :
    MRel SR Eq
      (KHeap_A.set_reply ptr r) (Fl4SpecA64.setReply ptr (embReply r)) := by
  unfold KHeap_A.set_reply Fl4SpecA64.setReply
  exact setSimpleKo_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr r

theorem getReplyTcb_equiv (ptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_reply_tcb ptr) (Fl4SpecA64.getReplyTcb ptr) := by
  unfold KHeap_A.get_reply_tcb Fl4SpecA64.getReplyTcb
  exact mrel_liftM (fun rH rL hr => by subst hr; rfl) (getReply_equiv ptr)

theorem getIrqState_equiv (irq : BitVec 9) :
    MRel SR (FunRel embIrqState)
      (KHeap_A.get_irq_state irq) (Fl4SpecA64.getIrqState (embIrq irq)) := by
  unfold KHeap_A.get_irq_state Fl4SpecA64.getIrqState
  exact mrel_gets fun sH sL hs => hs.interruptStates_eq irq

theorem setIrqState_equiv (st : Structures_A.irq_state) (irq : BitVec 9) :
    MRel SR Eq
      (KHeap_A.set_irq_state st irq) (Fl4SpecA64.setIrqState (embIrqState st) (embIrq irq)) := by
  unfold KHeap_A.set_irq_state Fl4SpecA64.setIrqState
  refine mrel_kbind (mrel_modify fun sH sL hs => ?_) ?_
  · refine { hs with interruptStates_eq := fun i => ?_ }
    by_cases hi : i = irq
    · subst hi; simp [Structures_A.abstract_state.interrupt_states_update, Function.update, holFunUpd_eq]
    · have hi' : embIrq i ≠ embIrq irq := fun h => hi (embIrq_injective h)
      simp [Structures_A.abstract_state.interrupt_states_update, Function.update, holFunUpd_eq, hi, hi', hs.interruptStates_eq i]
  · have hdec : holEq st Structures_A.irq_state.IRQInactive =
        decide (embIrqState st = IrqState.irqInactive) := by
      cases st <;> simp [embIrqState, holEq]
    rw [hdec]
    exact mrel_doMachineOp (maskInterrupt_equiv _ irq)

theorem getIrqSlot_equiv (irq : BitVec 9) :
    MRel SR Eq
      (KHeap_A.get_irq_slot irq) (Fl4SpecA64.getIrqSlot (embIrq irq)) := by
  unfold KHeap_A.get_irq_slot Fl4SpecA64.getIrqSlot
  exact mrel_gets fun sH sL hs => by simp [hs.interruptIrqNode_eq irq]

theorem readSchedContext_equiv (ptr : ObjRef) :
    LookupRel SR (FunRel embSchedContext)
      (KHeap_A.read_sched_context ptr) (Fl4SpecA64.readSchedContext ptr) := by
  unfold KHeap_A.read_sched_context Fl4SpecA64.readSchedContext
  refine lookup_bind (readObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  cases koH with
  | SchedContext sc n => exact lookup_oreturn rfl
  | _ => exact lookup_ofail

theorem getSchedContext_equiv (ptr : ObjRef) :
    MRel SR (FunRel embSchedContext)
      (KHeap_A.get_sched_context ptr) (Fl4SpecA64.getSchedContext ptr) := by
  unfold KHeap_A.get_sched_context Fl4SpecA64.getSchedContext
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  cases koH with
  | SchedContext sc n => exact mrel_return rfl
  | _ => exact mrel_fail

theorem readScObjRef_equiv
    {fH : Structures_A.sched_context → Option ObjRef} {fL : SchedContext → Option ObjRef}
    (hf : ∀ sc, fL (embSchedContext sc) = fH sc) (ref : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_obj_ref fH ref) (Fl4SpecA64.readScObjRef fL ref) := by
  unfold KHeap_A.read_sc_obj_ref Fl4SpecA64.readScObjRef holOLiftM Lookup.oliftM
  exact lookup_bind (readSchedContext_equiv ref) fun scH scL hsc => by
    subst hsc; exact lookup_oreturn (hf scH).symm

theorem getScObjRef_equiv
    {fH : Structures_A.sched_context → Option ObjRef} {fL : SchedContext → Option ObjRef}
    (hf : ∀ sc, fL (embSchedContext sc) = fH sc) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_obj_ref fH ref) (Fl4SpecA64.getScObjRef fL ref) := by
  unfold KHeap_A.get_sc_obj_ref Fl4SpecA64.getScObjRef
  exact mrel_bind (getSchedContext_equiv ref) fun scH scL hsc => by
    subst hsc; exact mrel_return (hf scH).symm

theorem setSchedContext_equiv (ptr : ObjRef) (sc : Structures_A.sched_context) (n : Nat) :
    MRel SR Eq
      (KHeap_A.set_sched_context ptr sc n)
      (Fl4SpecA64.setSchedContext ptr (embSchedContext sc) n) :=
  setObject_equiv ptr (.SchedContext sc n)

theorem updateSchedContext_equiv
    {fH : Structures_A.sched_context → Structures_A.sched_context}
    {fL : SchedContext → SchedContext}
    (hf : ∀ sc, fL (embSchedContext sc) = embSchedContext (fH sc)) (ptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sched_context ptr fH) (Fl4SpecA64.updateSchedContext ptr fL) := by
  unfold KHeap_A.update_sched_context Fl4SpecA64.updateSchedContext
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  cases koH with
  | SchedContext sc n =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    rw [hf sc]
    exact setSchedContext_equiv ptr (fH sc) n
  | _ => exact mrel_fail

theorem setScObjRef_equiv {α : Type} [Nonempty α]
    {fH : (α → α) → Structures_A.sched_context → Structures_A.sched_context}
    {fL : (α → α) → SchedContext → SchedContext}
    (hf : ∀ g sc, fL g (embSchedContext sc) = embSchedContext (fH g sc))
    (ref : ObjRef) (new : α) :
    MRel SR Eq
      (KHeap_A.set_sc_obj_ref fH ref new) (Fl4SpecA64.setScObjRef fL ref new) :=
  updateSchedContext_equiv (fun sc => hf (fun _ => new) sc) ref

theorem readScActive_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_active scPtr) (Fl4SpecA64.readScActive scPtr) := by
  unfold KHeap_A.read_sc_active Fl4SpecA64.readScActive
  exact lookup_bind (readSchedContext_equiv scPtr) fun scH scL hsc => by
    subst hsc; exact lookup_oreturn (scActive_eq scH).symm

theorem getScActive_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_active scPtr) (Fl4SpecA64.getScActive scPtr) :=
  mrel_getsThe (readScActive_equiv scPtr)

theorem inReleaseQueue_eq {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (t : ObjRef) :
    Fl4SpecA64.inReleaseQueue t sL = KHeap_A.in_release_queue t sH := by
  unfold Fl4SpecA64.inReleaseQueue KHeap_A.in_release_queue
  rw [hs.releaseQueue_eq]
  apply Bool.eq_iff_iff.mpr
  rw [holMember_eq_true, holListSet_eq]
  change decide (t ∈ sH.release_queue) = true ↔ t ∈ sH.release_queue
  by_cases h : t ∈ sH.release_queue <;> simp [h]

theorem schedulable_eq {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (t : ObjRef) :
    Fl4SpecA64.schedulable t sL = KHeap_A.schedulable t sH := by
  unfold Fl4SpecA64.schedulable KHeap_A.schedulable
  have h1 : Fl4Spec.optPred (fun st => Fl4SpecA64.runnable st = true)
      (Fl4Spec.optMapSome (Fl4SpecA64.tcbsOf sL) Tcb.tcbState) t ↔
      holOptPred Structures_A.runnable
        (holOptMap (KHeap_A.tcbs_of_kh sH.kheap) (fun tcb => some tcb.tcb_state)) t = true := by
    have htc := tcbsOf_eq hs t
    unfold KHeap_A.tcbs_of at htc
    unfold Fl4Spec.optPred holOptPred Fl4Spec.optMapSome Fl4Spec.optMap holOptMap
    rw [htc]
    cases KHeap_A.tcbs_of_kh sH.kheap t with
    | none => simp
    | some tcb => simp [embTcb, runnable_eq]
  have h2 : Fl4Spec.optPred (fun sc => Fl4SpecA64.scActive sc = true)
      (Fl4Spec.optMap (Fl4Spec.optMap (Fl4SpecA64.tcbsOf sL) Tcb.tcbSchedContext)
        (Fl4SpecA64.scsOf sL)) t ↔
      holOptPred (fun sc => KHeap_A.active_sc sc.sc_refill_max)
        (holOptMap (holOptMap (KHeap_A.tcbs_of_kh sH.kheap) Structures_A.tcb_ext.tcb_sched_context)
          (KHeap_A.scs_of_kh sH.kheap)) t = true := by
    have htc := tcbsOf_eq hs t
    unfold KHeap_A.tcbs_of at htc
    unfold Fl4Spec.optPred holOptPred Fl4Spec.optMap holOptMap
    rw [htc]
    cases KHeap_A.tcbs_of_kh sH.kheap t with
    | none => simp
    | some tcb =>
      simp only [Option.map_some, embTcb]
      cases hscref : tcb.tcb_sched_context with
      | none => simp
      | some scPtr =>
        have hsc := scsOf_eq hs scPtr
        unfold KHeap_A.scs_of at hsc
        simp only [hsc]
        cases KHeap_A.scs_of_kh sH.kheap scPtr with
        | none => simp
        | some sc => simp [scActive_eq, KHeap_A.sc_active]
  have h3 : t ∉ sL.releaseQueue ↔
      holNot (holMember t (holListSet sH.release_queue)) = true := by
    rw [hs.releaseQueue_eq]
    simp [holNot_eq_true, ne_eq, holMember_eq_true, holListSet_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, holConj_eq_true, h1, h2, h3]

theorem ctSchedulable_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) :
    Fl4SpecA64.ctSchedulable sL = KHeap_A.ct_schedulable sH := by
  unfold Fl4SpecA64.ctSchedulable KHeap_A.ct_schedulable
  rw [hs.curThread_eq]
  exact schedulable_eq hs sH.cur_thread

theorem getRefills_equiv (scPtr : ObjRef) :
    MRel SR (ListRel (FunRel embRefill))
      (KHeap_A.get_refills scPtr) (Fl4SpecA64.getRefills scPtr) := by
  unfold KHeap_A.get_refills Fl4SpecA64.getRefills
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  exact mrel_return ((listRel_funRel embRefill _ _).mpr rfl)

theorem readRefillHead_equiv (scPtr : ObjRef) :
    LookupRel SR (FunRel embRefill)
      (KHeap_A.read_refill_head scPtr) (Fl4SpecA64.readRefillHead scPtr) := by
  unfold KHeap_A.read_refill_head Fl4SpecA64.readRefillHead
  refine lookup_bind (readSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  by_cases hne : scH.sc_refills = []
  · intro _ _ _; simp [hne, embSchedContext, holOBind, Bind.bind, ReaderT.bind, Option.bind,
      holOAssert, Lookup.oassert, holOFail, Lookup.ofail, holNot, holEq, OptRel]
  · have hneL : (embSchedContext scH).scRefills ≠ [] := by
      simp [embSchedContext, hne]
    have hnot : holNot (holEq scH.sc_refills []) = true := by
      simp [holNot_eq_true, ne_eq, holEq_eq_true, hne]
    intro _ _ _
    simp [hneL, hnot, holOBind, Bind.bind, ReaderT.bind, Option.bind, holOAssert, Lookup.oassert,
      holOReturn, Lookup.oreturn, OptRel, FunRel, refillHd_eq scH hne, KHeap_A.refill_hd]

theorem getRefillHead_equiv (scPtr : ObjRef) :
    MRel SR (FunRel embRefill)
      (KHeap_A.get_refill_head scPtr) (Fl4SpecA64.getRefillHead scPtr) :=
  mrel_getsThe (readRefillHead_equiv scPtr)

theorem readRefillTail_equiv (scPtr : ObjRef) :
    LookupRel SR (FunRel embRefill)
      (KHeap_A.read_refill_tail scPtr) (Fl4SpecA64.readRefillTail scPtr) := by
  unfold KHeap_A.read_refill_tail Fl4SpecA64.readRefillTail
  refine lookup_bind (readSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  by_cases hne : scH.sc_refills = []
  · intro _ _ _; simp [hne, embSchedContext, holOBind, Bind.bind, ReaderT.bind, Option.bind,
      holOAssert, Lookup.oassert, holOFail, Lookup.ofail, holNot, holEq, OptRel]
  · have hneL : (embSchedContext scH).scRefills ≠ [] := by
      simp [embSchedContext, hne]
    have hnot : holNot (holEq scH.sc_refills []) = true := by
      simp [holNot_eq_true, ne_eq, holEq_eq_true, hne]
    intro _ _ _
    simp [hneL, hnot, holOBind, Bind.bind, ReaderT.bind, Option.bind, holOAssert, Lookup.oassert,
      holOReturn, Lookup.oreturn, OptRel, FunRel, refillTl_eq scH hne, KHeap_A.refill_tl]

theorem getRefillTail_equiv (scPtr : ObjRef) :
    MRel SR (FunRel embRefill)
      (KHeap_A.get_refill_tail scPtr) (Fl4SpecA64.getRefillTail scPtr) :=
  mrel_getsThe (readRefillTail_equiv scPtr)

theorem readScRefillCapacity_equiv (scPtr : ObjRef) (usage : Ticks) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_capacity scPtr usage)
      (Fl4SpecA64.readScRefillCapacity scPtr usage) := by
  unfold KHeap_A.read_sc_refill_capacity Fl4SpecA64.readScRefillCapacity
  exact lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => by
    subst hr; exact lookup_oreturn (refillCapacity_eq usage rH).symm

theorem getScRefillCapacity_equiv (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_capacity scPtr usage)
      (Fl4SpecA64.getScRefillCapacity scPtr usage) :=
  mrel_getsThe (readScRefillCapacity_equiv scPtr usage)

theorem readScRefillSufficient_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_sufficient scPtr usage)
      (Fl4SpecA64.readScRefillSufficient scPtr usage) := by
  unfold KHeap_A.read_sc_refill_sufficient Fl4SpecA64.readScRefillSufficient
  exact lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => by
    subst hr; exact lookup_oreturn (refillSufficient_eq hop usage rH).symm

theorem getScRefillSufficient_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_sufficient scPtr usage)
      (Fl4SpecA64.getScRefillSufficient scPtr usage) :=
  mrel_getsThe (readScRefillSufficient_equiv hop scPtr usage)

theorem readScRefillReady_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_ready scPtr) (Fl4SpecA64.readScRefillReady scPtr) := by
  unfold KHeap_A.read_sc_refill_ready Fl4SpecA64.readScRefillReady
  refine lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => ?_
  subst hr
  refine lookup_bind (Ra := Eq) (fun sH sL hs => by simp [holAsks, Lookup.asks, OptRel, hs.curTime_eq]) ?_
  intro ctH ctL hct
  subst hct
  exact lookup_oreturn (refillReady'_eq 0 ctH rH).symm

theorem getScRefillReady_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_ready scPtr) (Fl4SpecA64.getScRefillReady scPtr) :=
  mrel_getsThe (readScRefillReady_equiv scPtr)

theorem readScReleased_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_released scPtr) (Fl4SpecA64.readScReleased scPtr) := by
  unfold KHeap_A.read_sc_released Fl4SpecA64.readScReleased
  refine lookup_bind (readScActive_equiv scPtr) fun aH aL ha => ?_
  subst ha
  cases aH with
  | true => exact readScRefillReady_equiv scPtr
  | false => exact lookup_oreturn rfl

theorem getScReleased_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_released scPtr) (Fl4SpecA64.getScReleased scPtr) :=
  mrel_getsThe (readScReleased_equiv scPtr)

theorem getTcbQueue_equiv (d : Domain) (prio : Priority) :
    MRel SR Eq
      (KHeap_A.get_tcb_queue d prio) (Fl4SpecA64.getTcbQueue d prio) := by
  unfold KHeap_A.get_tcb_queue Fl4SpecA64.getTcbQueue
  exact mrel_bind (mrel_gets fun _ _ hs => hs.readyQueues_eq.symm) fun qH qL hq => by
    subst hq; exact mrel_return rfl

theorem setTcbQueue_equiv (d : Domain) (prio : Priority) (q : ReadyQueue) :
    MRel SR Eq
      (KHeap_A.set_tcb_queue d prio q) (Fl4SpecA64.setTcbQueue d prio q) := by
  unfold KHeap_A.set_tcb_queue Fl4SpecA64.setTcbQueue
  refine mrel_modify fun sH sL hs => { hs with readyQueues_eq := ?_ }
  funext d' p
  show (if d' = d ∧ p = prio then q else sL.readyQueues d' p) =
    holIf (holConj (holEq d' d) (holEq p prio)) q (sH.ready_queues d' p)
  rw [holIf_eq]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; apply h2; simp [holConj_eq_true, holEq_eq_true, h1.1, h1.2]
  · exfalso; apply h1; simp [holConj_eq_true, holEq_eq_true] at h3; exact h3
  · exact congrFun (congrFun hs.readyQueues_eq d') p

theorem tcbSchedAction_equiv
    {actH actL : ObjRef → List ObjRef → List ObjRef}
    (hact : ∀ t q, actL t q = actH t q) (thread : ObjRef) :
    MRel SR Eq
      (KHeap_A.tcb_sched_action actH thread) (Fl4SpecA64.tcbSchedAction actL thread) := by
  unfold KHeap_A.tcb_sched_action Fl4SpecA64.tcbSchedAction
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun dH dL hd => ?_
  subst hd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun pH pL hp => ?_
  subst hp
  refine mrel_bind (getTcbQueue_equiv dH pH) fun qH qL hq => ?_
  subst hq
  refine mrel_bind (mrel_return (hact thread qH).symm) fun qH' qL' hq' => ?_
  subst hq'
  exact setTcbQueue_equiv dH pH qH'

theorem isBlocked_equiv (thread : ObjRef) :
    MRel SR Eq
      (KHeap_A.is_blocked thread) (Fl4SpecA64.isBlocked thread) := by
  unfold KHeap_A.is_blocked Fl4SpecA64.isBlocked
  exact mrel_liftM (fun tsH tsL hts => by subst hts; exact (ipcQueuedThreadState_eq tsH).symm)
    (getThreadState_equiv thread)

theorem setReleaseQueue_equiv (q : List ObjRef) :
    MRel SR Eq
      (KHeap_A.set_release_queue q) (Fl4SpecA64.setReleaseQueue q) := by
  unfold KHeap_A.set_release_queue Fl4SpecA64.setReleaseQueue
  exact mrel_modify fun _ _ hs => { hs with releaseQueue_eq := rfl }

theorem tcbReleaseRemove_equiv (tcbPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.tcb_release_remove tcbPtr) (Fl4SpecA64.tcbReleaseRemove tcbPtr) := by
  unfold KHeap_A.tcb_release_remove Fl4SpecA64.tcbReleaseRemove
  refine mrel_bind (mrel_gets fun _ _ hs => hs.releaseQueue_eq.symm) fun qsH qsL hqs => ?_
  subst hqs
  have hcond : holConj (holNot (holEq qsH [])) (holEq (holHd qsH) tcbPtr) = true ↔
      (qsH ≠ [] ∧ the qsH.head? = tcbPtr) := by
    cases qsH with
    | nil => simp [holConj_eq_true, holNot_eq_true, holEq_eq_true]
    | cons x xs => simp [holConj_eq_true, holNot_eq_true, holEq_eq_true, holHd, the]
  refine mrel_kbind (mrel_when hcond fun _ =>
    mrel_modify fun _ _ hs => { hs with reprogramTimer_eq := rfl }) ?_
  refine mrel_bind (mrel_return (tcbSchedDequeue_eq tcbPtr qsH).symm) fun q'H q'L hq' => ?_
  subst hq'
  exact setReleaseQueue_equiv q'H

theorem setSchedulerAction_equiv (act : Structures_A.scheduler_action) :
    MRel SR Eq
      (KHeap_A.set_scheduler_action act)
      (Fl4SpecA64.setSchedulerAction (embSchedulerAction act)) := by
  unfold KHeap_A.set_scheduler_action Fl4SpecA64.setSchedulerAction
  exact mrel_modify fun _ _ hs => { hs with schedulerAction_eq := rfl }

theorem threadSetPriority_equiv (tptr : ObjRef) (prio : Priority) :
    MRel SR Eq
      (KHeap_A.thread_set_priority tptr prio) (Fl4SpecA64.threadSetPriority tptr prio) :=
  threadSet_equiv (fun _ => rfl) tptr

theorem threadSetDomain_equiv (tptr : ObjRef) (d : Domain) :
    MRel SR Eq
      (KHeap_A.thread_set_domain tptr d) (Fl4SpecA64.threadSetDomain tptr d) :=
  threadSet_equiv (fun _ => rfl) tptr

theorem rescheduleRequired_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      KHeap_A.reschedule_required Fl4SpecA64.rescheduleRequired := by
  unfold KHeap_A.reschedule_required Fl4SpecA64.rescheduleRequired
  refine mrel_bind (mrel_gets (Ra := FunRel embSchedulerAction) fun _ _ hs => hs.schedulerAction_eq) fun aH aL ha => ?_
  subst ha
  cases aH with
  | switch_thread t =>
    dsimp only [Structures_A.case_scheduler_action, embSchedulerAction]
    rw [holBind_assoc]
    refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs t).symm) fun scH scL hsc => ?_
    subst hsc
    refine mrel_kbind (Ra := Eq) ?_
      (setSchedulerAction_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) .choose_new_thread)
    refine mrel_when Iff.rfl fun _ => ?_
    refine mrel_bind (threadGet_equiv (fun _ => rfl) t) fun oH oL ho => ?_
    subst ho
    refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases oH <;> simp [OptRel])) fun pH pL hp => ?_
    subst hp
    refine mrel_bind (getScRefillSufficient_equiv hop pH 0) fun sfH sfL hsf => ?_
    subst hsf
    refine mrel_bind (getScRefillReady_equiv pH) fun rdH rdL hrd => ?_
    subst hrd
    refine mrel_kbind (mrel_assert (by simp [holConj_eq_true])) ?_
    exact tcbSchedAction_equiv tcbSchedEnqueue_eq t
  | resume_cur_thread =>
    dsimp only [Structures_A.case_scheduler_action, embSchedulerAction]
    rw [holBind_return_left, holKBind_eq]
    exact setSchedulerAction_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) .choose_new_thread
  | choose_new_thread =>
    dsimp only [Structures_A.case_scheduler_action, embSchedulerAction]
    rw [holBind_return_left, holKBind_eq]
    exact setSchedulerAction_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) .choose_new_thread

theorem possibleSwitchTo_equiv (hop : OpaqueRel RestRel) (target : ObjRef) :
    MRel SR Eq
      (KHeap_A.possible_switch_to target) (Fl4SpecA64.possibleSwitchTo target) := by
  unfold KHeap_A.possible_switch_to Fl4SpecA64.possibleSwitchTo
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) target) fun oH oL ho => ?_
  subst ho
  refine mrel_bind (mrel_gets fun _ _ hs => (inReleaseQueue_eq hs target).symm) fun iH iL hi => ?_
  subst hi
  refine mrel_when (by simp [holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true]) fun _ => ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curDomain_eq.symm) fun cdH cdL hcd => ?_
  subst hcd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) target) fun tdH tdL htd => ?_
  subst htd
  refine mrel_bind (mrel_gets (Ra := FunRel embSchedulerAction) fun _ _ hs => hs.schedulerAction_eq) fun aH aL ha => ?_
  subst ha
  split_ifs with hdom hact
  · have hT : holNot (holEq tdH cdH) = true := by
      rw [holNot_eq_true]
      intro h1; exact hdom ((holEq_eq_true tdH cdH).mp h1)
    rw [hT, holIf_true]
    exact tcbSchedAction_equiv tcbSchedEnqueue_eq target
  · have hdom' : tdH = cdH := not_not.mp hdom
    have hF : holNot (holEq tdH cdH) = false := by simp [holNot, holEq, hdom']
    have hAT : holNot (holEq aH Structures_A.scheduler_action.resume_cur_thread) = true := by
      simp only [holNot_eq_true, ne_eq, holEq_eq_true]
      intro heq; apply hact; rw [heq]; rfl
    rw [hF, holIf_false, hAT, holIf_true]
    exact mrel_kbind (rescheduleRequired_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) hop)
      (tcbSchedAction_equiv tcbSchedEnqueue_eq target)
  · have hdom' : tdH = cdH := not_not.mp hdom
    have hF : holNot (holEq tdH cdH) = false := by simp [holNot, holEq, hdom']
    have ha' : aH = .resume_cur_thread := by
      have h1 := not_not.mp hact
      cases aH <;> simp [embSchedulerAction] at h1 ⊢
    have hAF : holNot (holEq aH Structures_A.scheduler_action.resume_cur_thread) = false := by
      simp [holNot, holEq, ha']
    rw [hF, holIf_false, hAF, holIf_false]
    exact setSchedulerAction_equiv (.switch_thread target)

theorem scheduleTcb_equiv (hop : OpaqueRel RestRel) (tcbPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.schedule_tcb tcbPtr) (Fl4SpecA64.scheduleTcb tcbPtr) := by
  unfold KHeap_A.schedule_tcb Fl4SpecA64.scheduleTcb
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
  subst hc
  refine mrel_bind (mrel_gets (Ra := FunRel embSchedulerAction) fun _ _ hs => hs.schedulerAction_eq) fun aH aL ha => ?_
  subst ha
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tcbPtr).symm) fun sH sL hs => ?_
  subst hs
  have haeq : aH = .resume_cur_thread ↔ embSchedulerAction aH = .resumeCurThread := by
    cases aH <;> simp [embSchedulerAction]
  refine mrel_when (by simp [holConj_eq_true, holEq_eq_true, holNot_eq_true, haeq]) fun _ => ?_
  exact rescheduleRequired_equiv hop

theorem setThreadStateAct_equiv (tcbPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.set_thread_state_act tcbPtr) (Fl4SpecA64.setThreadStateAct tcbPtr) := by
  unfold KHeap_A.set_thread_state_act Fl4SpecA64.setThreadStateAct
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun cH cL hc => ?_
  subst hc
  refine mrel_bind (mrel_gets (Ra := FunRel embSchedulerAction) fun _ _ hs => hs.schedulerAction_eq) fun aH aL ha => ?_
  subst ha
  refine mrel_bind (mrel_gets fun _ _ hs => (schedulable_eq hs tcbPtr).symm) fun sH sL hs => ?_
  subst hs
  have haeq : aH = .resume_cur_thread ↔ embSchedulerAction aH = .resumeCurThread := by
    cases aH <;> simp [embSchedulerAction]
  refine mrel_when (by simp [holConj_eq_true, holEq_eq_true, holNot_eq_true, haeq]) fun _ => ?_
  exact setSchedulerAction_equiv .choose_new_thread

theorem setThreadState_equiv (ref : ObjRef) (ts : Structures_A.thread_state) :
    MRel SR Eq
      (KHeap_A.set_thread_state ref ts) (Fl4SpecA64.setThreadState ref (embThreadState ts)) := by
  unfold KHeap_A.set_thread_state Fl4SpecA64.setThreadState
  exact mrel_kbind (threadSet_equiv (fun _ => rfl) ref) (setThreadStateAct_equiv ref)

theorem setMcpriority_equiv (ref : ObjRef) (mcp : Priority) :
    MRel SR Eq
      (KHeap_A.set_mcpriority ref mcp) (Fl4SpecA64.setMcpriority ref mcp) :=
  threadSet_equiv (fun _ => rfl) ref

theorem getSkObjRef_equiv {αH αL : Type} [Nonempty αH] [Nonempty αL]
    {e : αH → αL}
    (he_inj : Function.Injective e)
    {CH : αH → Structures_A.kernel_object} {CL : αL → KernelObject}
    (hC_inj : Function.Injective CH)
    (hC : ∀ a, CL (e a) = embKernelObject (CH a))
    (hsurj : ∀ ko aL, CL aL = embKernelObject ko → ∃ aH, aL = e aH ∧ CH aH = ko)
    {fH : αH → Option ObjRef} {fL : αL → Option ObjRef}
    (hf : ∀ a, fL (e a) = fH a) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sk_obj_ref CH fH ref) (Fl4SpecA64.getSkObjRef CL fL ref) := by
  unfold KHeap_A.get_sk_obj_ref Fl4SpecA64.getSkObjRef
  exact mrel_bind (getSimpleKo_equiv he_inj hC_inj hC hsurj ref) fun aH aL ha => by
    subst ha; exact mrel_return (hf aH).symm

theorem updateSkObjRef_equiv {αH αL : Type} [Nonempty αH] [Nonempty αL]
    {e : αH → αL}
    (he_inj : Function.Injective e)
    {CH : αH → Structures_A.kernel_object} {CL : αL → KernelObject}
    (hC_inj : Function.Injective CH)
    (hC : ∀ a, CL (e a) = embKernelObject (CH a))
    (hsurj : ∀ ko aL, CL aL = embKernelObject ko → ∃ aH, aL = e aH ∧ CH aH = ko)
    {fH : (Option ObjRef → Option ObjRef) → αH → αH}
    {fL : (Option ObjRef → Option ObjRef) → αL → αL}
    (hf : ∀ g a, fL g (e a) = e (fH g a)) (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sk_obj_ref CH fH ref new) (Fl4SpecA64.updateSkObjRef CL fL ref new) := by
  unfold KHeap_A.update_sk_obj_ref Fl4SpecA64.updateSkObjRef
  refine mrel_bind (getSimpleKo_equiv he_inj hC_inj hC hsurj ref) fun aH aL ha => ?_
  subst ha
  rw [hf (fun _ => new) aH]
  exact setSimpleKo_equiv he_inj hC_inj hC hsurj ref (fH (fun _ => new) aH)

theorem getNtfnObjRef_equiv
    {fH : Structures_A.notification → Option ObjRef} {fL : Notification → Option ObjRef}
    (hf : ∀ n, fL (embNotification n) = fH n) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sk_obj_ref .Notification fH ref) (Fl4SpecA64.getNtfnObjRef fL ref) :=
  getSkObjRef_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref

theorem setNtfnObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.notification → Structures_A.notification}
    {fL : (Option ObjRef → Option ObjRef) → Notification → Notification}
    (hf : ∀ g n, fL g (embNotification n) = embNotification (fH g n))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sk_obj_ref .Notification fH ref new)
      (Fl4SpecA64.setNtfnObjRef fL ref new) :=
  updateSkObjRef_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref new

theorem getReplyObjRef_equiv
    {fH : Structures_A.reply → Option ObjRef} {fL : Reply → Option ObjRef}
    (hf : ∀ r, fL (embReply r) = fH r) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sk_obj_ref .Reply fH ref) (Fl4SpecA64.getReplyObjRef fL ref) :=
  getSkObjRef_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref

theorem setReplyObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.reply → Structures_A.reply}
    {fL : (Option ObjRef → Option ObjRef) → Reply → Reply}
    (hf : ∀ g r, fL g (embReply r) = embReply (fH g r))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sk_obj_ref .Reply fH ref new)
      (Fl4SpecA64.setReplyObjRef fL ref new) :=
  updateSkObjRef_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref new

theorem isIrqActive_equiv (irq : BitVec 9) :
    MRel SR Eq
      (KHeap_A.is_irq_active irq) (Fl4SpecA64.isIrqActive (embIrq irq)) := by
  unfold KHeap_A.is_irq_active Fl4SpecA64.isIrqActive
  refine mrel_liftM (fun sH sL hs => ?_) (getIrqState_equiv irq)
  subst hs
  cases sH <;> simp [embIrqState, holNot, holEq]

theorem setFlags_equiv (ref : ObjRef) (flags : Set Structs_B.tcb_flag) :
    MRel SR Eq
      (KHeap_A.set_flags ref flags) (Fl4SpecA64.setFlags ref (embTcbFlags flags)) :=
  threadSet_equiv (fun _ => rfl) ref

theorem asUser_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : HolNonDet MachineOps.user_context αH} {fL : UserMonad αL}
    (hf : MRel (FunRel embUserContext) Ra fH fL) (tptr : ObjRef) :
    MRel SR Ra
      (KHeap_A.as_user tptr fH) (Fl4SpecA64.asUser tptr fL) := by
  unfold KHeap_A.as_user Fl4SpecA64.asUser
  refine mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_return (Ra := FunRel embUserContext)
    (by simp [FunRel, embTcb, archTcbContextGet_eq])) fun ucH ucL huc => ?_
  obtain ⟨hfail, h1, h2⟩ := hf ucH ucL huc
  refine mrel_bind (mrel_selectF (Ra := ProdRel Ra (FunRel embUserContext)) hfail ⟨?_, ?_⟩) ?_
  · rintro ⟨aH, ucH'⟩ hmH; obtain ⟨aL, ucL', hmL, ha, huc'⟩ := h1 aH ucH' hmH
    exact ⟨(aL, ucL'), hmL, ha, huc'⟩
  · rintro ⟨aL, ucL'⟩ hmL; obtain ⟨aH, ucH', hmH, ha, huc'⟩ := h2 aL ucL' hmL
    exact ⟨(aH, ucH'), hmH, ha, huc'⟩
  · rintro ⟨aH, ucH'⟩ ⟨aL, ucL'⟩ ⟨ha, huc'⟩
    subst huc'
    simp only [holCaseProd_eq]
    refine mrel_bind (mrel_return (Ra := FunRel embTcb) (by
      simp [FunRel, embTcb, Structures_A.tcb.tcb_arch_update, archTcbContextSet_eq]))
      fun ntH ntL hnt => ?_
    subst hnt
    exact mrel_kbind (setObject_equiv tptr (.TCB ntH)) (mrel_return ha)

theorem throwOnFalse_equiv {εH εL : Type} [Nonempty εH] {Re : εH → εL → Prop}
    {eH : εH} {eL : εL} (he : Re eH eL)
    {fH : HolNonDet (Structures_A.state ZH) Bool} {fL : SMonad ZL Bool}
    (hf : MRel SR Eq fH fL) :
    MRelE SR Re Eq
      (KHeap_A.throw_on_false eH fH) (Fl4SpecA64.throwOnFalse eL fL) := by
  unfold KHeap_A.throw_on_false Fl4SpecA64.throwOnFalse
  exact mrele_bindE (mrele_liftE hf) fun vH vL hv => by
    subst hv; exact mrele_unlessE Iff.rfl fun _ => mrele_throwError he

theorem isCurDomainExpired_eq (hcfg : ConfigRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) :
    Fl4SpecA64.isCurDomainExpired sL = KHeap_A.is_cur_domain_expired sH := by
  unfold Fl4SpecA64.isCurDomainExpired KHeap_A.is_cur_domain_expired
  rw [hcfg.numDomains_eq, hs.domainTime_eq]
  apply Bool.eq_iff_iff.mpr
  simp [holConj_eq_true, holLt_eq_true, holEq_eq_true, HolOrd.ltVal, HolOne.oneVal, HolZero.zeroVal]

theorem updateTimeStamp_equiv (hcfg : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      KHeap_A.update_time_stamp Fl4SpecA64.updateTimeStamp := by
  unfold KHeap_A.update_time_stamp Fl4SpecA64.updateTimeStamp
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curTime_eq.symm) fun ptH ptL hpt => ?_
  subst hpt
  refine mrel_bind (mrel_doMachineOp (getCurrentTime_equiv hop)) fun ctH ctL hct => ?_
  subst hct
  refine mrel_bind (mrel_return (aH := ctH - ptH) rfl) fun cH cL hc => ?_
  subst hc
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with curTime_eq := rfl }) ?_
  refine mrel_kbind (mrel_modify fun _ _ hs =>
    { hs with consumedTime_eq := (by
        simp [Structures_A.abstract_state.consumed_time_update, hs.consumedTime_eq, HolAdd.addVal]) }) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.domainTime_eq.symm) fun dtH dtL hdt => ?_
  subst hdt
  refine mrel_when (by simp [hcfg.numDomains_eq, holLt_eq_true, HolOrd.ltVal, HolOne.oneVal]) fun _ => ?_
  refine mrel_if (by simp [holLe_eq_true, HolOrd.leVal, HolAdd.addVal, MIN_BUDGET_eq hop])
    (fun _ => mrel_modify fun _ _ hs => { hs with domainTime_eq := rfl })
    (fun _ => mrel_modify fun _ _ hs => { hs with domainTime_eq := rfl })

theorem preemptionPoint_equiv (hcfg : ConfigRel) (hop : OpaqueRel RestRel) :
    MRelE SR Eq Eq
      KHeap_A.preemption_point Fl4SpecA64.preemptionPoint := by
  unfold KHeap_A.preemption_point Fl4SpecA64.preemptionPoint
  refine mrele_kbindE (mrele_liftE (doExtendedOp_equiv updateWorkUnits_equiv)) ?_
  refine orChoiceE_equiv workUnitsLimitReached_equiv ?_ (mrele_returnOk rfl)
  refine mrele_kbindE (mrele_liftE (doExtendedOp_equiv resetWorkUnits_equiv)) ?_
  refine mrele_kbindE (mrele_liftE (updateTimeStamp_equiv hcfg hop)) ?_
  refine mrele_bindE (mrele_liftE (mrel_doMachineOp (getActiveIRQ_equiv hop true)))
    fun oH oL ho => ?_
  refine mrele_bindE (mrele_liftE (mrel_gets fun _ _ hs => (isCurDomainExpired_eq hcfg hs).symm))
    fun expH expL hexp => ?_
  subst hexp
  refine mrele_bindE (mrele_liftE (mrel_gets fun _ _ hs => hs.curSc_eq.symm))
    fun scH scL hsc => ?_
  subst hsc
  refine mrele_bindE (mrele_liftE (mrel_gets fun _ _ hs => hs.consumedTime_eq.symm))
    fun cH cL hc => ?_
  subst hc
  refine mrele_bindE (mrele_liftE (getScActive_equiv scH)) fun actH actL hact => ?_
  subst hact
  refine mrele_bindE (mrele_liftE (mrel_gets (Ra := Eq) fun sH sL hs => ?_)) fun sfH sfL hsf => ?_
  · have h := readScRefillSufficient_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) hop scH cH sH sL hs
    cases h1 : KHeap_A.read_sc_refill_sufficient scH cH sH <;>
      cases h2 : Fl4SpecA64.readScRefillSufficient scH cH sL <;>
      simp [h1, h2, OptRel] at h ⊢
    exact h
  subst hsf
  have hirq : holNot (holEq oH none) = true ↔ oL ≠ none := by
    rw [optRel_funRel] at ho; rw [ho]
    cases oH <;> simp [holNot, holEq]
  refine mrele_whenE (by simp [holDisj_eq_true, holNot_eq_true, holConj_eq_true, holEq_eq_true,
      hirq]) fun _ => mrele_throwError rfl

end KHeapMonad

/-! ## ArchVSpaceAcc_A: Encodings, Accessors & Helpers -/

theorem asidHighBitsOf_eq (asid : Asid) :
    Fl4SpecA64.asidHighBitsOf asid = ArchVSpaceAcc_A.asid_high_bits_of asid := by
  unfold Fl4SpecA64.asidHighBitsOf ArchVSpaceAcc_A.asid_high_bits_of
  rw [asidLowBits_eq]; rfl

theorem asidLowBitsOf_eq (asid : Asid) :
    Fl4SpecA64.asidLowBitsOf asid = ArchVSpaceAcc_A.asid_low_bits_of asid := rfl

theorem tableBase_eq (ptT : MachineTypes.pt_type) (p : ObjRef) :
    Fl4SpecA64.tableBase (embPtType ptT) p = ArchVSpaceAcc_A.table_base ptT p := by
  unfold Fl4SpecA64.tableBase ArchVSpaceAcc_A.table_base
  rw [ptBits_eq, mask_eq]; rfl

theorem tableIndex_eq (ptT : MachineTypes.pt_type) (p : ObjRef) :
    Fl4SpecA64.tableIndex (embPtType ptT) p = ArchVSpaceAcc_A.table_index ptT p := by
  unfold Fl4SpecA64.tableIndex ArchVSpaceAcc_A.table_index
  rw [ptBits_eq, pteBits_eq, mask_eq]; rfl

theorem ptApply_eq (pt : Arch_Structs_A.pt) (idx : Word) :
    Fl4SpecA64.ptApply (embPT pt) idx = embPTE (ArchVSpaceAcc_A.pt_apply pt idx) := by
  cases pt <;> rfl

theorem ptUpd_eq (pt : Arch_Structs_A.pt) (idx : Word) (pte : Arch_Structs_A.pte) :
    Fl4SpecA64.ptUpd (embPT pt) idx (embPTE pte) =
      embPT (ArchVSpaceAcc_A.pt_upd pt idx pte) := by
  have huc1 : BitVec.setWidth Fl4SpecA64.vsIndexBits idx = holUcast (w := 9) idx := rfl
  have huc2 : BitVec.setWidth Fl4SpecA64.ptIndexLen idx = holUcast (w := 9) idx := rfl
  cases pt with
  | VSRootPT vs =>
    simp only [Fl4SpecA64.ptUpd, ArchVSpaceAcc_A.pt_upd, Arch_Structs_A.case_pt, embPT,
      Fl4SpecA64.ucast, huc1]
    congr 1; funext k
    unfold holFunUpd Function.update
    split_ifs <;> first | (subst ‹k = _›; rfl) | contradiction | rfl
  | NormalPT npt =>
    simp only [Fl4SpecA64.ptUpd, ArchVSpaceAcc_A.pt_upd, Arch_Structs_A.case_pt, embPT,
      Fl4SpecA64.ucast, huc2]
    congr 1; funext k
    unfold holFunUpd Function.update
    split_ifs <;> first | (subst ‹k = _›; rfl) | rfl

theorem ptBitsLeft_eq (level : VmLevel) :
    Fl4SpecA64.ptBitsLeft level = ArchVSpaceAcc_A.pt_bits_left level := by
  unfold Fl4SpecA64.ptBitsLeft ArchVSpaceAcc_A.pt_bits_left
  have h1 : Fl4SpecA64.ptTranslationBits .vsRootPtT =
      MachineTypes.ptTranslationBits .VSRootPT_T := ptTranslationBits_eq .VSRootPT_T
  have h2 : Fl4SpecA64.ptTranslationBits .normalPtT =
      MachineTypes.ptTranslationBits .NormalPT_T := ptTranslationBits_eq .NormalPT_T
  rw [asidPoolLevel_eq, maxPtLevel_eq, pageBits_eq, h1, h2]
  split_ifs with h
  · have hT : holEq (α := Fin 5) level Arch_Structs_A.asid_pool_level = true :=
      (holEq_eq_true (α := Fin 5) _ _).mpr h
    rw [hT, holIf_true]; rfl
  · have hF : holEq (α := Fin 5) level Arch_Structs_A.asid_pool_level = false := by
      cases hc : holEq (α := Fin 5) level Arch_Structs_A.asid_pool_level
      · rfl
      · exact absurd ((holEq_eq_true (α := Fin 5) _ _).mp hc) h
    rw [hF, holIf_false]; rfl

theorem ptIndex_eq (level : VmLevel) (vptr : VSpaceRef) :
    Fl4SpecA64.ptIndex level vptr = ArchVSpaceAcc_A.pt_index level vptr := by
  unfold Fl4SpecA64.ptIndex ArchVSpaceAcc_A.pt_index
  have hlt : Fl4SpecA64.ptTranslationBits (Fl4SpecA64.levelType level) =
      MachineTypes.ptTranslationBits (Arch_Structs_A.level_type level) := by
    have h1 := levelType_eq level
    rw [h1]
    exact ptTranslationBits_eq (Arch_Structs_A.level_type level)
  rw [ptBitsLeft_eq, hlt, mask_eq (w := 64)]; rfl

theorem pptrFromPte_eq (pte : Arch_Structs_A.pte) :
    Fl4SpecA64.pptrFromPte (embPTE pte) = ArchVSpaceAcc_A.pptr_from_pte pte := by
  unfold Fl4SpecA64.pptrFromPte ArchVSpaceAcc_A.pptr_from_pte
  rw [ptrFromPAddr_eq]
  congr 1
  cases pte with
  | InvalidPTE =>
    have hf : Arch_Structs_A.pte.is_PageTablePTE .InvalidPTE = false := by
      unfold Arch_Structs_A.pte.is_PageTablePTE
      cases h : holEx (fun x3 => holEq Arch_Structs_A.pte.InvalidPTE (.PageTablePTE x3))
      · rfl
      · rw [holEx_eq_true] at h
        rcases h with ⟨x, hx⟩
        rw [holEq_eq_true] at hx
        cases hx
    simp only [Fl4SpecA64.pteBaseAddr, Arch_Structs_A.pte_base_addr, embPTE, hf, holIf_false,
      Arch_Structs_A.pte.pte_page_addr, Arch_Structs_A.case_pte]
    rfl
  | PagePTE _ _ _ _ => exact pteBaseAddr_eq _ (by simp)
  | PageTablePTE _ => exact pteBaseAddr_eq _ (by simp)

theorem ptSlotOffset_eq (level : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef) :
    Fl4SpecA64.ptSlotOffset level ptPtr vptr = ArchVSpaceAcc_A.pt_slot_offset level ptPtr vptr := by
  unfold Fl4SpecA64.ptSlotOffset ArchVSpaceAcc_A.pt_slot_offset
  rw [ptIndex_eq, pteBits_eq]; rfl

theorem levelPteOf_eq (ptT : MachineTypes.pt_type) (p : ObjRef)
    (ptsH : ObjRef → Option Arch_Structs_A.pt) (ptsL : ObjRef → Option PT)
    (hpts : ∀ q, ptsL q = (ptsH q).map embPT) :
    Fl4SpecA64.levelPteOf (embPtType ptT) p ptsL =
      (ArchVSpaceAcc_A.level_pte_of ptT p ptsH).map embPTE := by
  have hal : Aligned.is_aligned p Arch_Structs_A.pte_bits = true ↔
      Fl4SpecA64.isAligned p Fl4SpecA64.pteBits := by
    rw [pteBits_eq]; exact isAligned_iff p _
  have hrel : LookupRel (fun (h : ObjRef → Option Arch_Structs_A.pt) (l : ObjRef → Option PT) =>
        ∀ q, l q = (h q).map embPT) (FunRel embPTE)
      (ArchVSpaceAcc_A.level_pte_of ptT p) (Fl4SpecA64.levelPteOf (embPtType ptT) p) := by
    unfold ArchVSpaceAcc_A.level_pte_of Fl4SpecA64.levelPteOf
    refine lookup_bind (lookup_oassert' hal) fun _ _ _ => ?_
    refine lookup_bind (Ra := FunRel embPT) (fun h l hl => by
      rw [optRel_funRel]
      unfold Reader_Option_Monad.oapply Fl4SpecA64.oapply
      rw [tableBase_eq ptT p]; exact hl _) fun ptH ptL hpt => ?_
    subst hpt
    have hpt_eq : holEq (Arch_Structs_A.pt_type ptH) ptT = true ↔
        Fl4SpecA64.ptType (embPT ptH) = embPtType ptT := by
      rw [holEq_eq_true, ptType_eq, embPtType_eq_iff]
    refine lookup_bind (lookup_oassert' hpt_eq) fun _ _ _ => ?_
    exact lookup_oreturn (by rw [tableIndex_eq, ArchVSpaceAcc_A.table_index, ptApply_eq])
  exact (optRel_funRel embPTE _ _).mp (hrel ptsH ptsL hpts)

/-! ## ArchVSpaceAcc_A: `pt_walk` Graph-to-Fuel Equivalence -/

/-- Exact HOL-side fuel recursion matching `ArchVSpaceAcc_A.pt_walk_graph`. -/
private def holPtWalkN :
    Nat → Fin 5 → Fin 5 → BitVec 64 → BitVec 64 →
    (MachineTypes.pt_type → BitVec 64 → Option Arch_Structs_A.pte) → Option (Fin 5 × BitVec 64)
  | 0, level, _, pt_ptr, _ => holOReturn (level, pt_ptr)
  | n + 1, level, bot_level, pt_ptr, vptr =>
    holIf (holLt bot_level level)
      (holOBind (Reader_Option_Monad.oapply2 (Arch_Structs_A.level_type level)
          (ArchVSpaceAcc_A.pt_slot_offset level pt_ptr vptr))
        (fun pte => holIf pte.is_PageTablePTE
          (holPtWalkN n (HolSub.subVal level (HolOne.oneVal (α := Fin 5)))
            bot_level (ArchVSpaceAcc_A.pptr_from_pte pte) vptr)
          (holOReturn (level, pt_ptr))))
      (holOReturn (level, pt_ptr))

private theorem fin5_sub_one_val {level bot : Fin 5} (h : holLt bot level = true) :
    level.val > 0 ∧ (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = level.val - 1 := by
  rw [holLt_eq_true] at h
  change bot.val < level.val at h
  rcases level with ⟨v, hv⟩
  dsimp only at h
  have hpos : v > 0 := by omega
  have hsub : (HolSub.subVal (⟨v, hv⟩ : Fin 5) (HolOne.oneVal (α := Fin 5))).val = v - 1 := by
    match v, hv with
    | 0, _ => omega
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  exact ⟨hpos, hsub⟩

theorem pt_walk_graph_iff (x : Fin 5 × Fin 5 × BitVec 64 × BitVec 64)
    (y : (MachineTypes.pt_type → BitVec 64 → Option Arch_Structs_A.pte) → Option (Fin 5 × BitVec 64)) :
    ArchVSpaceAcc_A.pt_walk_graph x y = true ↔
      y = holPtWalkN x.1.val x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  constructor
  · -- Soundness: P x y := decide (y = holPtWalkN x.1.val ...) is F-closed
    intro hgraph
    have hP : (fun a b => decide (b = holPtWalkN a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2)) x y = true := by
      unfold ArchVSpaceAcc_A.pt_walk_graph at hgraph
      rw [holLfp_rel_eq_true] at hgraph
      apply hgraph (fun a b => decide (b = holPtWalkN a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2))
      intro a b hFab
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true] at hFab
      rcases hFab with ⟨sumF, level, bot, pt, vptr, rfl, rfl, hrec⟩
      rw [decide_eq_true_eq]
      by_cases hlt : holLt bot level = true
      · obtain ⟨hpos, hsub⟩ := fin5_sub_one_val hlt
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hk]
        simp only [holPtWalkN, hlt, holIf_true]
        funext s
        unfold holOBind
        cases ho : Reader_Option_Monad.oapply2 (Arch_Structs_A.level_type level)
            (ArchVSpaceAcc_A.pt_slot_offset level pt vptr) s with
        | none => rfl
        | some pte =>
          cases hpt : pte.is_PageTablePTE with
          | false => simp [hpt]
          | true =>
            have hstep := hrec pte s hlt ho hpt
            rw [decide_eq_true_eq] at hstep
            simp only [hpt, holIf_true]
            rw [hstep]
            have hk' : (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = k := by omega
            rw [hk']
      · have hltF : holLt bot level = false := by cases h1 : holLt bot level <;> simp_all
        cases hlv : level.val with
        | zero => simp [holPtWalkN, hltF]
        | succ k => simp [holPtWalkN, hltF]
    simpa [decide_eq_true_eq] using hP
  · -- Completeness: induction on n = x.1.val
    intro hy
    subst hy
    suffices ∀ n (level bot : Fin 5) (pt vptr : BitVec 64), level.val = n →
        ArchVSpaceAcc_A.pt_walk_graph (level, bot, pt, vptr) (holPtWalkN n level bot pt vptr) = true by
      exact this x.1.val x.1 x.2.1 x.2.2.1 x.2.2.2 rfl
    intro n
    induction n with
    | zero =>
      intro level bot pt vptr hlv
      unfold ArchVSpaceAcc_A.pt_walk_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true]
      refine ⟨fun a => holPtWalkN a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2, level, bot, pt, vptr, rfl, ?_, ?_⟩
      · have hltF : holLt bot level = false := by
          cases h1 : holLt bot level
          · rfl
          · exfalso; obtain ⟨hpos, _⟩ := fin5_sub_one_val h1; omega
        simp [holPtWalkN, hltF]
      · intro v s hlt
        exfalso; obtain ⟨hpos, _⟩ := fin5_sub_one_val hlt; omega
    | succ k ih =>
      intro level bot pt vptr hlv
      unfold ArchVSpaceAcc_A.pt_walk_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true]
      refine ⟨fun a => holPtWalkN a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2, level, bot, pt, vptr, rfl, ?_, ?_⟩
      · by_cases hlt : holLt bot level = true
        · obtain ⟨_, hsub⟩ := fin5_sub_one_val hlt
          have hk' : (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = k := by omega
          dsimp only [holPtWalkN]
          rw [hlt, holIf_true, holIf_true]
          congr 1; funext pte
          cases pte.is_PageTablePTE
          · rfl
          · simp only [holIf_true, hk']
        · have hltF : holLt bot level = false := by
            cases h1 : holLt bot level
            · rfl
            · exact absurd h1 hlt
          dsimp only [holPtWalkN]
          rw [hltF, holIf_false, holIf_false]
      · intro v s hlt _ _
        obtain ⟨_, hsub⟩ := fin5_sub_one_val hlt
        have hk' : (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = k := by omega
        have hih := ih (HolSub.subVal level (HolOne.oneVal (α := Fin 5))) bot
          (ArchVSpaceAcc_A.pptr_from_pte v) vptr hk'
        unfold ArchVSpaceAcc_A.pt_walk_graph at hih
        rw [holLfp_rel_eq_true] at hih
        dsimp only
        rw [hk']
        exact hih P hP

theorem pt_walk_eq_holPtWalkN (level bot : Fin 5) (pt vptr : BitVec 64) :
    ArchVSpaceAcc_A.pt_walk level bot pt vptr = holPtWalkN level.val level bot pt vptr := by
  unfold ArchVSpaceAcc_A.pt_walk ArchVSpaceAcc_A.pt_walk_sumC holTheDefault
  have hex1 : ∃! y, ArchVSpaceAcc_A.pt_walk_graph (level, bot, pt, vptr) y = true := by
    refine ⟨holPtWalkN level.val level bot pt vptr, ?_, ?_⟩
    · exact (pt_walk_graph_iff (level, bot, pt, vptr) _).mpr rfl
    · intro y hy; exact (pt_walk_graph_iff (level, bot, pt, vptr) y).mp hy
  split_ifs with h
  · exact (pt_walk_graph_iff (level, bot, pt, vptr) _).mp (Classical.choose_spec h).1
  · exact absurd hex1 h

def PtesOfRel (pH : MachineTypes.pt_type → BitVec 64 → Option Arch_Structs_A.pte)
    (pL : Fl4SpecA64.PtesOf) : Prop :=
  ∀ ptT p, pL (embPtType ptT) p = (pH ptT p).map embPTE

theorem ptWalk_equiv (level bot : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef) :
    LookupRel PtesOfRel Eq
      (ArchVSpaceAcc_A.pt_walk level bot ptPtr vptr)
      (Fl4SpecA64.ptWalk level bot ptPtr vptr) := by
  have heq : ArchVSpaceAcc_A.pt_walk level bot ptPtr vptr =
      holPtWalkN level.val level bot ptPtr vptr :=
    pt_walk_eq_holPtWalkN level bot ptPtr vptr
  rw [heq]
  unfold Fl4SpecA64.ptWalk
  suffices ∀ n (l b : Fin 5) (pt vp : BitVec 64),
      LookupRel PtesOfRel Eq (holPtWalkN n l b pt vp) (Fl4SpecA64.ptWalkN n l b pt vp) from
    this level.val level bot ptPtr vptr
  intro n
  induction n with
  | zero => intro l b pt vp _ _ _; rfl
  | succ k ih =>
    intro l b pt vp
    simp only [holPtWalkN, Fl4SpecA64.ptWalkN]
    split_ifs with hlt
    · have hltH : holLt b l = true := (holLt_eq_true b l).mpr hlt
      rw [hltH, holIf_true]
      refine lookup_bind (Ra := FunRel embPTE) (fun pH pL hp => by
        rw [optRel_funRel]
        unfold Reader_Option_Monad.oapply2 Fl4SpecA64.oapply2
        have hlt1 := levelType_eq l
        have hso1 := ptSlotOffset_eq l pt vp
        rw [hlt1, hso1]
        exact hp (Arch_Structs_A.level_type l) (ArchVSpaceAcc_A.pt_slot_offset l pt vp))
        fun pteH pteL hpte => ?_
      subst hpte
      rw [pte_isPageTablePTE_eq]
      cases hpg : pteH.is_PageTablePTE with
      | false =>
        simp only [holIf_false, Bool.false_eq_true, ↓reduceIte]
        exact lookup_oreturn rfl
      | true =>
        simp only [holIf_true, ↓reduceIte, pptrFromPte_eq]
        exact ih (l - 1) b (ArchVSpaceAcc_A.pptr_from_pte pteH) vp
    · have hltH : holLt b l = false := by
        cases h1 : holLt b l
        · rfl
        · rw [holLt_eq_true] at h1; exact absurd h1 hlt
      rw [hltH, holIf_false]
      exact lookup_oreturn rfl

theorem ptLookupSlotFromLevel_equiv (level bot : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef) :
    LookupRel PtesOfRel Eq
      (ArchVSpaceAcc_A.pt_lookup_slot_from_level level bot ptPtr vptr)
      (Fl4SpecA64.ptLookupSlotFromLevel level bot ptPtr vptr) := by
  unfold ArchVSpaceAcc_A.pt_lookup_slot_from_level Fl4SpecA64.ptLookupSlotFromLevel
  refine lookup_bind (ptWalk_equiv level bot ptPtr vptr) ?_
  rintro ⟨lH, pH⟩ ⟨lL, pL⟩ h
  cases h
  simp only [holCaseProd_eq]
  exact lookup_oreturn (congrArg (lH, ·) (ptSlotOffset_eq lH pH vptr).symm)

theorem ptLookupSlot_equiv (ptPtr : ObjRef) (vptr : VSpaceRef) :
    LookupRel PtesOfRel Eq
      (ArchVSpaceAcc_A.pt_lookup_slot ptPtr vptr)
      (Fl4SpecA64.ptLookupSlot ptPtr vptr) := by
  unfold ArchVSpaceAcc_A.pt_lookup_slot Fl4SpecA64.ptLookupSlot
  rw [maxPtLevel_eq]
  exact ptLookupSlotFromLevel_equiv Arch_Structs_A.max_pt_level 0 ptPtr vptr

/-! ## ArchVSpaceAcc_A: State Accessors & `pt_lookup_from_level` -/

section ArchVSpaceAccMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR'" => StateRel RestRel ser.exstRel

theorem asidTable_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) :
    Fl4SpecA64.asidTable sL = ArchVSpaceAcc_A.asid_table sH := by
  unfold Fl4SpecA64.asidTable ArchVSpaceAcc_A.asid_table
  rw [hs.archState_eq]; rfl

theorem asidMap_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) :
    Fl4SpecA64.asidMap sL = ArchVSpaceAcc_A.asid_map sH := by
  unfold Fl4SpecA64.asidMap ArchVSpaceAcc_A.asid_map
  rw [hs.archState_eq]; rfl

theorem globalPt_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) :
    Fl4SpecA64.globalPt sL = ArchVSpaceAcc_A.global_pt sH := by
  unfold Fl4SpecA64.globalPt ArchVSpaceAcc_A.global_pt
  rw [hs.archState_eq]; rfl

theorem aobjsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) (p : ObjRef) :
    Fl4SpecA64.aobjsOf sL p = (ArchVSpaceAcc_A.aobjs_of sH p).map embArchKobj := by
  unfold Fl4SpecA64.aobjsOf ArchVSpaceAcc_A.aobjs_of Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [aobjOf_eq]

theorem asidPoolsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) (p : ObjRef) :
    Fl4SpecA64.asidPoolsOf sL p = (ArchVSpaceAcc_A.asid_pools_of sH p).map embAsidPool := by
  unfold Fl4SpecA64.asidPoolsOf ArchVSpaceAcc_A.asid_pools_of Fl4Spec.optMap
  rw [aobjsOf_eq hs p]
  unfold ArchVSpaceAcc_A.aobjs_of holOptMap
  cases sH.kheap p with
  | none => rfl
  | some ko =>
    cases ko with
    | ArchObj ao =>
      change Fl4SpecA64.asidPoolOf (embArchKobj ao) = (Arch_Structs_A.asid_pool_of ao).map embAsidPool
      exact asidPoolOf_eq ao
    | _ => rfl

theorem ptsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) (p : ObjRef) :
    Fl4SpecA64.ptsOf sL p = (ArchVSpaceAcc_A.pts_of sH p).map embPT := by
  unfold Fl4SpecA64.ptsOf ArchVSpaceAcc_A.pts_of Fl4Spec.optMap
  rw [aobjsOf_eq hs p]
  unfold ArchVSpaceAcc_A.aobjs_of holOptMap
  cases sH.kheap p with
  | none => rfl
  | some ko =>
    cases ko with
    | ArchObj ao =>
      change Fl4SpecA64.ptOf (embArchKobj ao) = (Arch_Structs_A.pt_of ao).map embPT
      exact ptOf_eq ao
    | _ => rfl

theorem ptesOf_rel {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR' sH sL) :
    PtesOfRel (ArchVSpaceAcc_A.ptes_of sH) (Fl4SpecA64.ptesOf sL) := by
  intro ptT p
  exact levelPteOf_eq ptT p (ArchVSpaceAcc_A.pts_of sH) (Fl4SpecA64.ptsOf sL) (ptsOf_eq hs)

theorem getAsidPool_equiv (ptr : ObjRef) :
    MRel SR' (FunRel embAsidPool)
      (ArchVSpaceAcc_A.get_asid_pool ptr) (Fl4SpecA64.getAsidPool ptr) := by
  unfold ArchVSpaceAcc_A.get_asid_pool Fl4SpecA64.getAsidPool
  exact mrel_getsMap fun sH sL hs => (optRel_funRel embAsidPool _ _).mpr (asidPoolsOf_eq hs ptr)

theorem setAsidPool_equiv (ptr : ObjRef)
    (pool : BitVec 9 → Option Arch_Structs_A.asid_pool_entry) :
    MRel SR' Eq
      (ArchVSpaceAcc_A.set_asid_pool ptr pool)
      (Fl4SpecA64.setAsidPool ptr (embAsidPool pool)) := by
  unfold ArchVSpaceAcc_A.set_asid_pool Fl4SpecA64.setAsidPool
  exact mrel_kbind (getAsidPool_equiv ptr) (setObject_equiv ptr (.ArchObj (.ASIDPool pool)))

theorem getPt_equiv (ptr : ObjRef) :
    MRel SR' (FunRel embPT)
      (ArchVSpaceAcc_A.get_pt ptr) (Fl4SpecA64.getPt ptr) := by
  unfold ArchVSpaceAcc_A.get_pt Fl4SpecA64.getPt
  exact mrel_getsMap fun sH sL hs => (optRel_funRel embPT _ _).mpr (ptsOf_eq hs ptr)

theorem setPt_equiv (ptr : ObjRef) (pt : Arch_Structs_A.pt) :
    MRel SR' Eq
      (ArchVSpaceAcc_A.set_pt ptr pt) (Fl4SpecA64.setPt ptr (embPT pt)) := by
  unfold ArchVSpaceAcc_A.set_pt Fl4SpecA64.setPt
  exact mrel_kbind (getPt_equiv ptr) (setObject_equiv ptr (.ArchObj (.PageTable pt)))

theorem getPte_equiv (ptT : MachineTypes.pt_type) (p : ObjRef) :
    MRel SR' (FunRel embPTE)
      (ArchVSpaceAcc_A.get_pte ptT p) (Fl4SpecA64.getPte (embPtType ptT) p) := by
  unfold ArchVSpaceAcc_A.get_pte Fl4SpecA64.getPte
  exact mrel_getsMap fun sH sL hs => (optRel_funRel embPTE _ _).mpr (ptesOf_rel hs ptT p)

theorem storePte_equiv (ptT : MachineTypes.pt_type) (p : ObjRef) (pte : Arch_Structs_A.pte) :
    MRel SR' Eq
      (ArchVSpaceAcc_A.store_pte ptT p pte)
      (Fl4SpecA64.storePte (embPtType ptT) p (embPTE pte)) := by
  unfold ArchVSpaceAcc_A.store_pte Fl4SpecA64.storePte
  refine mrel_kbind (mrel_assert (by rw [pteBits_eq]; exact isAligned_iff p _)) ?_
  refine mrel_bind (mrel_return (tableBase_eq ptT p).symm) fun bH bL hb => ?_
  subst hb
  refine mrel_bind (getPt_equiv bH) fun ptH ptL hpt => ?_
  subst hpt
  refine mrel_kbind (mrel_assert (by simp [holEq_eq_true, ptType_eq, embPtType_eq_iff])) ?_
  rw [tableIndex_eq, ArchVSpaceAcc_A.table_index, ptUpd_eq]
  exact setPt_equiv bH _

/-- Exact HOL-side fuel recursion matching `ArchVSpaceAcc_A.pt_lookup_from_level_graph`. -/
private def holPtLookupFromLevelN :
    Nat → Fin 5 → BitVec 64 → BitVec 64 → BitVec 64 →
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure (BitVec 64 × Fin 5))
  | 0, level, _, _, _ =>
    holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
      (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot))
      (holKBind (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot))
  | n + 1, level, pt_ptr, vptr, target_pt_ptr =>
    holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
      (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
    (holBindE (holReturnOk (ArchVSpaceAcc_A.pt_slot_offset level pt_ptr vptr)) fun slot =>
    holBindE (holLiftE (holGetsThe (holComp (Reader_Option_Monad.oapply slot)
        (holSwp (ArchVSpaceAcc_A.ptes_of (tv_z := ZH)) (Arch_Structs_A.level_type level))))) fun pte =>
    holBindE (holUnlessE pte.is_PageTablePTE
      (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
    (holBindE (holReturnOk (ArchVSpaceAcc_A.pptr_from_pte pte)) fun ptr =>
      holIf (holEq ptr target_pt_ptr)
        (holReturnOk (slot, level))
        (holPtLookupFromLevelN n (HolSub.subVal level (HolOne.oneVal (α := Fin 5)))
          ptr vptr target_pt_ptr)))))

theorem pt_lookup_from_level_graph_iff
    (x : Fin 5 × BitVec 64 × BitVec 64 × BitVec 64 × Structures_A.state ZH)
    (y : Set (Sum ExceptionTypes_A.lookup_failure (BitVec 64 × Fin 5) × Structures_A.state ZH) × Bool) :
    ArchVSpaceAcc_A.pt_lookup_from_level_graph x y = true ↔
      y = holPtLookupFromLevelN (ZH := ZH) x.1.val x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hzero : ∀ (level : Fin 5) (f : Unit → HolNonDet (Structures_A.state ZH)
      (Sum ExceptionTypes_A.lookup_failure (BitVec 64 × Fin 5))) s,
      level.val = 0 →
      holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
        (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) f s =
      holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot s := by
    intro level f s hlv
    have hltF : holLt (HolZero.zeroVal (α := Fin 5)) level = false := by
      cases h1 : holLt (HolZero.zeroVal (α := Fin 5)) level
      · rfl
      · exfalso; obtain ⟨hpos, _⟩ := fin5_sub_one_val h1; omega
    simp [holBindE, holUnlessE, hltF, holThrowError, holBind, holReturn]
  constructor
  · intro hgraph
    have hP : (fun (a : Fin 5 × BitVec 64 × BitVec 64 × BitVec 64 × Structures_A.state ZH) b =>
        decide (b = holPtLookupFromLevelN (ZH := ZH) a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)) x y = true := by
      unfold ArchVSpaceAcc_A.pt_lookup_from_level_graph at hgraph
      rw [holLfp_rel_eq_true] at hgraph
      apply hgraph
      intro a b hFab
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq] at hFab
      rcases hFab with ⟨sumF, level, pt, vptr, tgt, s, rfl, rfl, hrec⟩
      rw [decide_eq_true_eq]
      cases hlv : level.val with
      | zero =>
        simp only [holFunApp]
        rw [hzero level _ s hlv]
        unfold holPtLookupFromLevelN
        rw [hzero level _ s hlv]
      | succ k =>
        have hltT : holLt (HolZero.zeroVal (α := Fin 5)) level = true := by
          rw [holLt_eq_true]; change 0 < level.val; omega
        obtain ⟨_, hsub⟩ := fin5_sub_one_val hltT
        have hk' : (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = k := by omega
        -- Compare the deterministic monad chain step by step
        have hstep1 : holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
            (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot) s =
            ({(Sum.inr (), s)}, false) := by
          simp [holUnlessE, hltT, holReturnOk, holReturn]
        have hstep2 : holReturnOk (ε := ExceptionTypes_A.lookup_failure)
            (ArchVSpaceAcc_A.pt_slot_offset level pt vptr) s =
            ({(Sum.inr (ArchVSpaceAcc_A.pt_slot_offset level pt vptr), s)}, false) := rfl
        have hbind_eq : ∀ (k1 k2 : BitVec 64 → HolNonDet (Structures_A.state ZH)
            (Sum ExceptionTypes_A.lookup_failure (BitVec 64 × Fin 5))),
            (∀ pte, ArchVSpaceAcc_A.level_pte_of (Arch_Structs_A.level_type level)
              (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)
              (holOptMap (holOptMap s.kheap Structures_A.aobj_of) Arch_Structs_A.pt_of) = some pte →
              pte.is_PageTablePTE = true →
              ArchVSpaceAcc_A.pptr_from_pte pte ≠ tgt →
              k1 (ArchVSpaceAcc_A.pptr_from_pte pte) s = k2 (ArchVSpaceAcc_A.pptr_from_pte pte) s) →
            holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
              (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
              (holBindE (holReturnOk (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)) fun slot =>
              holBindE (holLiftE (holGetsThe (holComp (Reader_Option_Monad.oapply slot)
                (holSwp (ArchVSpaceAcc_A.ptes_of (tv_z := ZH)) (Arch_Structs_A.level_type level))))) fun pte =>
              holBindE (holUnlessE pte.is_PageTablePTE
                (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
              (holBindE (holReturnOk (ArchVSpaceAcc_A.pptr_from_pte pte)) fun ptr =>
                holIf (holEq ptr tgt) (holReturnOk (slot, level)) (k1 ptr))))) s =
            holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
              (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
              (holBindE (holReturnOk (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)) fun slot =>
              holBindE (holLiftE (holGetsThe (holComp (Reader_Option_Monad.oapply slot)
                (holSwp (ArchVSpaceAcc_A.ptes_of (tv_z := ZH)) (Arch_Structs_A.level_type level))))) fun pte =>
              holBindE (holUnlessE pte.is_PageTablePTE
                (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) (holKBind
              (holBindE (holReturnOk (ArchVSpaceAcc_A.pptr_from_pte pte)) fun ptr =>
                holIf (holEq ptr tgt) (holReturnOk (slot, level)) (k2 ptr))))) s := by
          intro k1 k2 hk
          have hbe_ret : ∀ {α β : Type} (a : α)
              (f : α → HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure β)),
              holBindE (holReturnOk a) f s = f a s := by
            intro α β a f
            apply Prod.ext
            · ext p; simp [holBindE, holBind, holReturnOk, holReturn]
            · simp [holBindE, holBind, holReturnOk, holReturn]
          have hbe_step1 : ∀ (f : Unit → HolNonDet (Structures_A.state ZH)
              (Sum ExceptionTypes_A.lookup_failure (BitVec 64 × Fin 5))),
              holBindE (holUnlessE (holLt (HolZero.zeroVal (α := Fin 5)) level)
                (holThrowError ExceptionTypes_A.lookup_failure.InvalidRoot)) f s = f () s := by
            intro f; simp only [holUnlessE, hltT, ↓reduceIte]; exact hbe_ret () f
          rw [hbe_step1, hbe_step1, holKBind_eq, holKBind_eq, hbe_ret, hbe_ret]
          have hget : holLiftE (ε := ExceptionTypes_A.lookup_failure) (holGetsThe (holComp
              (Reader_Option_Monad.oapply (ArchVSpaceAcc_A.pt_slot_offset level pt vptr))
              (holSwp (ArchVSpaceAcc_A.ptes_of (tv_z := ZH)) (Arch_Structs_A.level_type level)))) s =
              match ArchVSpaceAcc_A.level_pte_of (Arch_Structs_A.level_type level)
                  (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)
                  (holOptMap (holOptMap s.kheap Structures_A.aobj_of) Arch_Structs_A.pt_of) with
              | none => (∅, true)
              | some pte => holReturnOk (ε := ExceptionTypes_A.lookup_failure) pte s := by
            cases hpte : ArchVSpaceAcc_A.level_pte_of (Arch_Structs_A.level_type level)
                (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)
                (holOptMap (holOptMap s.kheap Structures_A.aobj_of) Arch_Structs_A.pt_of) with
            | none =>
              apply Prod.ext
              · ext p; simp [holLiftE, holLiftM, holGetsThe, holAssertOpt, holFail, holComp_eq,
                  holSwp, ArchVSpaceAcc_A.ptes_of, Reader_Option_Monad.oapply, holBind, holReturn, hpte]
              · simp [holLiftE, holLiftM, holGetsThe, holAssertOpt, holFail, holComp_eq, holSwp,
                  ArchVSpaceAcc_A.ptes_of, Reader_Option_Monad.oapply, holBind, holReturn, hpte]
            | some pte =>
              apply Prod.ext
              · ext p; simp [holLiftE, holLiftM, holGetsThe, holAssertOpt, holComp_eq, holSwp,
                  ArchVSpaceAcc_A.ptes_of, Reader_Option_Monad.oapply, holBind, holReturnOk, holReturn, hpte]
              · simp [holLiftE, holLiftM, holGetsThe, holAssertOpt, holComp_eq, holSwp,
                  ArchVSpaceAcc_A.ptes_of, Reader_Option_Monad.oapply, holBind, holReturnOk, holReturn, hpte]
          have hbe_eq_at : ∀ {α β : Type} (m : HolNonDet (Structures_A.state ZH)
              (Sum ExceptionTypes_A.lookup_failure α))
              (f g : α → HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure β)),
              (∀ a st, (Sum.inr a, st) ∈ (m s).1 → f a st = g a st) →
              holBindE m f s = holBindE m g s := by
            intro α β m f g hfg
            apply Prod.ext
            · ext p
              simp only [holBindE, holBind, Set.mem_ofPred_eq]
              constructor <;> rintro ⟨⟨r, st⟩, hmem, hp⟩ <;> refine ⟨(r, st), hmem, ?_⟩
              · cases r with
                | inl e => exact hp
                | inr a => dsimp only at hp ⊢; rwa [← hfg a st hmem]
              · cases r with
                | inl e => exact hp
                | inr a => dsimp only at hp ⊢; rwa [hfg a st hmem]
            · simp only [holBindE, holBind, decide_eq_decide]
              constructor <;> rintro (h | ⟨⟨r, st⟩, hmem, hf⟩)
              · exact Or.inl h
              · right; refine ⟨(r, st), hmem, ?_⟩
                cases r with
                | inl e => exact hf
                | inr a => dsimp only at hf ⊢; rwa [← hfg a st hmem]
              · exact Or.inl h
              · right; refine ⟨(r, st), hmem, ?_⟩
                cases r with
                | inl e => exact hf
                | inr a => dsimp only at hf ⊢; rwa [hfg a st hmem]
          apply hbe_eq_at
          intro pte st hmem
          rw [hget] at hmem
          cases hpte : ArchVSpaceAcc_A.level_pte_of (Arch_Structs_A.level_type level)
              (ArchVSpaceAcc_A.pt_slot_offset level pt vptr)
              (holOptMap (holOptMap s.kheap Structures_A.aobj_of) Arch_Structs_A.pt_of) with
          | none => simp [hpte] at hmem
          | some pte' =>
            simp only [hpte, holReturnOk, holReturn, Set.mem_singleton_iff, Prod.mk.injEq,
              Sum.inr.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            cases hpg : pte.is_PageTablePTE with
            | false =>
              simp only [holUnlessE, Bool.false_eq_true, ↓reduceIte]
              apply Prod.ext
              · ext p; simp [holBindE, holBind, holThrowError, holReturn]
              · simp [holBindE, holBind, holThrowError, holReturn]
            | true =>
              simp only [holUnlessE, ↓reduceIte, hbe_ret, holKBind_eq]
              by_cases heq : ArchVSpaceAcc_A.pptr_from_pte pte = tgt
              · have heqT : holEq (ArchVSpaceAcc_A.pptr_from_pte pte) tgt = true := by
                  simp [holEq_eq_true, heq]
                simp only [heqT, holIf_true]
              · have heqF : holEq (ArchVSpaceAcc_A.pptr_from_pte pte) tgt = false := by
                  cases h1 : holEq (ArchVSpaceAcc_A.pptr_from_pte pte) tgt
                  · rfl
                  · rw [holEq_eq_true] at h1; exact absurd h1 heq
                simp only [heqF, holIf_false]
                exact hk pte hpte hpg heq
        unfold holPtLookupFromLevelN
        dsimp only [holFunApp]
        apply hbind_eq
        intro pte hpte hpg heq
        have hcall := hrec () s (ArchVSpaceAcc_A.pt_slot_offset level pt vptr) s pte s () s
          (ArchVSpaceAcc_A.pptr_from_pte pte) s
          (by simp [holFunApp, hstep1])
          (by simp [holFunApp, hstep2])
          (by simp [holFunApp, holLiftE, holLiftM, holGetsThe, holAssertOpt, holComp_eq, holSwp,
              Reader_Option_Monad.oapply, holBind, holReturn, hpte])
          (by simp [holFunApp, holUnlessE, hpg, holReturnOk, holReturn])
          (by simp [holReturnOk, holReturn])
          heq
        rw [decide_eq_true_eq] at hcall
        simpa [hk'] using hcall
    simpa [decide_eq_true_eq] using hP
  · intro hy
    subst hy
    suffices ∀ n (level : Fin 5) (pt vptr tgt : BitVec 64) (s : Structures_A.state ZH),
        level.val = n →
        ArchVSpaceAcc_A.pt_lookup_from_level_graph (level, pt, vptr, tgt, s)
          (holPtLookupFromLevelN (ZH := ZH) n level pt vptr tgt s) = true by
      exact this x.1.val x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 rfl
    intro n
    induction n with
    | zero =>
      intro level pt vptr tgt s hlv
      unfold ArchVSpaceAcc_A.pt_lookup_from_level_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq]
      refine ⟨fun a => holPtLookupFromLevelN (ZH := ZH) a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2,
        level, pt, vptr, tgt, s, rfl, ?_, ?_⟩
      · dsimp only [holFunApp]
        rw [hzero level _ s hlv]
        unfold holPtLookupFromLevelN
        rw [hzero level _ s hlv]
      · intro rv st _ _ _ _ _ _ _ _ h1
        exfalso
        have hltF : holLt (HolZero.zeroVal (α := Fin 5)) level = false := by
          cases h2 : holLt (HolZero.zeroVal (α := Fin 5)) level
          · rfl
          · exfalso; obtain ⟨hpos, _⟩ := fin5_sub_one_val h2; omega
        simp [holFunApp, holUnlessE, hltF, holThrowError, holReturn] at h1
    | succ k ih =>
      intro level pt vptr tgt s hlv
      have hltT : holLt (HolZero.zeroVal (α := Fin 5)) level = true := by
        rw [holLt_eq_true]; change 0 < level.val; omega
      obtain ⟨_, hsub⟩ := fin5_sub_one_val hltT
      have hk' : (HolSub.subVal level (HolOne.oneVal (α := Fin 5))).val = k := by omega
      unfold ArchVSpaceAcc_A.pt_lookup_from_level_graph
      rw [holLfp_rel_eq_true]
      intro P hP
      apply hP
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true,
        holMember_eq_true, holNot_eq_true, ne_eq]
      refine ⟨fun a => holPtLookupFromLevelN (ZH := ZH) a.1.val a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2,
        level, pt, vptr, tgt, s, rfl, ?_, ?_⟩
      · dsimp only [holFunApp, holPtLookupFromLevelN, ArchVSpaceAcc_A.ptes_of]
        simp only [hk']
        rfl
      · intro rv st rva sta rvb stb rvc stc rvd std _ _ _ _ _ _
        have hih := ih (HolSub.subVal level (HolOne.oneVal (α := Fin 5))) rvd vptr tgt std hk'
        unfold ArchVSpaceAcc_A.pt_lookup_from_level_graph at hih
        rw [holLfp_rel_eq_true] at hih
        dsimp only
        rw [hk']
        exact hih P hP

theorem pt_lookup_from_level_eq_holN (level : Fin 5) (pt vptr tgt : BitVec 64)
    (s : Structures_A.state ZH) :
    ArchVSpaceAcc_A.pt_lookup_from_level level pt vptr tgt s =
      holPtLookupFromLevelN (ZH := ZH) level.val level pt vptr tgt s := by
  unfold ArchVSpaceAcc_A.pt_lookup_from_level ArchVSpaceAcc_A.pt_lookup_from_level_sumC holTheDefault
  have hex1 : ∃! y, ArchVSpaceAcc_A.pt_lookup_from_level_graph (level, pt, vptr, tgt, s) y = true := by
    refine ⟨holPtLookupFromLevelN (ZH := ZH) level.val level pt vptr tgt s, ?_, ?_⟩
    · exact (pt_lookup_from_level_graph_iff (level, pt, vptr, tgt, s) _).mpr rfl
    · intro y hy; exact (pt_lookup_from_level_graph_iff (level, pt, vptr, tgt, s) y).mp hy
  split_ifs with h
  · exact (pt_lookup_from_level_graph_iff (level, pt, vptr, tgt, s) _).mp (Classical.choose_spec h).1
  · exact absurd hex1 h

theorem ptLookupFromLevel_equiv (level : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef)
    (targetPtPtr : ObjRef) :
    MRelE SR' (FunRel embLookupFailure) Eq
      (ArchVSpaceAcc_A.pt_lookup_from_level level ptPtr vptr targetPtPtr)
      (Fl4SpecA64.ptLookupFromLevel level ptPtr vptr targetPtPtr) := by
  have heq : ArchVSpaceAcc_A.pt_lookup_from_level (tv_z := ZH) level ptPtr vptr targetPtPtr =
      holPtLookupFromLevelN (ZH := ZH) level.val level ptPtr vptr targetPtPtr :=
    funext fun s => pt_lookup_from_level_eq_holN level ptPtr vptr targetPtPtr s
  rw [heq]
  unfold Fl4SpecA64.ptLookupFromLevel
  suffices ∀ n (l : Fin 5) (pt vp tgt : BitVec 64),
      MRelE SR' (FunRel embLookupFailure) Eq
        (holPtLookupFromLevelN (ZH := ZH) n l pt vp tgt)
        (Fl4SpecA64.ptLookupFromLevelN n l pt vp tgt) from
    this level.val level ptPtr vptr targetPtPtr
  intro n
  induction n with
  | zero =>
    intro l pt vp tgt
    simp only [holPtLookupFromLevelN, Fl4SpecA64.ptLookupFromLevelN]
    refine mrele_kbindE
      (mrele_unlessE (by simp only [holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal]; rfl)
        fun _ => mrele_throwError rfl)
      (mrele_throwError rfl)
  | succ k ih =>
    intro l pt vp tgt
    simp only [holPtLookupFromLevelN, Fl4SpecA64.ptLookupFromLevelN]
    refine mrele_kbindE
      (mrele_unlessE (by simp only [holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal]; rfl)
        fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (ptSlotOffset_eq l pt vp).symm) fun sH sL hs => ?_
    subst hs
    refine mrele_bindE (mrele_liftE (mrel_getsThe (Ra := FunRel embPTE) fun stH stL hst => ?_))
      fun pteH pteL hpte => ?_
    · rw [optRel_funRel]
      simp only [holComp_eq, holSwp, Reader_Option_Monad.oapply, levelType_eq]
      exact ptesOf_rel hst (Arch_Structs_A.level_type l) sH
    subst hpte
    refine mrele_kbindE
      (mrele_unlessE (by simp [pte_isPageTablePTE_eq]) fun _ => mrele_throwError rfl) ?_
    refine mrele_bindE (mrele_returnOk (pptrFromPte_eq pteH).symm) fun pH pL hp => ?_
    subst hp
    refine mrele_if (by simp [holEq_eq_true])
      (fun _ => mrele_returnOk rfl)
      (fun _ => ih (l - 1) pH vp tgt)

end ArchVSpaceAccMonad

end
end L4vRefA64.Equiv.KHeap
