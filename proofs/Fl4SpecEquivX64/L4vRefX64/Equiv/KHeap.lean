import L4vRefX64.Rel.Lift
import L4vRefX64.Equiv.Machine
import L4vRefX64.Spec.KHeap_A
import L4vRefX64.Equiv.Structures
import L4vRefX64.Equiv.Deterministic

namespace L4vRefX64.Equiv.KHeap

open L4vRefX64.Prim
open L4vRefX64.Rel
open L4vRefX64.Spec
open L4vRefX64.Equiv.Machine
open L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.Deterministic
open Fl4Spec
open Classical

noncomputable section

theorem minBudget_eq {RestRel} (hop : OpaqueRel RestRel) : Fl4Spec.MIN_BUDGET = Structures_A.MIN_BUDGET := by
  unfold Fl4Spec.MIN_BUDGET Structures_A.MIN_BUDGET Fl4Spec.kernelWCETTicks Time.kernelWCET_ticks
  rw [hop.kernelWCETUs_eq, usToTicks_eq hop]
  rfl

/-! ## KHeap_A: Pure Projections & Helpers -/

theorem tcbOf_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.tcbOf (embKernelObject ko) = (KHeap_A.tcb_of ko).map embTcb := by
  cases ko <;> rfl

theorem scFieldsOf_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.scFieldsOf (embKernelObject ko) =
      (KHeap_A.sc_fields_of ko).map (fun (sc, n) => (embSchedContext sc, n)) := by
  cases ko <;> rfl

theorem scOf_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.scOf (embKernelObject ko) = (KHeap_A.sc_of ko).map embSchedContext := by
  cases ko <;> rfl

theorem cnodeOf_eq (ko : Structures_A.kernel_object) :
    Fl4Spec.cnodeOf (embKernelObject ko) =
      (KHeap_A.cnode_of ko).map (fun (sz, cn) => (sz, embCnodeContents cn)) := by
  cases ko <;> rfl

theorem isSimpleType_iff (ko : Structures_A.kernel_object) :
    KHeap_A.is_simple_type ko = true ↔ Fl4Spec.isSimpleType (embKernelObject ko) := by
  unfold KHeap_A.is_simple_type Fl4Spec.isSimpleType
  rw [aType_eq]
  cases Structures_A.a_type ko <;> simp [embAType, holInsert_eq]

theorem ntfnSetBoundTcb_eq (n : Structures_A.notification) (t : Option ObjRef) :
    Fl4Spec.ntfnSetBoundTcb (embNotification n) t =
      embNotification (KHeap_A.ntfn_set_bound_tcb n t) := rfl

theorem ntfnSetObj_eq (n : Structures_A.notification) (a : Structures_A.ntfn) :
    Fl4Spec.ntfnSetObj (embNotification n) (embNtfn a) =
      embNotification (KHeap_A.ntfn_set_obj n a) := rfl

theorem activeSc_eq (n : Nat) : Fl4Spec.activeSc n = KHeap_A.active_sc n := by
  unfold Fl4Spec.activeSc KHeap_A.active_sc
  apply Bool.eq_iff_iff.mpr
  rw [holLt_eq_true]
  change decide (0 < n) = true ↔ 0 < n
  by_cases h : 0 < n <;> simp [h]

theorem scActive_eq (sc : Structures_A.sched_context) :
    Fl4Spec.scActive (embSchedContext sc) = KHeap_A.sc_active sc :=
  activeSc_eq sc.sc_refill_max

theorem refillHd_eq (sc : Structures_A.sched_context) (hne : sc.sc_refills ≠ []) :
    Fl4Spec.refillHd (embSchedContext sc) = embRefill (KHeap_A.refill_hd sc) := by
  cases h : sc.sc_refills with
  | nil => exact absurd h hne
  | cons r rs => simp [Fl4Spec.refillHd, KHeap_A.refill_hd, embSchedContext, h, holHd, the]

theorem refillTl_eq (sc : Structures_A.sched_context) (hne : sc.sc_refills ≠ []) :
    Fl4Spec.refillTl (embSchedContext sc) = embRefill (KHeap_A.refill_tl sc) := by
  unfold Fl4Spec.refillTl KHeap_A.refill_tl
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
    Fl4Spec.refillCapacity usage (embRefill r) = KHeap_A.refill_capacity usage r := by
  unfold Fl4Spec.refillCapacity KHeap_A.refill_capacity
  simp only [embRefill, holIf_eq, holLt_eq_true, HolOrd.ltVal, HolZero.zeroVal, HolSub.subVal]
  rfl

theorem refillSufficient_eq {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (usage : Time) (r : Structures_A.refill) :
    Fl4Spec.refillSufficient usage (embRefill r) = KHeap_A.refill_sufficient usage r := by
  unfold Fl4Spec.refillSufficient KHeap_A.refill_sufficient
  rw [refillCapacity_eq, minBudget_eq hop]
  apply Bool.eq_iff_iff.mpr
  rw [holLe_eq_true]
  change decide (Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r) = true ↔
    Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r
  by_cases h : Structures_A.MIN_BUDGET ≤ KHeap_A.refill_capacity usage r <;> simp [h]

theorem refillReady'_eq (usage curtime : Time) (r : Structures_A.refill) :
    Fl4Spec.refillReady' usage curtime (embRefill r) = KHeap_A.refill_ready' usage curtime r := by
  unfold Fl4Spec.refillReady' KHeap_A.refill_ready'
  apply Bool.eq_iff_iff.mpr
  rw [holLe_eq_true]
  change decide (r.r_time + usage ≤ curtime) = true ↔ r.r_time + usage ≤ curtime
  by_cases h : r.r_time + usage ≤ curtime <;> simp [h]

theorem refillReady_eq (curtime : Time) (r : Structures_A.refill) :
    Fl4Spec.refillReady curtime (embRefill r) = KHeap_A.refill_ready curtime r := by
  unfold Fl4Spec.refillReady KHeap_A.refill_ready
  exact refillReady'_eq 0 curtime r

theorem scReleased_eq (curtime : Time) (sc : Structures_A.sched_context)
    (hne : sc.sc_refills ≠ []) :
    Fl4Spec.scReleased curtime (embSchedContext sc) = KHeap_A.sc_released curtime sc := by
  unfold Fl4Spec.scReleased KHeap_A.sc_released
  rw [scActive_eq, KHeap_A.sc_active, refillHd_eq sc hne, KHeap_A.refill_hd, refillReady_eq,
    KHeap_A.refill_ready]
  cases KHeap_A.active_sc sc.sc_refill_max <;> simp [holConj]

theorem tcbSchedEnqueue_eq (t : ObjRef) (q : List ObjRef) :
    Fl4Spec.tcbSchedEnqueue t q = KHeap_A.tcb_sched_enqueue t q := by
  unfold Fl4Spec.tcbSchedEnqueue KHeap_A.tcb_sched_enqueue
  simp only [holIf_eq, holNot_eq_true, ne_eq, holMember_eq_true, holListSet_eq, Set.mem_ofPred_eq]

theorem tcbSchedAppend_eq (t : ObjRef) (q : List ObjRef) :
    Fl4Spec.tcbSchedAppend t q = KHeap_A.tcb_sched_append t q := by
  unfold Fl4Spec.tcbSchedAppend KHeap_A.tcb_sched_append
  simp only [holIf_eq, holNot_eq_true, ne_eq, holMember_eq_true, holListSet_eq, Set.mem_ofPred_eq,
    holListAppend_eq]

theorem tcbSchedDequeue_eq (t : ObjRef) (q : List ObjRef) :
    Fl4Spec.tcbSchedDequeue t q = KHeap_A.tcb_sched_dequeue t q := by
  unfold Fl4Spec.tcbSchedDequeue KHeap_A.tcb_sched_dequeue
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
    Fl4Spec.tcbsOf sL p = (KHeap_A.tcbs_of sH p).map embTcb := by
  unfold Fl4Spec.tcbsOf Fl4Spec.tcbsOfKh KHeap_A.tcbs_of KHeap_A.tcbs_of_kh
  unfold Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [tcbOf_eq]

theorem scsFieldsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.scsFieldsOf sL p =
      (KHeap_A.scs_fields_of sH p).map (fun (sc, n) => (embSchedContext sc, n)) := by
  unfold Fl4Spec.scsFieldsOf KHeap_A.scs_fields_of Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [scFieldsOf_eq]

theorem scsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.scsOf sL p = (KHeap_A.scs_of sH p).map embSchedContext := by
  unfold Fl4Spec.scsOf Fl4Spec.scsOfKh KHeap_A.scs_of KHeap_A.scs_of_kh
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
    Fl4Spec.mask (w := w) n = holWordMask (w := w) n := rfl

theorem scSizesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.scSizesOf sL p = KHeap_A.sc_sizes_of sH p := by
  unfold Fl4Spec.scSizesOf KHeap_A.sc_sizes_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [scsFieldsOf_eq hs p]
  cases KHeap_A.scs_fields_of sH p <;> rfl

theorem cnodesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.cnodesOf sL p =
      (KHeap_A.cnodes_of sH p).map (fun (sz, cn) => (sz, embCnodeContents cn)) := by
  unfold Fl4Spec.cnodesOf KHeap_A.cnodes_of Fl4Spec.optMap holOptMap
  rw [hs.kheap_eq p]
  cases sH.kheap p with
  | none => rfl
  | some ko => simp [cnodeOf_eq]

theorem cnodeSizesOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.cnodeSizesOf sL p = KHeap_A.cnode_sizes_of sH p := by
  unfold Fl4Spec.cnodeSizesOf KHeap_A.cnode_sizes_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [cnodesOf_eq hs p]
  cases KHeap_A.cnodes_of sH p <;> rfl

theorem cnodeContentsOf_eq {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (p : ObjRef) :
    Fl4Spec.cnodeContentsOf sL p = (KHeap_A.cnode_contents_of sH p).map embCnodeContents := by
  unfold Fl4Spec.cnodeContentsOf KHeap_A.cnode_contents_of Fl4Spec.optMapSome Fl4Spec.optMap holOptMapSome
  rw [cnodesOf_eq hs p]
  cases KHeap_A.cnodes_of sH p <;> rfl

theorem readObject_equiv (ptr : ObjRef) :
    LookupRel SR (FunRel embKernelObject)
      (KHeap_A.read_object ptr) (Fl4Spec.readObject ptr) := by
  intro sH sL hs
  rw [optRel_funRel]
  exact hs.kheap_eq ptr

theorem getObject_equiv (ptr : ObjRef) :
    MRel SR (FunRel embKernelObject)
      (KHeap_A.get_object ptr) (Fl4Spec.getObject ptr) :=
  mrel_getsThe (readObject_equiv ptr)

omit [StateExt ZL] in
theorem getObject_member {s s' : Structures_A.state ZH} {ptr : ObjRef}
    {obj : Structures_A.kernel_object}
    (hm : (obj, s') ∈ (KHeap_A.get_object ptr s).1) :
    s.kheap ptr = some obj ∧ s' = s := by
  unfold KHeap_A.get_object KHeap_A.read_object holSwp at hm
  cases hk : s.kheap ptr <;> simp_all [holGetsThe, holAssertOpt, holReturn, holFail]

private theorem embAType_eq_iff (a b : Structures_A.a_type_T) :
    embAType a = embAType b ↔ a = b := by
  constructor
  · intro h; cases a <;> cases b <;> simp [embAType] at h ⊢ <;>
      first | exact h | exact embAAType_injective h
  · rintro rfl; rfl

theorem setObject_equiv (ptr : ObjRef) (obj : Structures_A.kernel_object) :
    MRel SR Eq
      (KHeap_A.set_object ptr obj) (Fl4Spec.setObject ptr (embKernelObject obj)) := by
  unfold KHeap_A.set_object Fl4Spec.setObject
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
      (KHeap_A.get_tcb tcbRef) (Fl4Spec.getTcb tcbRef) := by
  intro sH sL hs
  rw [optRel_funRel]
  unfold Fl4Spec.getTcb KHeap_A.get_tcb Fl4Spec.readObject KHeap_A.read_object holSwp
  rw [hs.kheap_eq tcbRef]
  cases sH.kheap tcbRef with
  | none => rfl
  | some ko => cases ko <;> rfl

theorem threadRead_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : Structures_A.tcb → αH} {fL : Tcb → αL}
    (hf : ∀ t, Ra (fH t) (fL (embTcb t))) (tptr : ObjRef) :
    LookupRel SR Ra
      (KHeap_A.thread_read fH tptr) (Fl4Spec.threadRead fL tptr) := by
  unfold KHeap_A.thread_read Fl4Spec.threadRead holOLiftM Lookup.oliftM
  exact lookup_bind (getTcb_equiv tptr) fun tH tL ht => by
    subst ht; exact lookup_oreturn (hf tH)

theorem threadGet_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : Structures_A.tcb → αH} {fL : Tcb → αL}
    (hf : ∀ t, Ra (fH t) (fL (embTcb t))) (tptr : ObjRef) :
    MRel SR Ra
      (KHeap_A.thread_get fH tptr) (Fl4Spec.threadGet fL tptr) := by
  unfold KHeap_A.thread_get Fl4Spec.threadGet
  exact mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => by
    subst ht; exact mrel_return (hf tH)

theorem threadSet_equiv
    {fH : Structures_A.tcb → Structures_A.tcb} {fL : Tcb → Tcb}
    (hf : ∀ t, fL (embTcb t) = embTcb (fH t)) (tptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.thread_set fH tptr) (Fl4Spec.threadSet fL tptr) := by
  unfold KHeap_A.thread_set Fl4Spec.threadSet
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
      (KHeap_A.arch_thread_get fH tptr) (Fl4Spec.archThreadGet fL tptr) := by
  unfold KHeap_A.arch_thread_get Fl4Spec.archThreadGet
  exact mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => by
    subst ht; exact mrel_return (hf tH.tcb_arch)

theorem archThreadSet_equiv
    {fH : Arch_Structs_A.arch_tcb → Arch_Structs_A.arch_tcb} {fL : ArchTcb → ArchTcb}
    (hf : ∀ a, fL (embArchTcb a) = embArchTcb (fH a)) (tptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.arch_thread_set fH tptr) (Fl4Spec.archThreadSet fL tptr) := by
  unfold KHeap_A.arch_thread_set Fl4Spec.archThreadSet
  refine mrel_bind (mrel_getsThe (getTcb_equiv tptr)) fun tH tL ht => ?_
  subst ht
  have heq : KernelObject.tcb { embTcb tH with tcbArch := fL (embTcb tH).tcbArch } =
      embKernelObject (.TCB (Structures_A.tcb.tcb_arch_update (fun _ => fH tH.tcb_arch) tH)) := by
    simp [embKernelObject, embTcb, Structures_A.tcb.tcb_arch_update, hf tH.tcb_arch]
  rw [heq]
  exact setObject_equiv tptr _

theorem readThreadState_equiv (ref : ObjRef) :
    LookupRel SR (FunRel embThreadState)
      (KHeap_A.read_thread_state ref) (Fl4Spec.readThreadState ref) :=
  threadRead_equiv (Ra := FunRel embThreadState) (fun _ => rfl) ref

theorem getThreadState_equiv (ref : ObjRef) :
    MRel SR (FunRel embThreadState)
      (KHeap_A.get_thread_state ref) (Fl4Spec.getThreadState ref) :=
  threadGet_equiv (Ra := FunRel embThreadState) (fun _ => rfl) ref

theorem readTcbObjRef_equiv
    {fH : Structures_A.tcb → Option ObjRef} {fL : Tcb → Option ObjRef}
    (hf : ∀ t, fL (embTcb t) = fH t) (ref : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_tcb_obj_ref fH ref) (Fl4Spec.readTcbObjRef fL ref) :=
  threadRead_equiv (fun t => (hf t).symm) ref

theorem getTcbObjRef_equiv
    {fH : Structures_A.tcb → Option ObjRef} {fL : Tcb → Option ObjRef}
    (hf : ∀ t, fL (embTcb t) = fH t) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_tcb_obj_ref fH ref) (Fl4Spec.getTcbObjRef fL ref) :=
  threadGet_equiv (fun t => (hf t).symm) ref

theorem setTcbObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.tcb → Structures_A.tcb}
    {fL : (Option ObjRef → Option ObjRef) → Tcb → Tcb}
    (hf : ∀ g t, fL g (embTcb t) = embTcb (fH g t))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.set_tcb_obj_ref fH ref new) (Fl4Spec.setTcbObjRef fL ref new) :=
  threadSet_equiv (fun t => hf (fun _ => new) t) ref

theorem partialInv_rel {αH αL βH βL : Type} [Nonempty αH] [Nonempty αL] [Nonempty βH]
    {e : αH → αL} {fH : αH → βH} {fL : αL → βL} {bH : βH} {bL : βL}
    (hiff : ∀ aH, fH aH = bH ↔ fL (e aH) = bL)
    (he_inj : ∀ a1 a2, fH a1 = bH → fH a2 = bH → e a1 = e a2 → a1 = a2)
    (hsurj : ∀ aL, fL aL = bL → ∃ aH, aL = e aH) :
    OptRel (FunRel e) (Lib.partial_inv fH bH) (Fl4Spec.partialInv fL bL) := by
  rw [optRel_funRel]
  unfold Lib.partial_inv Fl4Spec.partialInv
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
    unfold Fl4Spec.The holThe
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
    OptRel (FunRel e) (Lib.partial_inv fH koH) (Fl4Spec.partialInv fL (embKernelObject koH)) :=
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
      (KHeap_A.get_simple_ko fH ptr) (Fl4Spec.getSimpleKo fL ptr) := by
  unfold KHeap_A.get_simple_ko Fl4Spec.getSimpleKo
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  have hst : holMember (Structures_A.a_type koH)
      (holInsert Structures_A.a_type_T.AEndpoint
        (holInsert Structures_A.a_type_T.ANTFN
          (holInsert Structures_A.a_type_T.AReply HolCompleteLattice.holBot))) = true ↔
      Fl4Spec.isSimpleType (embKernelObject koH) := by
    simpa [KHeap_A.is_simple_type, HolCompleteLattice.holBot] using isSimpleType_iff koH
  refine mrel_kbind (mrel_assert hst) ?_
  have hpi := partialInv_ko_rel he_inj hfH_inj hf hsurj koH
  cases hH : Lib.partial_inv fH koH <;>
    cases hL : Fl4Spec.partialInv fL (embKernelObject koH) <;>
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
      (KHeap_A.set_simple_ko fH ptr v) (Fl4Spec.setSimpleKo fL ptr (e v)) := by
  unfold KHeap_A.set_simple_ko Fl4Spec.setSimpleKo
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  have hst : holMember (Structures_A.a_type koH)
      (holInsert Structures_A.a_type_T.AEndpoint
        (holInsert Structures_A.a_type_T.ANTFN
          (holInsert Structures_A.a_type_T.AReply HolCompleteLattice.holBot))) = true ↔
      Fl4Spec.isSimpleType (embKernelObject koH) := by
    simpa [KHeap_A.is_simple_type, HolCompleteLattice.holBot] using isSimpleType_iff koH
  refine mrel_kbind (mrel_assert hst) ?_
  have hne : holNot (holEq (Lib.partial_inv fH koH) none) = true ↔
      Fl4Spec.partialInv fL (embKernelObject koH) ≠ none := by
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
      (KHeap_A.get_endpoint ptr) (Fl4Spec.getEndpoint ptr) := by
  unfold KHeap_A.get_endpoint Fl4Spec.getEndpoint
  exact getSimpleKo_equiv embEndpoint_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setEndpoint_equiv (ptr : ObjRef) (ep : Structures_A.endpoint) :
    MRel SR Eq
      (KHeap_A.set_endpoint ptr ep) (Fl4Spec.setEndpoint ptr (embEndpoint ep)) := by
  unfold KHeap_A.set_endpoint Fl4Spec.setEndpoint
  exact setSimpleKo_equiv embEndpoint_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr ep

theorem getNotification_equiv (ptr : ObjRef) :
    MRel SR (FunRel embNotification)
      (KHeap_A.get_notification ptr) (Fl4Spec.getNotification ptr) := by
  unfold KHeap_A.get_notification Fl4Spec.getNotification
  exact getSimpleKo_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setNotification_equiv (ptr : ObjRef) (ntfn : Structures_A.notification) :
    MRel SR Eq
      (KHeap_A.set_notification ptr ntfn) (Fl4Spec.setNotification ptr (embNotification ntfn)) := by
  unfold KHeap_A.set_notification Fl4Spec.setNotification
  exact setSimpleKo_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr ntfn

theorem getReply_equiv (ptr : ObjRef) :
    MRel SR (FunRel embReply)
      (KHeap_A.get_reply ptr) (Fl4Spec.getReply ptr) := by
  unfold KHeap_A.get_reply Fl4Spec.getReply
  exact getSimpleKo_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr

theorem setReply_equiv (ptr : ObjRef) (r : Structures_A.reply) :
    MRel SR Eq
      (KHeap_A.set_reply ptr r) (Fl4Spec.setReply ptr (embReply r)) := by
  unfold KHeap_A.set_reply Fl4Spec.setReply
  exact setSimpleKo_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) ptr r

theorem getReplyTcb_equiv (ptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_reply_tcb ptr) (Fl4Spec.getReplyTcb ptr) := by
  unfold KHeap_A.get_reply_tcb Fl4Spec.getReplyTcb
  exact mrel_liftM (fun rH rL hr => by subst hr; rfl) (getReply_equiv ptr)

theorem getIrqState_equiv (irq : BitVec 8) :
    MRel SR (FunRel embIrqState)
      (KHeap_A.get_irq_state irq) (Fl4Spec.getIrqState (embIrq irq)) := by
  unfold KHeap_A.get_irq_state Fl4Spec.getIrqState
  exact mrel_gets fun sH sL hs => hs.interruptStates_eq irq

theorem setIrqState_equiv (st : Structures_A.irq_state) (irq : BitVec 8) :
    MRel SR Eq
      (KHeap_A.set_irq_state st irq) (Fl4Spec.setIrqState (embIrqState st) (embIrq irq)) := by
  unfold KHeap_A.set_irq_state Fl4Spec.setIrqState
  refine mrel_kbind (mrel_modify fun sH sL hs => ?_) ?_
  · refine { hs with interruptStates_eq := fun i => ?_ }
    by_cases hi : i = irq
    · subst hi; simp [Structures_A.abstract_state.interrupt_states_update, Function.update, holFunUpd_eq]
    · simp [Structures_A.abstract_state.interrupt_states_update, Function.update, holFunUpd_eq, embIrq, hi, hs.interruptStates_eq i]
  · have hdec : holEq st Structures_A.irq_state.IRQInactive =
        decide (embIrqState st = IrqState.irqInactive) := by
      cases st <;> simp [embIrqState, holEq]
    rw [hdec]
    exact mrel_doMachineOp (maskInterrupt_equiv _ irq)

theorem getIrqSlot_equiv (irq : BitVec 8) :
    MRel SR Eq
      (KHeap_A.get_irq_slot irq) (Fl4Spec.getIrqSlot (embIrq irq)) := by
  unfold KHeap_A.get_irq_slot Fl4Spec.getIrqSlot
  exact mrel_gets fun sH sL hs => by simp [hs.interruptIrqNode_eq]

theorem readSchedContext_equiv (ptr : ObjRef) :
    LookupRel SR (FunRel embSchedContext)
      (KHeap_A.read_sched_context ptr) (Fl4Spec.readSchedContext ptr) := by
  unfold KHeap_A.read_sched_context Fl4Spec.readSchedContext
  refine lookup_bind (readObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  cases koH with
  | SchedContext sc n => exact lookup_oreturn rfl
  | _ => exact lookup_ofail

theorem getSchedContext_equiv (ptr : ObjRef) :
    MRel SR (FunRel embSchedContext)
      (KHeap_A.get_sched_context ptr) (Fl4Spec.getSchedContext ptr) := by
  unfold KHeap_A.get_sched_context Fl4Spec.getSchedContext
  refine mrel_bind (getObject_equiv ptr) fun koH koL hko => ?_
  subst hko
  cases koH with
  | SchedContext sc n => exact mrel_return rfl
  | _ => exact mrel_fail

theorem readScObjRef_equiv
    {fH : Structures_A.sched_context → Option ObjRef} {fL : SchedContext → Option ObjRef}
    (hf : ∀ sc, fL (embSchedContext sc) = fH sc) (ref : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_obj_ref fH ref) (Fl4Spec.readScObjRef fL ref) := by
  unfold KHeap_A.read_sc_obj_ref Fl4Spec.readScObjRef holOLiftM Lookup.oliftM
  exact lookup_bind (readSchedContext_equiv ref) fun scH scL hsc => by
    subst hsc; exact lookup_oreturn (hf scH).symm

theorem getScObjRef_equiv
    {fH : Structures_A.sched_context → Option ObjRef} {fL : SchedContext → Option ObjRef}
    (hf : ∀ sc, fL (embSchedContext sc) = fH sc) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_obj_ref fH ref) (Fl4Spec.getScObjRef fL ref) := by
  unfold KHeap_A.get_sc_obj_ref Fl4Spec.getScObjRef
  exact mrel_bind (getSchedContext_equiv ref) fun scH scL hsc => by
    subst hsc; exact mrel_return (hf scH).symm

theorem setSchedContext_equiv (ptr : ObjRef) (sc : Structures_A.sched_context) (n : Nat) :
    MRel SR Eq
      (KHeap_A.set_sched_context ptr sc n)
      (Fl4Spec.setSchedContext ptr (embSchedContext sc) n) :=
  setObject_equiv ptr (.SchedContext sc n)

theorem updateSchedContext_equiv
    {fH : Structures_A.sched_context → Structures_A.sched_context}
    {fL : SchedContext → SchedContext}
    (hf : ∀ sc, fL (embSchedContext sc) = embSchedContext (fH sc)) (ptr : ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sched_context ptr fH) (Fl4Spec.updateSchedContext ptr fL) := by
  unfold KHeap_A.update_sched_context Fl4Spec.updateSchedContext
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
      (KHeap_A.set_sc_obj_ref fH ref new) (Fl4Spec.setScObjRef fL ref new) :=
  updateSchedContext_equiv (fun sc => hf (fun _ => new) sc) ref

theorem readScActive_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_active scPtr) (Fl4Spec.readScActive scPtr) := by
  unfold KHeap_A.read_sc_active Fl4Spec.readScActive
  exact lookup_bind (readSchedContext_equiv scPtr) fun scH scL hsc => by
    subst hsc; exact lookup_oreturn (scActive_eq scH).symm

theorem getScActive_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_active scPtr) (Fl4Spec.getScActive scPtr) :=
  mrel_getsThe (readScActive_equiv scPtr)

theorem inReleaseQueue_eq {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (t : ObjRef) :
    Fl4Spec.inReleaseQueue t sL = KHeap_A.in_release_queue t sH := by
  unfold Fl4Spec.inReleaseQueue KHeap_A.in_release_queue
  rw [hs.releaseQueue_eq]
  apply Bool.eq_iff_iff.mpr
  rw [holMember_eq_true, holListSet_eq]
  change decide (t ∈ sH.release_queue) = true ↔ t ∈ sH.release_queue
  by_cases h : t ∈ sH.release_queue <;> simp [h]

theorem schedulable_eq {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (t : ObjRef) :
    Fl4Spec.schedulable t sL = KHeap_A.schedulable t sH := by
  unfold Fl4Spec.schedulable KHeap_A.schedulable
  have h1 : Fl4Spec.optPred (fun st => Fl4Spec.runnable st = true)
      (Fl4Spec.optMapSome (Fl4Spec.tcbsOf sL) Tcb.tcbState) t ↔
      holOptPred Structures_A.runnable
        (holOptMap (KHeap_A.tcbs_of_kh sH.kheap) (fun tcb => some tcb.tcb_state)) t = true := by
    have htc := tcbsOf_eq hs t
    unfold KHeap_A.tcbs_of at htc
    unfold Fl4Spec.optPred holOptPred Fl4Spec.optMapSome Fl4Spec.optMap holOptMap
    rw [htc]
    cases KHeap_A.tcbs_of_kh sH.kheap t with
    | none => simp
    | some tcb => simp [embTcb, runnable_eq]
  have h2 : Fl4Spec.optPred (fun sc => Fl4Spec.scActive sc = true)
      (Fl4Spec.optMap (Fl4Spec.optMap (Fl4Spec.tcbsOf sL) Tcb.tcbSchedContext)
        (Fl4Spec.scsOf sL)) t ↔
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
    Fl4Spec.ctSchedulable sL = KHeap_A.ct_schedulable sH := by
  unfold Fl4Spec.ctSchedulable KHeap_A.ct_schedulable
  rw [hs.curThread_eq]
  exact schedulable_eq hs sH.cur_thread

theorem getRefills_equiv (scPtr : ObjRef) :
    MRel SR (ListRel (FunRel embRefill))
      (KHeap_A.get_refills scPtr) (Fl4Spec.getRefills scPtr) := by
  unfold KHeap_A.get_refills Fl4Spec.getRefills
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  exact mrel_return ((listRel_funRel embRefill _ _).mpr rfl)

theorem readRefillHead_equiv (scPtr : ObjRef) :
    LookupRel SR (FunRel embRefill)
      (KHeap_A.read_refill_head scPtr) (Fl4Spec.readRefillHead scPtr) := by
  unfold KHeap_A.read_refill_head Fl4Spec.readRefillHead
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
      (KHeap_A.get_refill_head scPtr) (Fl4Spec.getRefillHead scPtr) :=
  mrel_getsThe (readRefillHead_equiv scPtr)

theorem readRefillTail_equiv (scPtr : ObjRef) :
    LookupRel SR (FunRel embRefill)
      (KHeap_A.read_refill_tail scPtr) (Fl4Spec.readRefillTail scPtr) := by
  unfold KHeap_A.read_refill_tail Fl4Spec.readRefillTail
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
      (KHeap_A.get_refill_tail scPtr) (Fl4Spec.getRefillTail scPtr) :=
  mrel_getsThe (readRefillTail_equiv scPtr)

theorem readScRefillCapacity_equiv (scPtr : ObjRef) (usage : Ticks) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_capacity scPtr usage)
      (Fl4Spec.readScRefillCapacity scPtr usage) := by
  unfold KHeap_A.read_sc_refill_capacity Fl4Spec.readScRefillCapacity
  exact lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => by
    subst hr; exact lookup_oreturn (refillCapacity_eq usage rH).symm

theorem getScRefillCapacity_equiv (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_capacity scPtr usage)
      (Fl4Spec.getScRefillCapacity scPtr usage) :=
  mrel_getsThe (readScRefillCapacity_equiv scPtr usage)

theorem readScRefillSufficient_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_sufficient scPtr usage)
      (Fl4Spec.readScRefillSufficient scPtr usage) := by
  unfold KHeap_A.read_sc_refill_sufficient Fl4Spec.readScRefillSufficient
  exact lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => by
    subst hr; exact lookup_oreturn (refillSufficient_eq hop usage rH).symm

theorem getScRefillSufficient_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) (usage : Ticks) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_sufficient scPtr usage)
      (Fl4Spec.getScRefillSufficient scPtr usage) :=
  mrel_getsThe (readScRefillSufficient_equiv hop scPtr usage)

theorem readScRefillReady_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_refill_ready scPtr) (Fl4Spec.readScRefillReady scPtr) := by
  unfold KHeap_A.read_sc_refill_ready Fl4Spec.readScRefillReady
  refine lookup_bind (readRefillHead_equiv scPtr) fun rH rL hr => ?_
  subst hr
  refine lookup_bind (Ra := Eq) (fun sH sL hs => by simp [holAsks, Lookup.asks, OptRel, hs.curTime_eq]) ?_
  intro ctH ctL hct
  subst hct
  exact lookup_oreturn (refillReady'_eq 0 ctH rH).symm

theorem getScRefillReady_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_refill_ready scPtr) (Fl4Spec.getScRefillReady scPtr) :=
  mrel_getsThe (readScRefillReady_equiv scPtr)

theorem readScReleased_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (KHeap_A.read_sc_released scPtr) (Fl4Spec.readScReleased scPtr) := by
  unfold KHeap_A.read_sc_released Fl4Spec.readScReleased
  refine lookup_bind (readScActive_equiv scPtr) fun aH aL ha => ?_
  subst ha
  cases aH with
  | true => exact readScRefillReady_equiv scPtr
  | false => exact lookup_oreturn rfl

theorem getScReleased_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sc_released scPtr) (Fl4Spec.getScReleased scPtr) :=
  mrel_getsThe (readScReleased_equiv scPtr)

theorem getTcbQueue_equiv (d : Domain) (prio : Priority) :
    MRel SR Eq
      (KHeap_A.get_tcb_queue d prio) (Fl4Spec.getTcbQueue d prio) := by
  unfold KHeap_A.get_tcb_queue Fl4Spec.getTcbQueue
  exact mrel_bind (mrel_gets fun _ _ hs => hs.readyQueues_eq.symm) fun qH qL hq => by
    subst hq; exact mrel_return rfl

theorem setTcbQueue_equiv (d : Domain) (prio : Priority) (q : ReadyQueue) :
    MRel SR Eq
      (KHeap_A.set_tcb_queue d prio q) (Fl4Spec.setTcbQueue d prio q) := by
  unfold KHeap_A.set_tcb_queue Fl4Spec.setTcbQueue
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
      (KHeap_A.tcb_sched_action actH thread) (Fl4Spec.tcbSchedAction actL thread) := by
  unfold KHeap_A.tcb_sched_action Fl4Spec.tcbSchedAction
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
      (KHeap_A.is_blocked thread) (Fl4Spec.isBlocked thread) := by
  unfold KHeap_A.is_blocked Fl4Spec.isBlocked
  exact mrel_liftM (fun tsH tsL hts => by subst hts; exact (ipcQueuedThreadState_eq tsH).symm)
    (getThreadState_equiv thread)

theorem setReleaseQueue_equiv (q : List ObjRef) :
    MRel SR Eq
      (KHeap_A.set_release_queue q) (Fl4Spec.setReleaseQueue q) := by
  unfold KHeap_A.set_release_queue Fl4Spec.setReleaseQueue
  exact mrel_modify fun _ _ hs => { hs with releaseQueue_eq := rfl }

theorem tcbReleaseRemove_equiv (tcbPtr : ObjRef) :
    MRel SR Eq
      (KHeap_A.tcb_release_remove tcbPtr) (Fl4Spec.tcbReleaseRemove tcbPtr) := by
  unfold KHeap_A.tcb_release_remove Fl4Spec.tcbReleaseRemove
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
      (Fl4Spec.setSchedulerAction (embSchedulerAction act)) := by
  unfold KHeap_A.set_scheduler_action Fl4Spec.setSchedulerAction
  exact mrel_modify fun _ _ hs => { hs with schedulerAction_eq := rfl }

theorem threadSetPriority_equiv (tptr : ObjRef) (prio : Priority) :
    MRel SR Eq
      (KHeap_A.thread_set_priority tptr prio) (Fl4Spec.threadSetPriority tptr prio) :=
  threadSet_equiv (fun _ => rfl) tptr

theorem threadSetDomain_equiv (tptr : ObjRef) (d : Domain) :
    MRel SR Eq
      (KHeap_A.thread_set_domain tptr d) (Fl4Spec.threadSetDomain tptr d) :=
  threadSet_equiv (fun _ => rfl) tptr

theorem rescheduleRequired_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      KHeap_A.reschedule_required Fl4Spec.rescheduleRequired := by
  unfold KHeap_A.reschedule_required Fl4Spec.rescheduleRequired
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
      (KHeap_A.possible_switch_to target) (Fl4Spec.possibleSwitchTo target) := by
  unfold KHeap_A.possible_switch_to Fl4Spec.possibleSwitchTo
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
      (KHeap_A.schedule_tcb tcbPtr) (Fl4Spec.scheduleTcb tcbPtr) := by
  unfold KHeap_A.schedule_tcb Fl4Spec.scheduleTcb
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
      (KHeap_A.set_thread_state_act tcbPtr) (Fl4Spec.setThreadStateAct tcbPtr) := by
  unfold KHeap_A.set_thread_state_act Fl4Spec.setThreadStateAct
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
      (KHeap_A.set_thread_state ref ts) (Fl4Spec.setThreadState ref (embThreadState ts)) := by
  unfold KHeap_A.set_thread_state Fl4Spec.setThreadState
  exact mrel_kbind (threadSet_equiv (fun _ => rfl) ref) (setThreadStateAct_equiv ref)

theorem setMcpriority_equiv (ref : ObjRef) (mcp : Priority) :
    MRel SR Eq
      (KHeap_A.set_mcpriority ref mcp) (Fl4Spec.setMcpriority ref mcp) :=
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
      (KHeap_A.get_sk_obj_ref CH fH ref) (Fl4Spec.getSkObjRef CL fL ref) := by
  unfold KHeap_A.get_sk_obj_ref Fl4Spec.getSkObjRef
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
      (KHeap_A.update_sk_obj_ref CH fH ref new) (Fl4Spec.updateSkObjRef CL fL ref new) := by
  unfold KHeap_A.update_sk_obj_ref Fl4Spec.updateSkObjRef
  refine mrel_bind (getSimpleKo_equiv he_inj hC_inj hC hsurj ref) fun aH aL ha => ?_
  subst ha
  rw [hf (fun _ => new) aH]
  exact setSimpleKo_equiv he_inj hC_inj hC hsurj ref (fH (fun _ => new) aH)

theorem getNtfnObjRef_equiv
    {fH : Structures_A.notification → Option ObjRef} {fL : Notification → Option ObjRef}
    (hf : ∀ n, fL (embNotification n) = fH n) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sk_obj_ref .Notification fH ref) (Fl4Spec.getNtfnObjRef fL ref) :=
  getSkObjRef_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref

theorem setNtfnObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.notification → Structures_A.notification}
    {fL : (Option ObjRef → Option ObjRef) → Notification → Notification}
    (hf : ∀ g n, fL g (embNotification n) = embNotification (fH g n))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sk_obj_ref .Notification fH ref new)
      (Fl4Spec.setNtfnObjRef fL ref new) :=
  updateSkObjRef_equiv embNotification_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref new

theorem getReplyObjRef_equiv
    {fH : Structures_A.reply → Option ObjRef} {fL : Reply → Option ObjRef}
    (hf : ∀ r, fL (embReply r) = fH r) (ref : ObjRef) :
    MRel SR Eq
      (KHeap_A.get_sk_obj_ref .Reply fH ref) (Fl4Spec.getReplyObjRef fL ref) :=
  getSkObjRef_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref

theorem setReplyObjRef_equiv
    {fH : (Option ObjRef → Option ObjRef) → Structures_A.reply → Structures_A.reply}
    {fL : (Option ObjRef → Option ObjRef) → Reply → Reply}
    (hf : ∀ g r, fL g (embReply r) = embReply (fH g r))
    (ref : ObjRef) (new : Option ObjRef) :
    MRel SR Eq
      (KHeap_A.update_sk_obj_ref .Reply fH ref new)
      (Fl4Spec.setReplyObjRef fL ref new) :=
  updateSkObjRef_equiv embReply_injective (fun _ _ h => by injection h) (fun _ => rfl)
    (fun ko aL h => by cases ko <;> simp [embKernelObject] at h; exact ⟨_, h, rfl⟩) hf ref new

theorem isIrqActive_equiv (irq : BitVec 8) :
    MRel SR Eq
      (KHeap_A.is_irq_active irq) (Fl4Spec.isIrqActive (embIrq irq)) := by
  unfold KHeap_A.is_irq_active Fl4Spec.isIrqActive
  refine mrel_liftM (fun sH sL hs => ?_) (getIrqState_equiv irq)
  subst hs
  cases sH <;> simp [embIrqState, holNot, holEq]

theorem setFlags_equiv (ref : ObjRef) (flags : Set Structs_B.tcb_flag) :
    MRel SR Eq
      (KHeap_A.set_flags ref flags) (Fl4Spec.setFlags ref (embTcbFlags flags)) :=
  threadSet_equiv (fun _ => rfl) ref

theorem asUser_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : HolNonDet MachineOps.user_context αH} {fL : UserMonad αL}
    (hf : MRel (FunRel embUserContext) Ra fH fL) (tptr : ObjRef) :
    MRel SR Ra
      (KHeap_A.as_user tptr fH) (Fl4Spec.asUser tptr fL) := by
  unfold KHeap_A.as_user Fl4Spec.asUser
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
      (KHeap_A.throw_on_false eH fH) (Fl4Spec.throwOnFalse eL fL) := by
  unfold KHeap_A.throw_on_false Fl4Spec.throwOnFalse
  exact mrele_bindE (mrele_liftE hf) fun vH vL hv => by
    subst hv; exact mrele_unlessE Iff.rfl fun _ => mrele_throwError he

end KHeapMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH]
variable {ExstRel : ZH → ZL → Prop}

theorem isCurDomainExpired_eq (hc : ConfigRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : StateRel RestRel ExstRel sH sL) :
    Fl4Spec.isCurDomainExpired sL = KHeap_A.is_cur_domain_expired sH := by
  unfold Fl4Spec.isCurDomainExpired KHeap_A.is_cur_domain_expired
  rw [show Fl4Spec.numDomains = Kernel_Config.numDomains from hc.numDomains_eq, hs.domainTime_eq]
  apply Bool.eq_iff_iff.mpr
  simp [holLt_eq_true, HolOrd.ltVal, HolOne.oneVal, HolZero.zeroVal]

theorem updateTimeStamp_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel (StateRel RestRel ExstRel) Eq
      KHeap_A.update_time_stamp Fl4Spec.updateTimeStamp := by
  unfold KHeap_A.update_time_stamp Fl4Spec.updateTimeStamp
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curTime_eq.symm) fun ptH ptL hpt => ?_
  subst hpt
  refine mrel_bind (mrel_doMachineOp (getCurrentTime_equiv hop)) fun ctH ctL hct => ?_
  subst hct
  refine mrel_bind (mrel_return (aH := ctH - ptH) rfl) fun cH cL hcost => ?_
  subst hcost
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with curTime_eq := rfl }) ?_
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with consumedTime_eq := ?_ }) ?_
  · simp [Structures_A.abstract_state.consumed_time_update, hs.consumedTime_eq, HolAdd.addVal]
  refine mrel_bind (mrel_gets fun _ _ hs => hs.domainTime_eq.symm) fun dtH dtL hdt => ?_
  subst hdt
  refine mrel_when (by
    simp [show Fl4Spec.numDomains = Kernel_Config.numDomains from hc.numDomains_eq,
      holLt_eq_true, HolOrd.ltVal, HolOne.oneVal]) fun _ => ?_
  refine mrel_if (by simp [holLe_eq_true, HolOrd.leVal, HolAdd.addVal, minBudget_eq hop])
    (fun _ => mrel_modify fun _ _ hs => { hs with domainTime_eq := rfl })
    (fun _ => mrel_modify fun _ _ hs => { hs with domainTime_eq := rfl })

variable [StateExt ZL] [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem preemptionPoint_equiv (hcfg : ConfigRel) (hop : OpaqueRel RestRel) :
    MRelE SR Eq Eq
      KHeap_A.preemption_point Fl4Spec.preemptionPoint := by
  unfold KHeap_A.preemption_point Fl4Spec.preemptionPoint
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
      cases h2 : Fl4Spec.readScRefillSufficient scH cH sL <;>
      simp [h1, h2, OptRel] at h ⊢
    exact h
  subst hsf
  subst ho
  exact mrele_whenE (by simp [holDisj_eq_true, holNot_eq_true, holConj_eq_true, holEq_eq_true])
    fun _ => mrele_throwError rfl


end

end L4vRefX64.Equiv.KHeap
