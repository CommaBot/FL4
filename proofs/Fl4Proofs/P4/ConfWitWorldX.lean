/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0, the witness world**.
`xww_pasRefined`: for a policy whose every label has every authority over itself, a state in which each object and cap refers only to
its own label is `PasRefined` (all 16 `StateObjsToPolicy` constructors, the ASID, IRQ and I/O port edges).
`σX q`: each of `lo` and `hi` has a thread bound to a context, a notification and a VCPU; the idle addresses are empty; `q` is the hidden
thread's priority. `σXi q` adds a non-runnable idle thread and context (labelled `hi`, so its domain is `xwp_hiD`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitPolX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type} {L : Type}

/-- An object at `p` refers only to `p`'s label, and a thread's domain carries it. -/
def xww_ObjL (aag : PASX L) (p : ObjRef) : KernelObject → Prop
  | .tcb t => aag.objAbs p ∈ aag.domainAbs t.tcbDomain ∧ (∀ x ∈ tcbStToAuth t.tcbState, aag.objAbs x.1 = aag.objAbs p) ∧
      (∀ n, t.tcbBoundNotification = some n → aag.objAbs n = aag.objAbs p) ∧
      (∀ s, t.tcbSchedContext = some s → aag.objAbs s = aag.objAbs p) ∧
      (∀ ep r pl, t.tcbState = .blockedOnReceive ep (some r) pl → aag.objAbs r = aag.objAbs p)
  | .schedContext sc _ => (∀ t, sc.scTcb = some t → aag.objAbs t = aag.objAbs p) ∧
      (∀ r ∈ sc.scReplies, aag.objAbs r = aag.objAbs p) ∧ (∀ t, sc.scYieldFrom = some t → aag.objAbs t = aag.objAbs p)
  | .notification n => ∀ s, n.ntfnSc = some s → aag.objAbs s = aag.objAbs p
  | .reply r => ∀ t, r.replyTcb = some t → aag.objAbs t = aag.objAbs p
  | .archObj (.vcpu v) => ∀ t, v.tcb = some t → aag.objAbs t = aag.objAbs p
  | _ => True

/-- A cap held at `src` reaches only `src`'s label, and is no Grant reply cap. -/
structure xww_CapL [HasIoAbs L] (aag : PASX L) (src : ObjRef) (c : Cap) : Prop where
  obj : ∀ q ∈ objRefsAc c, aag.objAbs q = aag.objAbs src
  ut : ∀ q ∈ untypedRange c, aag.objAbs q = aag.objAbs src
  reply : ∀ r rr, c = .replyCap r rr → aag.objAbs r = aag.objAbs src ∧ Rights.allowGrant ∉ rr
  irq : ∀ i ∈ capIrqsControlled c, aag.irqAbs i = aag.objAbs src
  asid : ∀ a, c = .archObjectCap a → ∀ x ∈ acapAsid a, aag.asidAbs x = aag.objAbs src
  port : ∀ f l o, c = .archObjectCap (.ioPortCap f l o) → ∀ p, f ≤ p → p ≤ l → HasIoAbs.ioAbs p = aag.objAbs src
  ctl : c = .archObjectCap .ioPortControlCap → ∀ p : IoPort, HasIoAbs.ioAbs p = aag.objAbs src

/-- The same-label conditions on a whole state. -/
structure xww_Local [HasIoAbs L] (aag : PASX L) (σ : State Z) : Prop where
  wf : aag.PolicyWf
  refl : ∀ l a, (l, a, l) ∈ aag.policy
  irqN : ∀ i, aag.objAbs (σ.interruptIrqNode i) = aag.irqAbs i
  obj : ∀ p ko, σ.kheap p = some ko → xww_ObjL aag p ko
  cap : ∀ sl c, capsOfState σ sl = some c → xww_CapL aag sl.1 c
  cdt : ∀ s s', σ.cdt s' = some s → aag.objAbs s'.1 = aag.objAbs s.1
  pool : ∀ asid pp, σ.archState.x64AsidTable (asidHighBitsOf asid) = some pp → aag.asidAbs asid = aag.objAbs pp ∧
    ∀ f root, σ.kheap pp = some (.archObj (.asidPool f)) → nativeAsidRoot (f (asidLowBitsOf asid)) = some root →
      aag.objAbs root = aag.asidAbs asid
  vs : ∀ p, ∀ x ∈ stateVrefs σ p, aag.objAbs x.1 = aag.objAbs p

/-- **Locality gives `PasRefined`.** -/
theorem xww_pasRefined [HasIoAbs L] {aag : PASX L} {σ : State Z} (h : xww_Local aag σ) : PasRefined aag σ := by
  have e : ∀ {x y : ObjRef} {a : Auth}, aag.objAbs y = aag.objAbs x → (aag.objAbs x, a, aag.objAbs y) ∈ aag.policy :=
    fun q => by rw [q]; exact h.refl _ _
  have vc : ∀ {v t : ObjRef}, (∃ st, vcpuAt σ v = some st ∧ st.tcb = some t) → aag.objAbs t = aag.objAbs v := by
    rintro v t ⟨st, hv, ht⟩
    unfold vcpuAt at hv
    split at hv
    · rename_i w hk
      obtain rfl := Option.some.inj hv
      exact h.obj v _ hk t ht
    · cases hv
  refine
    { wf := h.wf, irqMap := h.irqN, domMap := fun p t hk => (h.obj p _ hk).1, objs := fun x a y q => ?_, asids := fun l a l' q => ?_,
      irqs := fun l a l' q => ?_, replyCapLabel := fun sl r rr hc => (((h.cap sl _ hc).reply r rr rfl).1).symm,
      recvReplyLabel := fun t x ep r pl hk hs => ((h.obj t _ hk).2.2.2.2 ep r pl hs).symm,
      replyGrantLabel := fun sl r rr hc hg => absurd hg ((h.cap sl _ hc).reply r rr rfl).2, io := fun l a l' q => ?_ }
  · cases q with
    | caps ptr cap oref a h1 h2 _ => exact e ((h.cap ptr cap h1).obj _ h2)
    | untyped ptr cap oref h1 h2 => exact e ((h.cap ptr cap h1).ut _ h2)
    | threadSt o o' st a h1 h2 =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h1
      exact e ((h.obj _ _ (kheap_of_tcbOf ht)).2.1 (_, _) h2)
    | bound o o' a h1 _ =>
      obtain ⟨t, ht, hb⟩ := h1
      exact e ((h.obj _ _ (kheap_of_tcbOf ht)).2.2.1 _ hb)
    | cdt s s' h1 => exact e (h.cdt s s' h1)
    | cdtDel s s' h1 => exact e (h.cdt s s' h1)
    | hrefTcb t v h1 => exact e (vc h1).symm
    | hrefVcpu v t h1 => exact e (vc h1)
    | scTcb sc t h1 =>
      obtain ⟨s, n, hk, ht⟩ := h1
      exact e ((h.obj _ _ hk).1 _ ht)
    | tcbSc t sc h1 =>
      obtain ⟨x, hx, hs⟩ := h1
      exact e ((h.obj _ _ (kheap_of_tcbOf hx)).2.2.2.1 _ hs).symm
    | ntfnSc n sc h1 =>
      obtain ⟨x, hk, hs⟩ := h1
      exact e (h.obj _ _ hk _ hs)
    | replyCapTcb ptr r t a h1 =>
      obtain ⟨rr, hc, -, rep, hk, ht⟩ := h1
      exact e ((h.obj r _ hk _ ht).trans ((h.cap ptr _ hc).reply r rr rfl).1)
    | scReply sc r h1 =>
      obtain ⟨s, n, hk, hr⟩ := h1
      exact e ((h.obj _ _ hk).2.1 _ hr)
    | replyTcb r t h1 =>
      obtain ⟨x, hk, ht⟩ := h1
      exact e (h.obj _ _ hk _ ht)
    | scYieldFrom sc t h1 =>
      obtain ⟨s, n, hk, ht⟩ := h1
      exact e ((h.obj _ _ hk).2.2 _ ht)
    | vref p p' a h1 => exact e (h.vs _ (_, _) h1)
  · cases q with
    | asid ptr a x h1 h2 => rw [(h.cap ptr _ h1).asid a rfl x h2]; exact h.refl _ _
    | pool x pp h1 _ => rw [(h.pool x pp h1).1]; exact h.refl _ _
    | lookup x pp root h1 h2 =>
      obtain ⟨f, hk, hn⟩ := h2
      rw [(h.pool x pp h1).2 f root hk hn]; exact h.refl _ _
  · cases q with
    | controlled ptr cap i h1 h2 => rw [(h.cap ptr cap h1).irq i h2]; exact h.refl _ _
  · cases q with
    | port ptr f l o p h1 h2 h3 => rw [(h.cap ptr _ h1).port f l o rfl p h2 h3]; exact h.refl _ _
    | ctl ptr p h1 => rw [(h.cap ptr _ h1).ctl rfl p]; exact h.refl _ _

/-- The IRQ node of every interrupt in the witness states: a free address of the subject's label. -/
def xww_irqN : ObjRef := 0xC00000#64

def xww_tcb (d : Domain) (n s : ObjRef) (q : Priority) : Tcb :=
  { defaultTcb d with tcbState := .running, tcbBoundNotification := some n, tcbSchedContext := some s, tcbPriority := q }
def xww_sc (t : ObjRef) : SchedContext := { defaultSchedContext with scTcb := some t }
def xww_ntfn (t : ObjRef) : Notification := { defaultNotification with ntfnBoundTcb := some t }
def xww_vcpu (t : ObjRef) : VcpuState := { VcpuState.blank with tcb := some t }

def xww_objs (q : Priority) : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)), (xwp_s1, .schedContext (xww_sc xwp_t1) 0),
   (xwp_n1, .notification (xww_ntfn xwp_t1)), (xwp_v1, .archObj (.vcpu (xww_vcpu xwp_t1))),
   (xwp_t2, .tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)), (xwp_s2, .schedContext (xww_sc xwp_t2) 0),
   (xwp_n2, .notification (xww_ntfn xwp_t2)), (xwp_v2, .archObj (.vcpu (xww_vcpu xwp_t2)))]

/-- A non-runnable idle thread and its context. -/
def xww_idleTcb : Tcb := { defaultTcb xwp_hiD with tcbState := .idleThreadState, tcbSchedContext := some idleScPtr }
def xww_idleObjs : List (ObjRef × KernelObject) :=
  [(idleThreadPtr, .tcb xww_idleTcb), (idleScPtr, .schedContext (xww_sc idleThreadPtr) 0)]

/-- A state over an object table: thread `xwp_t1` current in `xwp_loD`, no CDT, the initial arch state. -/
def xww_state [StateExt Z] (objs : List (ObjRef × KernelObject)) : State Z :=
  { (initASt : State Z) with
    kheap := fun p => objs.lookup p, cdt := fun _ => none, interruptIrqNode := fun _ => xww_irqN,
    curThread := xwp_t1, curSc := xwp_s1, curDomain := xwp_loD, archState := initArchState }

def σX [StateExt Z] (q : Priority) : State Z := xww_state (xww_objs q)
def σXi [StateExt Z] (q : Priority) : State Z := xww_state (xww_objs q ++ xww_idleObjs)

/-! ### The witness states are local -/

theorem xww_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} : ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: t, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (xww_mem h)

/-- No CNode, and every cap slot of a thread is empty. -/
def xww_Clean : KernelObject → Prop
  | .cnode _ _ => False
  | .tcb t => t.tcbCtable = .nullCap ∧ t.tcbVtable = .nullCap ∧ t.tcbIpcframe = .nullCap ∧ t.tcbFaultHandler = .nullCap ∧
      t.tcbTimeoutHandler = .nullCap ∧ t.tcbEpt = .nullCap
  | _ => True

theorem xww_cleanCap {ko : KernelObject} {i : CnodeIndex} {c : Cap} (h : xww_Clean ko) (e : capOf ko i = some c) :
    c = .nullCap := by
  cases ko with
  | cnode _ _ => exact h.elim
  | tcb t =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    simp only [capOf, tcbCnodeMap, Function.update_apply] at e
    split_ifs at e <;> simp_all
  | _ => cases e

theorem xww_local [StateExt Z] (objs : List (ObjRef × KernelObject))
    (ho : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2) : xww_Local wAagSX (xww_state (Z := Z) objs) := by
  refine
    { wf := xwp_wf, refl := fun _ _ => rfl, irqN := fun _ => show wAagSX.objAbs xww_irqN = ExL.lo from xwp_lo (by decide),
      obj := fun p ko h => (ho _ (xww_mem h)).1, cap := fun sl c h => ?_, cdt := fun _ _ h => (by cases h),
      pool := fun _ _ h => (by cases h), vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk
      obtain rfl := xww_cleanCap (ho _ (xww_mem hk)).2 h
      constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
    · cases h
  · obtain ⟨_, r, -, -⟩ := h
    have none : ∀ q, ¬ VsReach (xww_state (Z := Z) objs) q := fun q r => by
      induction r with
      | pool _ _ _ h _ => cases h
      | root _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ ih => exact ih
    exact absurd r (none p)

theorem xww_objsOk (q : Priority) : ∀ x ∈ xww_objs q, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xwp_v1 = ExL.lo := xwp_lo (by decide)
  have b1 : wAagSX.objAbs xwp_t2 = ExL.hi := xwp_hi (by decide)
  have b2 : wAagSX.objAbs xwp_s2 = ExL.hi := xwp_hi (by decide)
  have b3 : wAagSX.objAbs xwp_n2 = ExL.hi := xwp_hi (by decide)
  have b4 : wAagSX.objAbs xwp_v2 = ExL.hi := xwp_hi (by decide)
  intro x hx
  simp only [xww_objs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xww_tcb, xww_sc, xww_ntfn, xww_vcpu, defaultTcb, defaultSchedContext, defaultNotification,
      VcpuState.blank, tcbStToAuth, xwp_domLo, xwp_domHi, a1, a2, a3, a4, b1, b2, b3, b4]

theorem xww_idleOk : ∀ x ∈ xww_idleObjs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  have i1 : wAagSX.objAbs idleThreadPtr = ExL.hi := xwp_hi (by simp [xwp_hiObjs])
  have i2 : wAagSX.objAbs idleScPtr = ExL.hi := xwp_hi (by simp [xwp_hiObjs])
  intro x hx
  simp only [xww_idleObjs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xww_idleTcb, xww_sc, defaultTcb, defaultSchedContext, tcbStToAuth, xwp_domHi, i1, i2]

theorem xww_refined [StateExt Z] (q : Priority) : PasRefined wAagSX (σX (Z := Z) q) :=
  xww_pasRefined (xww_local _ (xww_objsOk q))

theorem xww_refinedI [StateExt Z] (q : Priority) : PasRefined wAagSX (σXi (Z := Z) q) :=
  xww_pasRefined (xww_local _ (fun x hx => (List.mem_append.mp hx).elim (xww_objsOk q x) (xww_idleOk x)))

/-- The hidden thread's priority tells the two worlds apart. -/
theorem xww_ne [StateExt Z] {q q' : Priority} (h : q ≠ q') : σX (Z := Z) q ≠ σX q' ∧ σXi (Z := Z) q ≠ σXi q' := by
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact ⟨fun e => h (congrArg (fun s : State Z => f (s.kheap xwp_t2)) e),
    fun e => h (congrArg (fun s : State Z => f (s.kheap xwp_t2)) e)⟩

/-- The idle addresses hold the idle objects only in the `σXi` worlds. -/
theorem xww_idle [StateExt Z] (q : Priority) : (σX (Z := Z) q).kheap idleThreadPtr = none ∧
    (σXi (Z := Z) q).kheap idleThreadPtr = some (.tcb xww_idleTcb) ∧
    (σXi (Z := Z) q).kheap idleScPtr = some (.schedContext (xww_sc idleThreadPtr) 0) := ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
