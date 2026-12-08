/-
P4 (DESIGN.md §9), confidentiality **witness infrastructure: `PasRefined` for simple states.**

`SimpleSt σ`: a state with no capabilities, no CDT edges, no ASID pools, and only two kinds of objects: notifications without
scheduling context or bound thread, and default TCBs (no capabilities, no scheduling context) whose thread state is `running`,
`inactive` or `blockedOnNotification 0`. `pasRefined_simple`: such a state is `PasRefined` for a policy that allows the
`blockedOnNotification 0` edge (`hrecv`) and is well formed. Witnesses must be `PasRefined` before and after the step (Fable review of
C3a/e/g), and every concrete state of the C3 witnesses is of this shape.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitWake
import Fl4ProofsA64.P4.AcInvQA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- The shape of the witness states. -/
structure SimpleSt (σ : State Unit) : Prop where
  cdt : ∀ s, σ.cdt s = none
  irq : ∀ i, σ.interruptIrqNode i = 100
  asid : ∀ h, σ.archState.armAsidTable h = none
  shape : ∀ p ko, σ.kheap p = some ko →
    (∃ o, ko = .notification ⟨o, none, none⟩) ∨
    (∃ st, ko = .tcb { defaultTcb 0 with tcbState := st } ∧ (st = .running ∨ st = .inactive ∨ st = .blockedOnNotification 0))

namespace SimpleSt
variable {σ : State Unit}

theorem caps (S : SimpleSt σ) {ptr : CslotPtr} {cap : Cap} (h : capsOfState σ ptr = some cap) : cap = .nullCap := by
  unfold capsOfState at h
  cases hk : σ.kheap ptr.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨st, rfl, _⟩
    · exact absurd h (by simp [capOf])
    · exact tcbCnodeMap_null _ rfl rfl rfl rfl rfl rfl rfl h

theorem noVs (S : SimpleSt σ) {p : ObjRef} {sh : Nat} : ¬ VsReach σ p sh := by
  intro h
  induction h with
  | pool hi p f ht _ => rw [S.asid] at ht; cases ht
  | root pl sh r ko _ _ _ ih => exact ih
  | child q' sh ko e p _ _ _ _ _ _ ih => exact ih

theorem vrefs (S : SimpleSt σ) {p : ObjRef} : stateVrefs σ p = ∅ := by
  ext x
  simp only [stateVrefs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨sh, ko, hr, _⟩
  exact S.noVs hr

end SimpleSt

theorem SimpleSt.upd {σ : State Unit} (S : SimpleSt σ) (p : ObjRef) {ko : KernelObject}
    (hko : (∃ o, ko = .notification ⟨o, none, none⟩) ∨
      (∃ st, ko = .tcb { defaultTcb 0 with tcbState := st } ∧ (st = .running ∨ st = .inactive ∨ st = .blockedOnNotification 0))) :
    SimpleSt (updK σ p ko) where
  cdt := S.cdt
  irq := S.irq
  asid := S.asid
  shape := fun q k h => by
    rw [updK_kheap] at h
    by_cases e : q = p
    · subst e; rw [Function.update_self] at h; cases h; exact hko
    · rw [Function.update_of_ne e] at h; exact S.shape q k h

theorem SimpleSt.stsAct {σ : State Unit} (S : SimpleSt σ) (t : ObjRef) : SimpleSt (Fl4ProofsA64.P3.Notif.stsAct σ t) where
  cdt := fun s => by unfold Fl4ProofsA64.P3.Notif.stsAct; split_ifs <;> exact S.cdt s
  irq := fun i => by unfold Fl4ProofsA64.P3.Notif.stsAct; split_ifs <;> exact S.irq i
  asid := fun h => by unfold Fl4ProofsA64.P3.Notif.stsAct; split_ifs <;> exact S.asid h
  shape := fun p ko h => by rw [stsAct_kheap] at h; exact S.shape p ko h

theorem pasRefined_simple_gen {L : Type} (aag : PASA L) {σ : State Unit} (S : SimpleSt σ) (hwf : aag.PolicyWf)
    (hirq : ∀ i, aag.objAbs 100 = aag.irqAbs i) (hdom : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs 0)
    (hrecv : ∀ p, σ.kheap p = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) →
      (aag.objAbs p, Auth.receive, aag.objAbs 0) ∈ aag.policy) : PasRefined aag σ := by
  refine
    { wf := hwf
      irqMap := fun i => by rw [S.irq]; exact hirq i
      domMap := fun p t hk => ?_
      objs := ?_
      asids := ?_
      irqs := ?_
      replyCapLabel := fun sl r rr h => by have := S.caps h; cases this
      recvReplyLabel := ?_
      replyGrantLabel := fun sl r rr h _ => by have := S.caps h; cases this }
  · rcases S.shape _ _ hk with ⟨o, h⟩ | ⟨st, h, _⟩
    · cases h
    · obtain rfl := KernelObject.tcb.inj h; simpa [defaultTcb] using hdom p _ hk

  · intro x a y h
    match h with
    | .caps ptr cap oref a h1 h2 h3 => have := S.caps h1; subst this; simp [capAuthConferred] at h3
    | .untyped ptr cap oref h1 h2 => have := S.caps h1; subst this; simp [untypedRange] at h2
    | .threadSt oref oref' st a h1 h2 =>
      simp only [tcbStates, tcbOf] at h1
      cases hk : σ.kheap oref with
      | none => rw [hk] at h1; cases h1
      | some ko =>
        rw [hk] at h1
        rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨s0, rfl, hs0⟩
        · cases h1
        · have e : s0 = st := Option.some.inj h1
          subst e
          rcases hs0 with rfl | rfl | rfl
          · cases h2
          · cases h2
          · have h2' : (oref', a) = (0, Auth.receive) := h2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
            exact hrecv oref hk
    | .bound oref oref' a h1 h2 =>
      obtain ⟨t, ht, hb⟩ := h1
      simp only [tcbOf] at ht
      cases hk : σ.kheap oref with
      | none => rw [hk] at ht; cases ht
      | some ko =>
        rw [hk] at ht
        rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨s0, rfl, _⟩
        · cases ht
        · obtain rfl := Option.some.inj ht; simp [defaultTcb] at hb
    | .cdt slot slot' h1 => rw [S.cdt] at h1; cases h1
    | .cdtDel slot slot' h1 => rw [S.cdt] at h1; cases h1
    | .hrefTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : σ.kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨s0, rfl, _⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, defaultArchTcb] at hv
    | .hrefVcpu v t h1 =>
      obtain ⟨vc, hv, _⟩ := h1
      rcases S.shape _ _ hv with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
    | .runTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : σ.kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨s0, rfl, _⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, ExtTcb.default] at hv
    | .runVcpu v t h1 =>
      obtain ⟨vc, hv, _⟩ := h1
      rcases S.shape _ _ hv with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
    | .scTcb sc t h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases S.shape _ _ hs with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
    | .tcbSc t sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : σ.kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases S.shape _ _ hk with ⟨o, rfl⟩ | ⟨s0, rfl, _⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb] at hv
    | .ntfnSc n sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      rcases S.shape _ _ hx with ⟨o, h⟩ | ⟨s0, h, _⟩
      · obtain rfl := KernelObject.notification.inj h; simp at hv
      · cases h
    | .replyCapTcb ptr r t a h1 =>
      obtain ⟨r', hc, _⟩ := h1
      have := S.caps hc; cases this
    | .scReply sc r h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases S.shape _ _ hs with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
    | .replyTcb r t h1 =>
      obtain ⟨x, hx, _⟩ := h1
      rcases S.shape _ _ hx with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
    | .vref p p' a h1 => rw [S.vrefs] at h1; cases h1
    | .scYieldFrom sc t h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases S.shape _ _ hs with ⟨o, h⟩ | ⟨s0, h, _⟩ <;> cases h
  · intro l a l' h
    cases h with
    | asid ptr a' asid h1 _ => have := S.caps h1; cases this
    | pool asid poolptr h1 _ => simp [S.asid] at h1
    | lookup asid poolptr root h1 _ => simp [S.asid] at h1
  · intro l a l' h
    cases h with
    | controlled ptr cap irq h1 h2 => have := S.caps h1; subst this; simp [capIrqsControlled] at h2
  · intro t x ep r pl hk hst
    rcases S.shape _ _ hk with ⟨o, h⟩ | ⟨s0, h, hs0⟩
    · cases h
    · obtain rfl := KernelObject.tcb.inj h
      rcases hs0 with h0 | h0 | h0 <;> simp [h0] at hst

/-! ### The generalisation: endpoints, CNodes with endpoint caps, Reply objects, bound notifications, threads blocked on endpoints -/

/-- The IPC buffer frame cap of a witness thread: none, or a read-write user frame (not a device frame) that does not wrap and is
not at address `0`. -/
def WitFrame (c : Cap) : Prop :=
  c = .nullCap ∨ ∃ p R vms, c = .archObjectCap (.frameCap p R vms false none) ∧ p ≠ 0 ∧
    p.toNat + 2 ^ pageBitsForSize vms ≤ 2 ^ 64 ∧ vmReadWrite ⊆ R

/-- A thread of a witness state: default capabilities, no scheduling context, no VCPU, domain `0`; its blocked state, Reply
object and bound notification name objects other than `0` (or it waits on the notification `0`). -/
structure WitTcb (x : Tcb) : Prop where
  c1 : x.tcbCtable = .nullCap ∨ ∃ o r g, x.tcbCtable = .cnodeCap o r g ∧ o ≠ 0
  c2 : x.tcbVtable = .nullCap
  c3 : WitFrame x.tcbIpcframe
  c4 : x.tcbFaultHandler = .nullCap
  c5 : x.tcbTimeoutHandler = .nullCap
  c6 : x.tcbExt.tcbStage2 = .nullCap
  c7 : x.tcbExt.tcbHighVSpace = .nullCap
  sc : ∀ s, x.tcbSchedContext = some s → s ≠ 0
  vcpu : x.tcbArch.tcbVcpu = none
  run : x.tcbExt.tcbRunVcpu = none
  dom : x.tcbDomain = 0
  st : ∀ o a, (o, a) ∈ tcbStToAuth x.tcbState → o ≠ 0
  rr : ∀ ep r pl, x.tcbState = .blockedOnReceive ep (some r) pl → r ≠ 0
  bn : ∀ n, x.tcbBoundNotification = some n → n ≠ 0
  buf : x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0

/-- The caps a witness CNode may hold besides null and endpoint caps: an untyped cap over a window above the witness objects, IRQ handler
and IRQ control caps, a scheduling-context cap (W5 / W6 of C4). Each confers `control` only, on objects of the CNode's own label. -/
inductive ExtCap : Cap → Prop
  | untyped (dev : Bool) (ptr : ObjRef) (bits fi : Nat) (h1 : 16 ≤ ptr.toNat) (h2 : ptr.toNat + 2 ^ bits ≤ 2 ^ 64) :
      ExtCap (.untypedCap dev ptr bits fi)
  | irqH (i : Irq) : ExtCap (.irqHandlerCap i)
  | irqC : ExtCap .irqControlCap
  | sc (s : ObjRef) (b : Nat) (h0 : s ≠ 0) (h2 : s ≠ 2) (h5 : s ≠ 5) : ExtCap (.schedContextCap s b)

theorem pasRefined_simple {L : Type} (aag : PASA L) {σ : State Unit} (S : SimpleSt σ) (hwf : aag.PolicyWf)
    (hirq : ∀ i, aag.objAbs 100 = aag.irqAbs i) (hdom : ∀ p, aag.objAbs p ∈ aag.domainAbs 0)
    (hrecv : ∀ p, σ.kheap p = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) →
      (aag.objAbs p, Auth.receive, aag.objAbs 0) ∈ aag.policy) : PasRefined aag σ :=
  pasRefined_simple_gen aag S hwf hirq (fun p _ _ => hdom p) hrecv

/-- The objects an extended cap names or controls are not in the witness objects' address range (`≥ 16`) or are a nonzero context. -/
theorem ExtCap.ne {c : Cap} (h : ExtCap c) {y : ObjRef} (hy : y ∈ objRefsAc c ∨ y ∈ untypedRange c) : y ≠ 0 ∧ y ≠ 2 ∧ y ≠ 5 := by
  cases h with
  | untyped dev ptr bits fi h1 h2 =>
    rcases hy with hy | hy
    · simp [objRefsAc, objRefs] at hy
    · have hy' : y ∈ ptrRange ptr bits := hy
      have := hy'.1
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
        · have e' := congrArg BitVec.toNat e
          simp at e'
          omega
  | irqH i => rcases hy with hy | hy <;> simp [objRefsAc, objRefs, untypedRange] at hy
  | irqC => rcases hy with hy | hy <;> simp [objRefsAc, objRefs, untypedRange] at hy
  | sc s b h0 h2 h5 =>
    rcases hy with hy | hy
    · simp only [objRefsAc, objRefs, Set.mem_singleton_iff] at hy; rw [hy]; exact ⟨h0, h2, h5⟩
    · simp [untypedRange] at hy

theorem ExtCap.ne0 {c : Cap} (h : ExtCap c) {y : ObjRef} (hy : y ∈ objRefsAc c ∨ y ∈ untypedRange c) : y ≠ 0 := (h.ne hy).1

theorem ExtCap.auth {c : Cap} (h : ExtCap c) {a : Auth} (ha : a ∈ capAuthConferred c) : a = .control := by
  cases h <;> simpa [capAuthConferred] using ha

/-- One object of a unified witness state, at address `p`. -/
def WitObj (p : ObjRef) (ko : KernelObject) : Prop :=
  (∃ y, ko = .notification y ∧ y.ntfnSc = none) ∨ (∃ x, ko = .tcb x ∧ p ≠ 0 ∧ WitTcb x) ∨ (∃ q, ko = .endpoint q ∧ p ≠ 0) ∨
  (∃ y, ko = .reply y ∧ p ≠ 0 ∧ (∀ s, y.replySc = some s → s ≠ 0) ∧ ∀ t, y.replyTcb = some t → t ≠ 0) ∨
  (∃ n cs, ko = .cnode n cs ∧ p ≠ 0 ∧ ∀ l c, cs l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c) ∨
  (∃ d sz, ko = .archObj (.dataPage d sz) ∧ p ≠ 0) ∨
  (∃ c n, ko = .schedContext c n ∧ p ≠ 0 ∧ (∀ t, c.scTcb = some t → t ≠ 0) ∧ (∀ r ∈ c.scReplies, r ≠ 0) ∧ c.scYieldFrom = none)

/-- The shape of the unified witness states: no CDT, no ASID pools; notifications without scheduling context; `WitTcb` threads;
endpoints; Reply objects without scheduling context linking nonzero threads; CNodes holding null and endpoint caps. Every object
but a notification is at a nonzero address (`0` is the one `hi` notification). Closed under replacing one object by a `WitObj`. -/
structure WitSt (σ : State Unit) : Prop where
  cdt : ∀ s, σ.cdt s = none
  irq : ∀ i, σ.interruptIrqNode i = 100
  asid : ∀ h, σ.archState.armAsidTable h = none
  shape : ∀ p ko, σ.kheap p = some ko → WitObj p ko

/-- The queue facts of a pre-state (`AcInvQcapA`): queued threads are blocked on their endpoint, and an endpoint cap names an endpoint. -/
structure WitQ (σ : State Unit) : Prop where
  queue : ∀ e q, σ.kheap e = some (.endpoint q) → ∀ u ∈ q.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt q e x.tcbState
  capEp : ∀ p n cs l e b R, σ.kheap p = some (.cnode n cs) → cs l = some (.endpointCap e b R) → ∃ q, σ.kheap e = some (.endpoint q)

namespace WitSt
variable {σ : State Unit}

theorem ntfn (S : WitSt σ) (p : ObjRef) (y : Notification) (h : σ.kheap p = some (.notification y)) : y.ntfnSc = none := by
  rcases S.shape _ _ h with ⟨y', e, hy⟩ | ⟨x, e, -⟩ | ⟨q, e, -⟩ | ⟨y', e, -⟩ | ⟨n, cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c, n, e, -⟩ <;> cases e
  exact hy

theorem tcb (S : WitSt σ) (p : ObjRef) (x : Tcb) (h : σ.kheap p = some (.tcb x)) : p ≠ 0 ∧ WitTcb x := by
  rcases S.shape _ _ h with ⟨y', e, -⟩ | ⟨x', e, hp, hx⟩ | ⟨q, e, -⟩ | ⟨y', e, -⟩ | ⟨n, cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c, n, e, -⟩ <;> cases e
  exact ⟨hp, hx⟩

theorem rep (S : WitSt σ) (p : ObjRef) (y : Reply) (h : σ.kheap p = some (.reply y)) :
    p ≠ 0 ∧ (∀ s, y.replySc = some s → s ≠ 0) ∧ ∀ t, y.replyTcb = some t → t ≠ 0 := by
  rcases S.shape _ _ h with ⟨y', e, -⟩ | ⟨x', e, -⟩ | ⟨q, e, -⟩ | ⟨y', e, hp, h1, h2⟩ | ⟨n, cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c, n, e, -⟩ <;> cases e
  exact ⟨hp, h1, h2⟩

theorem cn (S : WitSt σ) (p : ObjRef) (n : Nat) (cs : CnodeContents) (h : σ.kheap p = some (.cnode n cs)) :
    p ≠ 0 ∧ ∀ l c, cs l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c := by
  rcases S.shape _ _ h with ⟨y', e, -⟩ | ⟨x', e, -⟩ | ⟨q, e, -⟩ | ⟨y', e, -⟩ | ⟨n', cs', e, hp, hc⟩ | ⟨d, sz, e, -⟩ | ⟨c, n, e, -⟩ <;> cases e
  exact ⟨hp, hc⟩

theorem kinds (S : WitSt σ) (p : ObjRef) (ko : KernelObject) (h : σ.kheap p = some ko) :
    (∃ y, ko = .notification y) ∨ (∃ x, ko = .tcb x) ∨ (∃ q, ko = .endpoint q) ∨ (∃ y, ko = .reply y) ∨
      (∃ n cs, ko = .cnode n cs) ∨ (∃ d sz, ko = .archObj (.dataPage d sz)) ∨ (∃ c n, ko = .schedContext c n) := by
  rcases S.shape _ _ h with ⟨y, e, -⟩ | ⟨x, e, -⟩ | ⟨q, e, -⟩ | ⟨y, e, -⟩ | ⟨n, cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c, n, e, -⟩
  · exact Or.inl ⟨y, e⟩
  · exact Or.inr (Or.inl ⟨x, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨q, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, cs, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, sz, e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, n, e⟩)))))

/-- The caps of a witness TCB: null, or the IPC buffer frame cap. -/
theorem _root_.Fl4ProofsA64.P4.WitTcb.cap_cases {x : Tcb} (w : WitTcb x) {i : CnodeIndex} {cap : Cap} (h : tcbCnodeMap x i = some cap) :
    cap = .nullCap ∨ (∃ p R vms, cap = .archObjectCap (.frameCap p R vms false none) ∧ p ≠ 0 ∧
      p.toNat + 2 ^ pageBitsForSize vms ≤ 2 ^ 64 ∧ vmReadWrite ⊆ R) ∨ ∃ o r g, cap = .cnodeCap o r g ∧ o ≠ 0 ∧ x.tcbCtable = cap := by
  have key : cap = .nullCap ∨ cap = x.tcbIpcframe ∨ ∃ o r g, cap = .cnodeCap o r g ∧ o ≠ 0 ∧ x.tcbCtable = cap := by
    unfold tcbCnodeMap at h
    simp only [Function.update_apply] at h
    split_ifs at h <;> first
      | (obtain rfl := Option.some.inj h; first | exact w.c1.imp id (fun ⟨o, r, g, h1, ho⟩ => Or.inr ⟨o, r, g, h1, ho, rfl⟩) | exact Or.inl w.c2 | exact Or.inr (Or.inl rfl) | exact Or.inl w.c4 | exact Or.inl w.c5 | exact Or.inl w.c6 | exact Or.inl w.c7)
      | simp at h
  rcases key with e | e | e
  · exact Or.inl e
  · rw [e]; exact w.c3.imp id Or.inl
  · exact Or.inr (Or.inr e)

theorem caps (S : WitSt σ) {ptr : CslotPtr} {cap : Cap} (h : capsOfState σ ptr = some cap) :
    ptr.1 ≠ 0 ∧ (cap = .nullCap ∨ (∃ e b R, cap = .endpointCap e b R ∧ e ≠ 0) ∨
      (∃ p R vms, cap = .archObjectCap (.frameCap p R vms false none) ∧ p ≠ 0 ∧
        p.toNat + 2 ^ pageBitsForSize vms ≤ 2 ^ 64 ∧ vmReadWrite ⊆ R) ∨ (∃ o r g, cap = .cnodeCap o r g ∧ o ≠ 0) ∨ ExtCap cap) := by
  unfold capsOfState at h
  cases hk : σ.kheap ptr.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases S.kinds _ _ hk with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨n, cs, rfl⟩ | ⟨d, sz, rfl⟩ | ⟨c, n, rfl⟩
    · exact absurd h (by simp [capOf])
    · have ⟨hp, w⟩ := S.tcb _ _ hk
      rcases w.cap_cases h with c | c | ⟨o, r, g, c, ho, -⟩
      · exact ⟨hp, Or.inl c⟩
      · exact ⟨hp, Or.inr (Or.inr (Or.inl c))⟩
      · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨o, r, g, c, ho⟩)))⟩
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])
    · have ⟨hp, hc⟩ := S.cn _ _ _ hk
      refine ⟨hp, ?_⟩
      simp only [capOf] at h
      rcases hc _ _ h with c | ⟨e, b, R, c, he⟩ | hx
      · exact Or.inl c
      · exact Or.inr (Or.inl ⟨e, b, R, c, he⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])

theorem noVs (S : WitSt σ) {p : ObjRef} {sh : Nat} : ¬ VsReach σ p sh := by
  intro h
  induction h with
  | pool hi p f ht _ => rw [S.asid] at ht; cases ht
  | root pl sh r ko _ _ _ ih => exact ih
  | child q' sh ko e p _ _ _ _ _ _ ih => exact ih

theorem vrefs (S : WitSt σ) {p : ObjRef} : stateVrefs σ p = ∅ := by
  ext x
  simp only [stateVrefs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨sh, ko, hr, _⟩
  exact S.noVs hr

end WitSt

theorem WitSt.noVcpu {σ : State Unit} (S : WitSt σ) {p : ObjRef} {v : Vcpu} : σ.kheap p ≠ some (.archObj (.vcpu v)) := fun h => by
  rcases S.kinds _ _ h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e

theorem WitSt.scObj {σ : State Unit} (S : WitSt σ) {p : ObjRef} {c : SchedContext} {n : Nat}
    (h : σ.kheap p = some (.schedContext c n)) :
    p ≠ 0 ∧ (∀ t, c.scTcb = some t → t ≠ 0) ∧ (∀ r ∈ c.scReplies, r ≠ 0) ∧ c.scYieldFrom = none := by
  rcases S.shape _ _ h with ⟨y, e, -⟩ | ⟨x, e, -⟩ | ⟨q, e, -⟩ | ⟨y, e, -⟩ | ⟨n', cs, e, -⟩ | ⟨d, sz, e, -⟩ | ⟨c', n', e, hp, h1, h2, h3⟩ <;>
    cases e
  exact ⟨hp, h1, h2, h3⟩

/-- The cap of a witness state that confers authority is an endpoint cap in a CNode (the TCBs' caps are null). -/
theorem WitSt.capsEp {σ : State Unit} (S : WitSt σ) {ptr : CslotPtr} {e : ObjRef} {b : Badge} {R : CapRights}
    (h : capsOfState σ ptr = some (.endpointCap e b R)) :
    ∃ n cs, σ.kheap ptr.1 = some (.cnode n cs) ∧ cs ptr.2 = some (.endpointCap e b R) := by
  unfold capsOfState at h
  cases hk : σ.kheap ptr.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases S.kinds _ _ hk with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨n, cs, rfl⟩ | ⟨d, sz, rfl⟩ | ⟨c, n, rfl⟩
    · exact absurd h (by simp [capOf])
    · have w := (S.tcb _ _ hk).2
      rcases w.cap_cases h with c | ⟨p0, R0, vms, c, -⟩ | ⟨o0, r0, g0, c, -⟩ <;> cases c
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])
    · simp only [capOf] at h
      exact ⟨n, cs, rfl, h⟩
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])

/-- A CNode cap of a witness state is the CTable cap of a thread. -/
theorem WitSt.capsCn {σ : State Unit} (S : WitSt σ) {ptr : CslotPtr} {o : ObjRef} {r : Nat} {g : List Bool}
    (h : capsOfState σ ptr = some (.cnodeCap o r g)) : ∃ x, σ.kheap ptr.1 = some (.tcb x) ∧ x.tcbCtable = .cnodeCap o r g ∧ o ≠ 0 := by
  rcases (S.caps h).2 with c | ⟨e, b, R, c, -⟩ | ⟨p, R, vms, c, -⟩ | ⟨o', r', g', c, ho⟩ | hx
  · cases c
  · cases c
  · cases c
  · unfold capsOfState at h
    cases hk : σ.kheap ptr.1 with
    | none => rw [hk] at h; cases h
    | some ko =>
      rw [hk] at h
      rcases S.kinds _ _ hk with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨n, cs, rfl⟩ | ⟨d, sz, rfl⟩ | ⟨c, n, rfl⟩
      · exact absurd h (by simp [capOf])
      · obtain ⟨-, w⟩ := S.tcb _ _ hk
        rcases w.cap_cases h with c | ⟨p, R, vms, c, -⟩ | ⟨o'', r'', g'', c, ho, hc⟩
        · cases c
        · cases c
        · rw [c] at hc; cases c; exact ⟨_, rfl, hc, ho⟩
      · exact absurd h (by simp [capOf])
      · exact absurd h (by simp [capOf])
      · simp only [capOf] at h
        obtain ⟨-, hc⟩ := S.cn _ _ _ hk
        rcases hc _ _ h with c | ⟨e, b, R, c, -⟩ | c <;> cases c
      · exact absurd h (by simp [capOf])
      · exact absurd h (by simp [capOf])
  · cases hx

/-- An extended cap of a witness state sits in a CNode. -/
theorem WitSt.capsExt {σ : State Unit} (S : WitSt σ) {ptr : CslotPtr} {cap : Cap} (h : capsOfState σ ptr = some cap) (hx : ExtCap cap) :
    ∃ n cs, σ.kheap ptr.1 = some (.cnode n cs) := by
  unfold capsOfState at h
  cases hk : σ.kheap ptr.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases S.kinds _ _ hk with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨n, cs, rfl⟩ | ⟨d, sz, rfl⟩ | ⟨c, n, rfl⟩
    · exact absurd h (by simp [capOf])
    · obtain ⟨-, w⟩ := S.tcb _ _ hk
      rcases w.cap_cases h with c | ⟨p, R, vms, c, -⟩ | ⟨o'', r'', g'', c, ho, hc⟩
      · rw [c] at hx; cases hx
      · rw [c] at hx; cases hx
      · rw [c] at hx; cases hx
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])
    · exact ⟨n, cs, rfl⟩
    · exact absurd h (by simp [capOf])
    · exact absurd h (by simp [capOf])

/-- **`PasRefined` for the unified witness states.** The policy has every edge between nonzero objects except the excluded ones
`ex` (`hall`); the state uses none of them: not by its caps (`hcap`), thread states (`hst`), bound notifications (`hbd`) or Reply
links (`hrp`). All nonzero, a thread blocked receiving with a Reply object has that object's label (`hrl`); no thread waits on the
notification `0`. -/
theorem pasRefined_wit {L : Type} (aag : PASA L) {σ : State Unit} (S : WitSt σ) (hwf : aag.PolicyWf)
    (hirq : ∀ i, aag.objAbs 100 = aag.irqAbs i) (hdom : ∀ p, p ≠ 0 → aag.objAbs p ∈ aag.domainAbs 0)
    (ex : ObjRef → Auth → ObjRef → Prop)
    (hall : ∀ x y a, x ≠ 0 → y ≠ 0 → ¬ ex x a y → (aag.objAbs x, a, aag.objAbs y) ∈ aag.policy)
    (hcap : ∀ ptr e b R a, capsOfState σ ptr = some (.endpointCap e b R) → a ∈ capAuthConferred (.endpointCap e b R) → ¬ ex ptr.1 a e)
    (hcn : ∀ ptr o r g a, capsOfState σ ptr = some (.cnodeCap o r g) → a ∈ capAuthConferred (.cnodeCap o r g) → ¬ ex ptr.1 a o)
    (hext : ∀ ptr c a y, ExtCap c → capsOfState σ ptr = some c → ((a ∈ capAuthConferred c ∧ y ∈ objRefsAc c) ∨ (a = .control ∧ y ∈ untypedRange c)) →
      ¬ ex ptr.1 a y)
    (hirqe : ∀ x i, x ≠ 0 → (aag.objAbs x, Auth.control, aag.irqAbs i) ∈ aag.policy)
    (hst : ∀ t x o a, σ.kheap t = some (.tcb x) → (o, a) ∈ tcbStToAuth x.tcbState → ¬ ex t a o)
    (hbd : ∀ t x n a, σ.kheap t = some (.tcb x) → x.tcbBoundNotification = some n →
      (a = .receive ∨ a = .reset ∨ a = .timerBound) → ¬ ex t a n)
    (hrp : ∀ r y t, σ.kheap r = some (.reply y) → y.replyTcb = some t → ¬ ex r .reply t)
    (hsb : ∀ x y, x ≠ 0 → y ≠ 0 → ¬ ex x .schedBind y)
    (hfr : ∀ ptr p R vms md a o, capsOfState σ ptr = some (.archObjectCap (.frameCap p R vms false md)) →
      a ∈ capAuthConferred (.archObjectCap (.frameCap p R vms false md)) →
      o ∈ objRefsAc (.archObjectCap (.frameCap p R vms false md)) → ¬ ex ptr.1 a o)
    (hrl : ∀ t x ep r pl, σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnReceive ep (some r) pl →
      aag.objAbs t = aag.objAbs r) : PasRefined aag σ := by
  have noRc : ∀ sl r rr, capsOfState σ sl ≠ some (.replyCap r rr) := fun sl r rr h => by
    rcases (S.caps h).2 with c | ⟨e, b, R, c, -⟩ | ⟨p0, R0, vms, c, -⟩ | ⟨o0, r0, g0, c, -⟩ | c <;> cases c
  refine
    { wf := hwf
      irqMap := fun i => by rw [S.irq]; exact hirq i
      domMap := fun p t hk => by rw [(S.tcb p t hk).2.dom]; exact hdom p (S.tcb p t hk).1
      objs := ?_
      asids := ?_
      irqs := ?_
      replyCapLabel := fun sl r rr h => absurd h (noRc sl r rr)
      recvReplyLabel := hrl
      replyGrantLabel := fun sl r rr h => absurd h (noRc sl r rr) }
  · intro x a y h
    cases h with
    | caps ptr cap oref a h1 h2 h3 =>
      obtain ⟨hp, hc⟩ := S.caps h1
      rcases hc with rfl | ⟨e, b, R, rfl, he⟩ | ⟨p0, R0, vms, rfl, hp0, hnw, -⟩ | ⟨o0, r0, g0, rfl, ho0⟩ | hx
      · simp [capAuthConferred] at h3
      · simp only [objRefsAc, objRefs, Set.mem_singleton_iff] at h2
        subst h2
        exact hall _ _ _ hp he (hcap _ _ _ _ _ h1 h3)
      · have h2' : y ∈ ptrRange p0 (pageBitsForSize vms) := h2
        have ho : y ≠ 0 := fun e => by
          have e' : y.toNat = 0 := by rw [e]; rfl
          have h1' := h2'.1
          have hp0' : p0.toNat ≠ 0 := fun c => hp0 (BitVec.eq_of_toNat_eq (by simpa using c))
          omega
        exact hall _ _ _ hp ho (hfr _ _ _ _ _ _ _ h1 h3 h2)
      · simp only [objRefsAc, objRefs, Set.mem_singleton_iff] at h2
        subst h2
        exact hall _ _ _ hp ho0 (hcn _ _ _ _ _ h1 h3)
      · exact hall _ _ _ hp (hx.ne0 (Or.inl h2)) (hext _ _ _ _ hx h1 (Or.inl ⟨h3, h2⟩))
    | untyped ptr cap oref h1 h2 =>
      obtain ⟨hp, hc⟩ := S.caps h1
      rcases hc with rfl | ⟨e, b, R, rfl, -⟩ | ⟨p0, R0, vms, rfl, -⟩ | ⟨o0, r0, g0, rfl, -⟩ | hx
      · simp [untypedRange] at h2
      · simp [untypedRange] at h2
      · simp [untypedRange] at h2
      · simp [untypedRange] at h2
      · exact hall _ _ _ hp (hx.ne0 (Or.inr h2)) (hext _ _ _ _ hx h1 (Or.inr ⟨rfl, h2⟩))
    | threadSt o o' st a h1 h2 =>
      simp only [tcbStates, Option.map_eq_some_iff] at h1
      obtain ⟨t, ht, rfl⟩ := h1
      have hs := kheap_of_tcbOf ht
      obtain ⟨hp, w⟩ := S.tcb _ _ hs
      exact hall _ _ _ hp (w.st _ _ h2) (hst _ _ _ _ hs h2)
    | bound oref oref' a h1 h2 =>
      obtain ⟨t, ht, hb⟩ := h1
      have hs := kheap_of_tcbOf ht
      obtain ⟨hp, w⟩ := S.tcb _ _ hs
      exact hall _ _ _ hp (w.bn _ hb) (hbd _ _ _ _ hs hb h2)
    | cdt slot slot' h1 => rw [S.cdt] at h1; cases h1
    | cdtDel slot slot' h1 => rw [S.cdt] at h1; cases h1
    | hrefTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      rw [(S.tcb _ _ (kheap_of_tcbOf hx)).2.vcpu] at hv; cases hv
    | hrefVcpu v t h1 => obtain ⟨vc, hv, _⟩ := h1; exact absurd hv S.noVcpu
    | runTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      rw [(S.tcb _ _ (kheap_of_tcbOf hx)).2.run] at hv; cases hv
    | runVcpu v t h1 => obtain ⟨vc, hv, _⟩ := h1; exact absurd hv S.noVcpu
    | scTcb sc t h1 =>
      obtain ⟨s, n, hs, hst⟩ := h1
      obtain ⟨hp, ht0, -, -⟩ := S.scObj hs
      exact hall _ _ _ hp (ht0 _ hst) (hsb _ _ hp (ht0 _ hst))
    | tcbSc t sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      obtain ⟨hp, w⟩ := S.tcb _ _ (kheap_of_tcbOf hx)
      exact hall _ _ _ (w.sc _ hv) hp (hsb _ _ (w.sc _ hv) hp)
    | ntfnSc n sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      rw [S.ntfn _ _ hx] at hv; cases hv
    | replyCapTcb ptr r t a h1 => obtain ⟨r', hc, _⟩ := h1; exact absurd hc (noRc _ _ _)
    | scReply sc r h1 =>
      obtain ⟨s, n, hs, hr⟩ := h1
      obtain ⟨hp, -, hrs, -⟩ := S.scObj hs
      exact hall _ _ _ hp (hrs _ hr) (hsb _ _ hp (hrs _ hr))
    | replyTcb r t h1 =>
      obtain ⟨x, hx, ht⟩ := h1
      obtain ⟨hp, -, hn⟩ := S.rep _ _ hx
      exact hall _ _ _ hp (hn _ ht) (hrp _ _ _ hx ht)
    | vref p p' a h1 => rw [S.vrefs] at h1; cases h1
    | scYieldFrom sc t h1 =>
      obtain ⟨s, n, hs, hy⟩ := h1
      rw [(S.scObj hs).2.2.2] at hy; cases hy
  · intro l a l' h
    cases h with
    | asid ptr a' asid h1 h2 =>
      rcases (S.caps h1).2 with h | ⟨e, b, R, h, -⟩ | ⟨p0, R0, vms, h, -⟩ | ⟨o0, r0, g0, h, -⟩ | h <;> cases h
      simp [acapAsid] at h2
    | pool asid poolptr h1 _ => simp [S.asid] at h1
    | lookup asid poolptr root h1 _ => simp [S.asid] at h1
  · intro l a l' h
    cases h with
    | controlled ptr cap irq h1 h2 =>
      obtain ⟨hp, hc⟩ := S.caps h1
      rcases hc with rfl | ⟨e, b, R, rfl, -⟩ | ⟨p0, R0, vms, rfl, -⟩ | ⟨o0, r0, g0, rfl, -⟩ | hx
      · simp [capIrqsControlled] at h2
      · simp [capIrqsControlled] at h2
      · simp [capIrqsControlled] at h2
      · simp [capIrqsControlled] at h2
      · exact hirqe _ _ hp

theorem WitSt.upd {σ : State Unit} (S : WitSt σ) (p : ObjRef) {ko : KernelObject} (h : WitObj p ko) : WitSt (updK σ p ko) where
  cdt := S.cdt
  irq := S.irq
  asid := S.asid
  shape := fun q k hk => by
    rw [updK_kheap] at hk
    by_cases e : q = p
    · subst e; rw [Function.update_self] at hk; cases hk; exact h
    · rw [Function.update_of_ne e] at hk; exact S.shape q k hk

/-- A witness state whose heap is that of another, with the same non-heap tables. -/
theorem WitSt.of_eq {σ σ' : State Unit} (S : WitSt σ) (hk : σ'.kheap = σ.kheap) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : WitSt σ' where
  cdt := fun s => by rw [hc]; exact S.cdt s
  irq := fun i => by rw [hi]; exact S.irq i
  asid := fun h => by rw [ha]; exact S.asid h
  shape := fun p ko h => S.shape p ko (by rw [← hk]; exact h)

/-- The cap-reachable queue invariant of a witness state: queued threads are blocked on their endpoint, and no other caps. -/
theorem WitSt.invQ {σ : State Unit} (S : WitSt σ) (Q : WitQ σ) : AcInvQcapA σ where
  epCap := fun sl p b r _ hc => by
    unfold capsOfState at hc
    cases hk : σ.kheap sl.1 with
    | none => rw [hk] at hc; cases hc
    | some ko =>
      rw [hk] at hc
      rcases S.kinds _ _ hk with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩ | ⟨n, cs, rfl⟩ | ⟨d, sz, rfl⟩ | ⟨c, n, rfl⟩
      · exact absurd hc (by simp [capOf])
      · have w := (S.tcb _ _ hk).2
        rcases w.cap_cases hc with c | ⟨p0, R0, vms, c, -⟩ | ⟨o0, r0, g0, c, -⟩ <;> cases c
      · exact absurd hc (by simp [capOf])
      · exact absurd hc (by simp [capOf])
      · simp only [capOf] at hc
        obtain ⟨q, hq⟩ := Q.capEp _ _ _ _ _ _ _ hk hc
        exact ⟨q, hq, Q.queue _ _ hq⟩
      · exact absurd hc (by simp [capOf])
      · exact absurd hc (by simp [capOf])
  ntfnCap := fun sl p b r _ hc => by
    rcases (S.caps hc).2 with h | ⟨e, b', R, h, -⟩ | ⟨p0, R0, vms, h, -⟩ | ⟨o0, r0, g0, h, -⟩ | h <;> cases h
  replyCap := fun sl r rr _ hc => by
    rcases (S.caps hc).2 with h | ⟨e, b', R, h, -⟩ | ⟨p0, R0, vms, h, -⟩ | ⟨o0, r0, g0, h, -⟩ | h <;> cases h

end

end Fl4ProofsA64.P4
