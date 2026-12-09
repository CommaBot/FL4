/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: worlds for the `invokeSchedContext` witnesses**: a table of low objects over the base
worlds (which differ only at the hidden thread `xwp_t2`), with everything bound (`xwi_bound`) or nothing bound (`xwi_free`). No premises.
-/
import Fl4Proofs.P4.ConfWitTopWorldX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-! ### Worlds: a list of low objects over the base worlds -/

def xwi_r1 : ObjRef := 0xA04000#64
def xwi_st (pre : List (ObjRef × KernelObject)) (b : Bool) : State DetExt := xww_state (pre ++ xaw_objs 0 b)

/-- Low objects that leave the hidden thread alone. -/
def XwiLow (pre : List (ObjRef × KernelObject)) : Prop :=
  (∀ x ∈ pre, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2) ∧ pre.lookup xwp_t2 = none

theorem xwi_lookup (b : Bool) : ∀ (pre : List (ObjRef × KernelObject)), pre.lookup xwp_t2 = none →
    (pre ++ xaw_objs 0 b).lookup xwp_t2 = some (.tcb (xaw_t2 0 b)) ∧
    ∀ p, p ≠ xwp_t2 → (pre ++ xaw_objs 0 false).lookup p = (pre ++ xaw_objs 0 true).lookup p := by
  intro pre
  induction pre with
  | nil =>
    intro _
    exact ⟨by simpa [xaw_st, xww_state] using xaw_k2 0 b xwp_loD none, fun p h => xaw_lookup 0 0 false true p h⟩
  | cons a l ih =>
    intro h
    obtain ⟨k, v⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i e
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by rw [List.cons_append, List.lookup_cons, e]; exact h1, fun p hp => ?_⟩
      rw [List.cons_append, List.cons_append, List.lookup_cons, List.lookup_cons, h2 p hp]

theorem xwi_ref {pre : List (ObjRef × KernelObject)} (h : XwiLow pre) (b : Bool) {τ : State DetExt}
    (hk : τ.kheap = fun p => (pre ++ xaw_objs 0 b).lookup p) (hc : τ.cdt = fun _ => none)
    (hi : τ.interruptIrqNode = fun _ => xww_irqN) (ha : τ.archState = initArchState) : PasRefined wAagSX τ := by
  have ok : ∀ x ∈ pre ++ xaw_objs 0 b, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := fun x hx =>
    (List.mem_append.1 hx).elim (h.1 x) (xaw_ok 0 b x)
  exact PasRefined.of_same (xww_pasRefined (xww_local (Z := DetExt) _ ok)) hk hc hi (by rw [ha]; rfl)

theorem xwisc_joint {pre : List (ObjRef × KernelObject)} (h : XwiLow pre) :
    ReadsEquivX wAagSX (xwi_st pre false) (xwi_st pre true) ∧ AffectsEquivX wAagSX ExL.lo (xwi_st pre false) (xwi_st pre true) := by
  have st : ∀ P : ExL → Prop, (∀ l, P l → l = ExL.lo) → StatesEquivForLabelsX wAagSX P (xwi_st pre false) (xwi_st pre true) := by
    intro P hP
    have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
      subst e
      have := hP _ hp
      rw [xwp_hi (p := xwp_t2) (by decide)] at this
      cases this
    exact
      { kheap := fun p hp => (xwi_lookup false pre h.2).2 p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
        cdt := fun _ _ => rfl, cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl,
        irqNode := fun _ _ => rfl, x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl,
        readyQueues := fun _ _ => rfl, asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, releaseQueue := rfl,
        fpu := fun x _ => by
          have e : ∀ b, ¬(xwi_st pre b).archState.x64CurrentFpuOwner = some x := fun b h => by cases h
          unfold hwFpuOfX
          rw [if_neg (e false), if_neg (e true)] }
  have r : ReadsEquivX wAagSX (xwi_st pre false) (xwi_st pre true) :=
    { states := fun d hd => st _ (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
      schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
      curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
      idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }
  exact ⟨r, fun _ => st _ (fun _ x => xwp_reads_lo x)⟩

/-- Writing a low object is putting it in front of the list. -/
theorem xwi_upd (objs : List (ObjRef × KernelObject)) (p : ObjRef) (o : KernelObject) :
    Function.update (fun q => objs.lookup q) p (some o) = fun q => ((p, o) :: objs).lookup q := by
  funext q
  by_cases h : q = p
  · subst h; simp
  · rw [Function.update_of_ne h, List.lookup_cons, beq_eq_false_iff_ne.2 h]

/-- What each witness shows. -/
def XwiOut {α : Type} (m : SMonad DetExt α) (s t : State DetExt) : Prop :=
  (∃ x, x ∈ (m s).1) ∧ (∃ y, y ∈ (m t).1) ∧ ∀ x ∈ (m s).1, ∀ y ∈ (m t).1,
    ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2

theorem xwi_out {α : Type} {m : SMonad DetExt α} {s t sx ty : State DetExt} {a c : α} (hs : m s = ({(a, sx)}, False))
    (ht : m t = ({(c, ty)}, False))
    (rr : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2)
    (ps : PasRefined wAagSX sx) (pt : PasRefined wAagSX ty) (ks : sx.kheap xwp_t2 = some (.tcb (xaw_t2 0 false)))
    (kt : ty.kheap xwp_t2 = some (.tcb (xaw_t2 0 true))) : XwiOut m s t := by
  refine ⟨⟨(a, sx), by rw [hs]; exact rfl⟩, ⟨(c, ty), by rw [ht]; exact rfl⟩, fun x hx y hy => ?_⟩
  obtain ⟨r1, r2⟩ := rr x hx y hy
  rw [hs] at hx
  rw [ht] at hy
  have ex : x = (a, sx) := hx
  have ey : y = (c, ty) := hy
  refine ⟨r1, r2, by rw [ex]; exact ps, by rw [ey]; exact pt, fun h => ?_⟩
  rw [ex, ey] at h
  have h' : sx = ty := h
  rw [h', kt] at ks
  simp [xaw_t2, xww_tcb] at ks

/-! ### The two object tables -/

def xwi_sc : SchedContext :=
  { xww_sc xwp_t1 with scNtfn := some xwp_n1, scReplies := [xwi_r1], scRefills := [{ rTime := 0, rAmount := -1 }], scRefillMax := 1 }
def xwi_nt : Notification := { xww_ntfn xwp_t1 with ntfnSc := some xwp_s1 }
def xwi_rp : Reply := { replyTcb := none, replySc := some xwp_s1 }
/-- Everything bound. -/
def xwi_bound : List (ObjRef × KernelObject) :=
  [(xwp_s1, .schedContext xwi_sc 0), (xwp_n1, .notification xwi_nt), (xwi_r1, .reply xwi_rp)]

def xwi_t0 : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbSchedContext := none }
def xwi_sc0 : SchedContext := { xwi_sc with scTcb := none, scNtfn := none, scReplies := [] }
/-- Nothing bound. -/
def xwi_free : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb xwi_t0), (xwp_s1, .schedContext xwi_sc0 0), (xwp_n1, .notification (xww_ntfn xwp_t1))]

theorem xwi_labels : wAagSX.objAbs xwp_t1 = ExL.lo ∧ wAagSX.objAbs xwp_s1 = ExL.lo ∧ wAagSX.objAbs xwp_n1 = ExL.lo ∧
    wAagSX.objAbs xwi_r1 = ExL.lo := ⟨xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide), xwp_lo (by decide)⟩

theorem xwi_boundLow : XwiLow xwi_bound := by
  obtain ⟨a, b, c, d⟩ := xwi_labels
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [xwi_bound, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xwi_sc, xwi_nt, xwi_rp, xww_sc, xww_ntfn, defaultSchedContext, defaultNotification, a, b, c, d]

theorem xwi_freeLow : XwiLow xwi_free := by
  obtain ⟨a, b, c, d⟩ := xwi_labels
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [xwi_free, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xwi_t0, xwi_sc0, xwi_sc, xww_tcb, xww_sc, xww_ntfn, defaultTcb, defaultSchedContext, defaultNotification,
      tcbStToAuth, xwp_domLo, a, b, c, d]

theorem xwi_cons (pre : List (ObjRef × KernelObject)) (b : Bool) (p : ObjRef) (o : KernelObject) :
    Function.update (xwi_st pre b).kheap p (some o) = fun q => (((p, o) :: pre) ++ xaw_objs 0 b).lookup q :=
  xwi_upd (pre ++ xaw_objs 0 b) p o

theorem xwi_low_cons {pre : List (ObjRef × KernelObject)} (h : XwiLow pre) {p : ObjRef} {o : KernelObject}
    (ho : xww_ObjL wAagSX p o ∧ xww_Clean o) (hp : (xwp_t2 == p) = false) : XwiLow ((p, o) :: pre) :=
  ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => by rw [e]; exact ho) (h.1 x), by rw [List.lookup_cons, hp]; exact h.2⟩

theorem xwi_fin {α : Type} {m : SMonad DetExt α} {pre new : List (ObjRef × KernelObject)} (h : XwiLow new)
    {sx ty : State DetExt} {a c : α} (hs : m (xwi_st pre false) = ({(a, sx)}, False)) (ht : m (xwi_st pre true) = ({(c, ty)}, False))
    (rr : ∀ x ∈ (m (xwi_st pre false)).1, ∀ y ∈ (m (xwi_st pre true)).1, ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2)
    (ks : sx.kheap = fun p => (new ++ xaw_objs 0 false).lookup p) (kt : ty.kheap = fun p => (new ++ xaw_objs 0 true).lookup p)
    (fs : sx.cdt = (fun _ => none) ∧ sx.interruptIrqNode = (fun _ => xww_irqN) ∧ sx.archState = initArchState)
    (ft : ty.cdt = (fun _ => none) ∧ ty.interruptIrqNode = (fun _ => xww_irqN) ∧ ty.archState = initArchState) :
    XwiOut m (xwi_st pre false) (xwi_st pre true) :=
  xwi_out hs ht rr (xwi_ref h false ks fs.1 fs.2.1 fs.2.2) (xwi_ref h true kt ft.1 ft.2.1 ft.2.2)
    (by rw [ks]; exact (xwi_lookup false new h.2).1) (by rw [kt]; exact (xwi_lookup true new h.2).1)

theorem xwisc_bs (b : Bool) : (xwi_st xwi_bound b).kheap xwp_s1 = some (.schedContext xwi_sc 0) := rfl
theorem xwi_bn (b : Bool) : (xwi_st xwi_bound b).kheap xwp_n1 = some (.notification xwi_nt) := rfl
theorem xwi_br (b : Bool) : (xwi_st xwi_bound b).kheap xwi_r1 = some (.reply xwi_rp) := rfl
theorem xwi_bt (b : Bool) : (xwi_st xwi_bound b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xwi_fs (b : Bool) : (xwi_st xwi_free b).kheap xwp_s1 = some (.schedContext xwi_sc0 0) := rfl
theorem xwi_fn (b : Bool) : (xwi_st xwi_free b).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := rfl
theorem xwi_ft (b : Bool) : (xwi_st xwi_free b).kheap xwp_t1 = some (.tcb xwi_t0) := rfl

theorem xwi_cr : wAagSX.canRead xwp_t1 ∧ wAagSX.canRead xwp_s1 ∧ wAagSX.canRead xwp_n1 ∧ wAagSX.canRead xwi_r1 :=
  ⟨xwp_read (by decide), xwp_read (by decide), xwp_read (by decide), xwp_read (by decide)⟩

/-- A context object or a thread object with the low labels is a low table entry. -/
theorem xwi_okSc {c : SchedContext} (h1 : ∀ t, c.scTcb = some t → t = xwp_t1) (h2 : ∀ r ∈ c.scReplies, r = xwi_r1)
    (h3 : c.scYieldFrom = none) : xww_ObjL wAagSX xwp_s1 (.schedContext c 0) ∧ xww_Clean (.schedContext c 0) := by
  obtain ⟨a, b, -, d⟩ := xwi_labels
  refine ⟨⟨fun t ht => ?_, fun r hr => ?_, fun t ht => ?_⟩, trivial⟩
  · rw [h1 t ht, a, b]
  · rw [h2 r hr, d, b]
  · rw [h3] at ht; cases ht

theorem xwi_okT (sc : Option ObjRef) (h : ∀ s, sc = some s → s = xwp_s1) :
    xww_ObjL wAagSX xwp_t1 (.tcb { xwi_t0 with tcbSchedContext := sc }) ∧
      xww_Clean (.tcb { xwi_t0 with tcbSchedContext := sc }) := by
  obtain ⟨a, b, c, -⟩ := xwi_labels
  refine ⟨?_, by simp [xww_Clean, xwi_t0, xww_tcb, defaultTcb]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show wAagSX.objAbs xwp_t1 ∈ wAagSX.domainAbs xwp_loD
    rw [xwp_domLo, a]; rfl
  · intro x hx; simp [xwi_t0, xww_tcb, defaultTcb, tcbStToAuth] at hx
  · intro n hn
    rw [show n = xwp_n1 from (Option.some.inj hn).symm, c, a]
  · intro s hs
    rw [h s hs, b, a]
  · intro ep r pl he; cases he

end

end Fl4Proofs.P4
