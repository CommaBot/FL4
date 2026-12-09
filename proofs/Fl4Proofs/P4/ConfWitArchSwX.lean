/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d, the instance witness for the arch switch** (`xas_switch_pair`): two worlds that
differ only at the hidden thread `xwp_t2` (its priority or FPU flags) and in who owns the FPU (a hidden thread or nobody). Both
states are `PasRefined`, `ReadsEquivX`, `AffectsEquivX` for `lo`. (i) the low domain switches to the observed `xwp_t1`; (ii) the
high domain switches to `xwp_t2`, owner `some xwp_t2` against `none`, FPU enabled against `fpuDisabled`. Each runs
`archSwitchToThread` on both sides: the outputs are still equivalent, `PasRefined`, and differ. The runs are hypotheses `x ∈ …`,
`y ∈ …`: the `opaque` FPU enable/disable have no totality law in `X86HwP`, so non-emptiness is the named premise [P] they state.
-/
import Fl4Proofs.P4.ConfArchSwX
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.AcSwitch

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xaw_t2 (q : Priority) (b : Bool) : Tcb :=
  { xww_tcb xwp_hiD xwp_n2 xwp_s2 q with tcbFlags := if b then {TcbFlag.fpuDisabled} else ∅ }

def xaw_objs (q : Priority) (b : Bool) : List (ObjRef × KernelObject) :=
  [(xwp_t1, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)), (xwp_s1, .schedContext (xww_sc xwp_t1) 0),
   (xwp_n1, .notification (xww_ntfn xwp_t1)), (xwp_v1, .archObj (.vcpu (xww_vcpu xwp_t1))),
   (xwp_t2, .tcb (xaw_t2 q b)), (xwp_s2, .schedContext (xww_sc xwp_t2) 0),
   (xwp_n2, .notification (xww_ntfn xwp_t2)), (xwp_v2, .archObj (.vcpu (xww_vcpu xwp_t2)))]

/-- `xwp_t1` is current; the domain and the FPU owner are free. -/
def xaw_st (q : Priority) (b : Bool) (cd : Domain) (o : Option ObjRef) : State DetExt :=
  { xww_state (xaw_objs q b) with curDomain := cd, archState := { initArchState with x64CurrentFpuOwner := o } }

theorem xaw_ok (q : Priority) (b : Bool) : ∀ x ∈ xaw_objs q b, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xwp_v1 = ExL.lo := xwp_lo (by decide)
  have b1 : wAagSX.objAbs xwp_t2 = ExL.hi := xwp_hi (by decide)
  have b2 : wAagSX.objAbs xwp_s2 = ExL.hi := xwp_hi (by decide)
  have b3 : wAagSX.objAbs xwp_n2 = ExL.hi := xwp_hi (by decide)
  have b4 : wAagSX.objAbs xwp_v2 = ExL.hi := xwp_hi (by decide)
  intro x hx
  simp only [xaw_objs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [xww_ObjL, xww_Clean, xaw_t2, xww_tcb, xww_sc, xww_ntfn, xww_vcpu, defaultTcb, defaultSchedContext, defaultNotification,
      VcpuState.blank, tcbStToAuth, xwp_domLo, xwp_domHi, a1, a2, a3, a4, b1, b2, b3, b4]

theorem xaw_refined (q : Priority) (b : Bool) (cd : Domain) (o : Option ObjRef) : PasRefined wAagSX (xaw_st q b cd o) :=
  PasRefined.of_same (xww_pasRefined (xww_local (Z := DetExt) _ (xaw_ok q b))) rfl rfl rfl rfl

theorem xaw_lookup (q q' : Priority) (b b' : Bool) (p : ObjRef) (h : p ≠ xwp_t2) :
    (xaw_objs q b).lookup p = (xaw_objs q' b').lookup p := by
  have e : (p == xwp_t2) = false := beq_eq_false_iff_ne.2 h
  simp only [xaw_objs, List.lookup_cons, e]

/-- Worlds that agree off `xwp_t2` and whose FPU owners are hidden agree on every set of labels inside `lo`. -/
theorem xaw_states {q q' : Priority} {b b' : Bool} {cd : Domain} {o o' : Option ObjRef} (ho : ∀ z, o = some z → z = xwp_t2)
    (ho' : ∀ z, o' = some z → z = xwp_t2) {P : ExL → Prop} (hP : ∀ l, P l → l = ExL.lo) :
    StatesEquivForLabelsX wAagSX P (xaw_st q b cd o) (xaw_st q' b' cd o') := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  exact
    { kheap := fun p hp => xaw_lookup q q' b b' p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, releaseQueue := rfl,
      fpu := fun x hx => by
        have e1 : ¬(xaw_st q b cd o).archState.x64CurrentFpuOwner = some x := fun h => ne x hx (ho x h)
        have e2 : ¬(xaw_st q' b' cd o').archState.x64CurrentFpuOwner = some x := fun h => ne x hx (ho' x h)
        unfold hwFpuOfX
        rw [if_neg e1, if_neg e2] }

theorem xaw_joint {q q' : Priority} {b b' : Bool} {cd : Domain} {o o' : Option ObjRef} (ho : ∀ z, o = some z → z = xwp_t2)
    (ho' : ∀ z, o' = some z → z = xwp_t2) (ne : xaw_st q b cd o ≠ xaw_st q' b' cd o') :
    xwe_Joint (xaw_st q b cd o) (xaw_st q' b' cd o') := by
  have h := xaw_lookup q q' b b'
  have r : ReadsEquivX wAagSX (xaw_st q b cd o) (xaw_st q' b' cd o') :=
    { states := fun d hd => xaw_states ho ho' (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
      schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
      curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
      idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }
  have i : tcbOf (xaw_st q b cd o) idleThreadPtr = tcbOf (xaw_st q' b' cd o') idleThreadPtr := by
    have k : (xaw_st q b cd o).kheap idleThreadPtr = (xaw_st q' b' cd o').kheap idleThreadPtr := h idleThreadPtr (by decide)
    unfold tcbOf; rw [k]
  have g : GlobalsEquivX (xaw_st q b cd o) (xaw_st q' b' cd o') := by
    refine ⟨rfl, h initGlobalPml4 (by decide), ⟨rfl, fun t t' ht ht' => ?_, ?_⟩, rfl, fun _ => rfl⟩
    · change tcbOf (xaw_st q b cd o) idleThreadPtr = some t at ht
      change tcbOf (xaw_st q' b' cd o') idleThreadPtr = some t' at ht'
      rw [← i, ht] at ht'; cases ht'; rfl
    · change (∃ t, tcbOf (xaw_st q b cd o) idleThreadPtr = some t) ↔ ∃ t, tcbOf (xaw_st q' b' cd o') idleThreadPtr = some t
      rw [i]
  exact ⟨xaw_refined .., xaw_refined .., r, fun _ => xaw_states ho ho' (fun _ x => xwp_reads_lo x), g, r.sched, ne⟩

/-- A run changes no object other than the candidate and the old owner. -/
theorem xaw_keep [X86HwP] {σ : State DetExt} {a p : ObjRef} (hpa : p ≠ a) (hpo : σ.archState.x64CurrentFpuOwner ≠ some p)
    {y : Unit × State DetExt} (hy : y ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) : y.2.kheap p = σ.kheap p := by
  unfold archSwitchToThread at hy
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨c, es⟩ := xas_setVmRoot a σ _ h1
  rw [show s1 = _ from es] at h2
  obtain ⟨t, _, hc⟩ := xfe_lazy h2
  rcases hc with ⟨_, M, e, _⟩ | ⟨_, _, M, e, _⟩ | ⟨_, _, M, e, _⟩
  · rw [e]
  · rw [e]
  · rw [e]
    show xfe_heap (xcb_setCr3 σ c) (some a) p = σ.kheap p
    unfold xfe_heap
    rw [xas_upd_ne (fun h => hpa (Option.some.inj h).symm)]
    repeat rw [xas_upd_ne hpo]
    try rfl

/-- With the candidate's FPU enabled and owned, or disabled, the owner after a run is the owner before it. -/
theorem xaw_owner [X86HwP] {σ : State DetExt} {a : ObjRef} {u : Tcb} (hk : σ.kheap a = some (.tcb u))
    (h : (TcbFlag.fpuDisabled ∈ u.tcbFlags) ∨ σ.archState.x64CurrentFpuOwner = some a)
    {y : Unit × State DetExt} (hy : y ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    y.2.archState.x64CurrentFpuOwner = σ.archState.x64CurrentFpuOwner := by
  unfold archSwitchToThread at hy
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨c, es⟩ := xas_setVmRoot a σ _ h1
  rw [show s1 = _ from es] at h2
  obtain ⟨t, hk', hc⟩ := xfe_lazy h2
  have et : t = u := by
    have : (some (KernelObject.tcb t)) = some (.tcb u) := hk'.symm.trans hk
    exact KernelObject.tcb.inj (Option.some.inj this)
  subst et
  rcases hc with ⟨_, M, e, _⟩ | ⟨_, _, M, e, _⟩ | ⟨hd, hne, _⟩
  · rw [e]
  · rw [e]
  · exact absurd (h.resolve_left hd) hne

theorem xaw_run [X86HwP] {q q' : Priority} {b b' : Bool} {cd : Domain} {o o' : Option ObjRef} (ho : ∀ z, o = some z → z = xwp_t2)
    (ho' : ∀ z, o' = some z → z = xwp_t2) (ne : xaw_st q b cd o ≠ xaw_st q' b' cd o') (hs : XasDom wAagSX (xaw_st q b cd o))
    (ht : XasDom wAagSX (xaw_st q' b' cd o')) {a : ObjRef} {u v : Tcb} (ha : (xaw_st q b cd o).kheap a = some (.tcb u))
    (had : u.tcbDomain = cd) (hb : (xaw_st q' b' cd o').kheap a = some (.tcb v)) (hbd : v.tcbDomain = cd)
    {x y : Unit × State DetExt} (hx : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) (xaw_st q b cd o)).1)
    (hy : y ∈ ((archSwitchToThread a : SMonad DetExt Unit) (xaw_st q' b' cd o')).1) :
    ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 := by
  obtain ⟨_, _, r, af, _⟩ := xaw_joint ho ho' ne
  obtain ⟨r', af'⟩ := xas_switch_pair r af xwp_distinct hs ht ha had hb hbd (fun _ => rfl) hx hy
  exact ⟨r', af', (archSwitchToThread_piv (aag := wAagSX) a _ (xaw_refined ..) x hx).2,
    (archSwitchToThread_piv (aag := wAagSX) a _ (xaw_refined ..) y hy).2⟩

theorem xaw_k1 (q : Priority) (b : Bool) (cd : Domain) (o : Option ObjRef) :
    (xaw_st q b cd o).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
  simp [xaw_st, xww_state, xaw_objs]

theorem xaw_k2 (q : Priority) (b : Bool) (cd : Domain) (o : Option ObjRef) :
    (xaw_st q b cd o).kheap xwp_t2 = some (.tcb (xaw_t2 q b)) := by
  have e : (xwp_t2 == xwp_t1) = false ∧ (xwp_t2 == xwp_s1) = false ∧ (xwp_t2 == xwp_n1) = false ∧ (xwp_t2 == xwp_v1) = false := by
    decide
  simp [xaw_st, xww_state, xaw_objs, List.lookup_cons, e]
theorem xaw_dom (q : Priority) (b : Bool) (cd : Domain) (o : Option ObjRef) (h : ∀ x, o = some x → ∃ t, (xaw_st q b cd o).kheap x = some (.tcb t) ∧ t.tcbDomain = cd) :
    XasDom wAagSX (xaw_st q b cd o) := ⟨h, (xaw_refined q b cd o).domMap⟩

/-- (i) the low domain switches to the observed `xwp_t1`; (ii) the high domain switches to `xwp_t2`, owner `some xwp_t2`
against `none`, FPU enabled against `fpuDisabled`. Both runs are the hypotheses `x ∈ …`, `y ∈ …` [P]. -/
theorem xaw_witness [X86HwP] : PolicyWfNI wAagSX ∧
    (∀ x y, x ∈ ((archSwitchToThread xwp_t1 : SMonad DetExt Unit) (xaw_st 0 false xwp_loD none)).1 →
      y ∈ ((archSwitchToThread xwp_t1 : SMonad DetExt Unit) (xaw_st 1 false xwp_loD none)).1 →
      PasRefined wAagSX (xaw_st 0 false xwp_loD none) ∧ PasRefined wAagSX (xaw_st 1 false xwp_loD none) ∧
      xaw_st 0 false xwp_loD none ≠ xaw_st 1 false xwp_loD none ∧ ReadsEquivX wAagSX x.2 y.2 ∧
      AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2) ∧
    (∀ x y, x ∈ ((archSwitchToThread xwp_t2 : SMonad DetExt Unit) (xaw_st 0 false xwp_hiD (some xwp_t2))).1 →
      y ∈ ((archSwitchToThread xwp_t2 : SMonad DetExt Unit) (xaw_st 0 true xwp_hiD none)).1 →
      PasRefined wAagSX (xaw_st 0 false xwp_hiD (some xwp_t2)) ∧ PasRefined wAagSX (xaw_st 0 true xwp_hiD none) ∧
      xaw_st 0 false xwp_hiD (some xwp_t2) ≠ xaw_st 0 true xwp_hiD none ∧ ReadsEquivX wAagSX x.2 y.2 ∧
      AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧ PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2) := by
  have none_ho : ∀ z, (none : Option ObjRef) = some z → z = xwp_t2 := fun _ h => by cases h
  have t12 : xwp_t2 ≠ xwp_t1 := by decide
  refine ⟨xwp_wfNI, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have ne : xaw_st 0 false xwp_loD none ≠ xaw_st 1 false xwp_loD none := fun h => by
      have := congrArg (fun s => s.kheap xwp_t2) h
      simp [xaw_k2, xaw_t2, xww_tcb] at this
    have hd := fun q => xaw_dom q false xwp_loD none (fun _ h => by cases h)
    obtain ⟨r, af, p1, p2⟩ := xaw_run none_ho none_ho ne (hd 0) (hd 1) (xaw_k1 ..) rfl (xaw_k1 ..) rfl hx hy
    refine ⟨xaw_refined .., xaw_refined .., ne, r, af, p1, p2, fun h => ?_⟩
    have k0 := xaw_keep (σ := xaw_st 0 false xwp_loD none) t12 (by simp [xaw_st]) hx
    have k1 := xaw_keep (σ := xaw_st 1 false xwp_loD none) t12 (by simp [xaw_st]) hy
    have := congrArg (fun s => s.kheap xwp_t2) h
    simp only [k0, k1, xaw_k2] at this
    simp [xaw_t2, xww_tcb] at this
  · have ne : xaw_st 0 false xwp_hiD (some xwp_t2) ≠ xaw_st 0 true xwp_hiD none := fun h => by
      have := congrArg (fun s => s.archState.x64CurrentFpuOwner) h
      simp [xaw_st] at this
    have ho : ∀ z, some xwp_t2 = some z → z = xwp_t2 := fun _ h => (Option.some.inj h).symm
    obtain ⟨r, af, p1, p2⟩ := xaw_run ho none_ho ne
      (xaw_dom 0 false xwp_hiD _ fun x h => by obtain rfl := Option.some.inj h; exact ⟨_, xaw_k2 .., rfl⟩)
      (xaw_dom 0 true xwp_hiD none fun _ h => by cases h) (xaw_k2 ..) rfl (xaw_k2 ..) rfl hx hy
    refine ⟨xaw_refined .., xaw_refined .., ne, r, af, p1, p2, fun h => ?_⟩
    have o0 := xaw_owner (xaw_k2 0 false xwp_hiD (some xwp_t2)) (Or.inr rfl) hx
    have o1 := xaw_owner (xaw_k2 0 true xwp_hiD none) (Or.inl (by simp [xaw_t2])) hy
    have := congrArg (fun s => s.archState.x64CurrentFpuOwner) h
    simp only [o0, o1] at this
    simp [xaw_st] at this

end

end Fl4Proofs.P4
