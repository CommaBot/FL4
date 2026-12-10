/-
P4 (DESIGN.md §9), confidentiality **C10-V5 witnesses, slice C2 (`ConfWitSchedVcpuC2`)**: `archSwitchToThreadV_rr` (real VCPU restore, `setVmRoot`,
`lazyFpuRestore` loading the FPU) and `archSwitchToIdleThreadV_rr` (real VCPU disable) on the world of slice A, in the readable and the silent domain.
In each domain both runs switch to the same thread (`1`, resp. the hidden `3`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuC
import Fl4ProofsA64.P4.ConfWitSchedSome

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem c10s_mop {α : Type} {m : MachineMonad α} {s : State DetExt} {a : α} {ms : MachineState} (h : (a, ms) ∈ (m s.machineState).1) :
    (a, { s with machineState := ms }) ∈ ((doMachineOp m : SMonad DetExt α) s).1 :=
  bm ⟨(s.machineState, s), rfl, bm ⟨((a, ms), s), ⟨h, rfl⟩, bm ⟨((), { s with machineState := ms }), rfl, rfl⟩⟩⟩

theorem c10s_global (s : State DetExt) : ∃ ms, ((), { s with machineState := ms }) ∈ ((setGlobalUserVspace : SMonad DetExt Unit) s).1 := by
  obtain ⟨y, hy⟩ := ml_ex (setVSpaceRootImpl (addrFromKPPtr s.archState.armUsGlobalVspace) (ucast 64 vmidReserved)) s.machineState
  exact ⟨y.2, bm ⟨(s.archState.armUsGlobalVspace, s), rfl, c10s_mop hy⟩⟩

theorem c10s_vmRoot {s : State DetExt} {a : ObjRef} {x : Tcb} (hk : s.kheap a = some (.tcb x)) (hv : x.tcbVtable = .nullCap) :
    ∃ ms, ((), { s with machineState := ms }) ∈ ((setVmRoot a : SMonad DetExt Unit) s).1 := by
  have g : getCap (Z := DetExt) (a, tcbCnodeIndex 1) s = ({(.nullCap, s)}, False) :=
    getCap_tcb_null hk ((tcbCnodeMap_field x (by decide : 1 < 7)).trans (congrArg some hv))
  obtain ⟨ms, h⟩ := c10s_global s
  refine ⟨ms, ?_⟩
  unfold setVmRoot
  refine bm ⟨((a, tcbCnodeIndex 1), s), rfl, bm ⟨(.nullCap, s), by rw [g]; rfl, ?_⟩⟩
  exact ⟨(Except.error LookupFailure.invalidRoot, s), rfl, h⟩

/-- `lazyFpuRestore` of a thread with the FPU enabled and no FPU owner loads its FPU state and makes it the owner. -/
theorem c10s_lazy {s : State DetExt} {a : ObjRef} {x : Tcb} (hk : s.kheap a = some (.tcb x)) (hf : x.tcbFlags = ∅)
    (ho : s.archState.armCurrentFpuOwner = none) : ∃ y ∈ ((lazyFpuRestore a : SMonad DetExt Unit) s).1,
      y.2.archState.armCurrentVcpu = s.archState.armCurrentVcpu ∧ y.2.archState.armCurrentFpuOwner = some a ∧
      (∀ p, p ≠ a → y.2.kheap p = s.kheap p) ∧ ∃ x', y.2.kheap a = some (.tcb x') ∧ x'.tcbPriority = x.tcbPriority := by
  obtain ⟨e, he⟩ := ml_ex enableFpuImpl s.machineState
  let m1 : MachineState := { e.2 with fpuEnabled := true }
  let s1 : State DetExt := { s with machineState := m1 }
  let x1 : Tcb := { x with tcbArch := archTcbContextSet (archTcbContextGet x.tcbArch) x.tcbArch }
  let s2 := updKScD s1 a (.tcb x1)
  obtain ⟨w, hw⟩ := ml_ex (writeFpuStateImpl (archTcbContextGet x.tcbArch).userFpuState) { m1 with fpuState := (archTcbContextGet x.tcbArch).userFpuState }
  let s3 : State DetExt := { s2 with machineState := w.2 }
  let s4 : State DetExt := { s3 with archState := { s3.archState with armCurrentFpuOwner := some a } }
  let x2 : Tcb := { x1 with tcbArch := { x1.tcbArch with tcbCurFpu := true } }
  have k1 : s1.kheap a = some (.tcb x) := hk
  have k4 : s4.kheap a = some (.tcb x1) := by show Function.update s.kheap a _ a = _; rw [Function.update_self]
  refine ⟨((), updKScD s4 a (.tcb x2)), ?_, rfl, rfl, fun p hp => ?_, x2, ?_, rfl⟩
  · unfold lazyFpuRestore
    refine bm ⟨(x.tcbFlags, s), by rw [threadGet_eqAD _ hk]; rfl, ?_⟩
    rw [if_neg (by rw [hf]; simp)]
    refine bm ⟨(none, s), by rw [← ho]; rfl, ?_⟩
    rw [if_neg (by simp)]
    unfold switchLocalFpuOwner
    refine bm ⟨(none, s), by rw [← ho]; rfl, bm ⟨((), s1), c10s_mop (bm ⟨((), e.2), he, rfl⟩), bm ⟨((), s1), rfl, ?_⟩⟩⟩
    refine bm ⟨((), s3), ?_, ?_⟩
    · unfold loadFpuState
      refine bm ⟨((archTcbContextGet x.tcbArch).userFpuState, s2), ?_, c10s_mop
        (bm ⟨((), m1), ⟨rfl, rfl⟩, bm ⟨((), { m1 with fpuState := (archTcbContextGet x.tcbArch).userFpuState }), rfl, hw⟩⟩)⟩
      unfold asUser
      refine bm ⟨(x, s1), by rw [getTcb_oneAD k1]; rfl, bm ⟨(archTcbContextGet x.tcbArch, s1), rfl, ?_⟩⟩
      refine bm ⟨(((archTcbContextGet x.tcbArch).userFpuState, archTcbContextGet x.tcbArch), s1), ⟨rfl, rfl⟩, ?_⟩
      refine bm ⟨(x1, s1), rfl, bm ⟨((), s2), by rw [setObject_eqScD (o' := .tcb x1) k1 rfl]; rfl, rfl⟩⟩
    · unfold setArmCurrentFpuOwner
      refine bm ⟨(none, s3), by rw [show (none : Option ObjRef) = s3.archState.armCurrentFpuOwner from ho.symm]; rfl, bm ⟨((), s3), rfl, bm ⟨((), s4), rfl, ?_⟩⟩⟩
      show _ ∈ ((archThreadSet (fun y => { y with tcbCurFpu := true }) a : SMonad DetExt Unit) s4).1
      unfold archThreadSet
      exact bm ⟨(x1, s4), by rw [getTcb_oneAD k4]; rfl, by rw [setObject_eqScD (o' := .tcb x2) k4 rfl]; rfl⟩
  · show Function.update (Function.update s.kheap a (some (.tcb x1))) a (some (.tcb x2)) p = _
    rw [Function.update_of_ne hp, Function.update_of_ne hp]
  · show Function.update s4.kheap a (some (.tcb x2)) a = _
    rw [Function.update_self]

/-- A real `archSwitchToThread a` run from no current VCPU: restore `w`, set the VM root, load the FPU. -/
theorem c10s_exSw {a w : ObjRef} (hw : w ≠ 3) {q : Priority} {s : State DetExt} {x : Tcb} (hs : c10s_Q w none q s)
    (hk : s.kheap a = some (.tcb x)) (hv : x.tcbArch.tcbVcpu = some w) (hf : x.tcbFlags = ∅) (ht : x.tcbVtable = .nullCap) :
    ∃ y ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1, y.2.archState.armCurrentVcpu = some (w, true) ∧
      y.2.archState.armCurrentFpuOwner = some a ∧ ∃ t, y.2.kheap 3 = some (.tcb t) ∧ t.tcbPriority = q := by
  obtain ⟨u, hu, pu⟩ := (show Lv (c10s_Q w none q) (vcpuRestore w : SMonad DetExt Unit) by
    unfold vcpuRestore vcpuEnable restoreVirtTimer vcpuRestoreReg isIrqActive; c10s_lq hw) s hs
  let z : State DetExt := { u.2 with archState := { u.2.archState with armCurrentVcpu := some (w, true) } }
  have sw : ((), z) ∈ ((vcpuSwitch (some w) : SMonad DetExt Unit) s).1 := by
    unfold vcpuSwitch; dsimp only
    refine bm ⟨(none, s), by rw [← hs.2.2.2.1]; rfl, ?_⟩
    dsimp only
    exact bm ⟨u, hu, rfl⟩
  have zk : z.kheap a = some (.tcb x) := v5_swTcb (some w) s hk ((), z) sw
  obtain ⟨ms, hm⟩ := c10s_vmRoot zk ht
  obtain ⟨y, hy, yc, yo, yk, x', ya, yp⟩ := c10s_lazy (s := { z with machineState := ms }) zk hf pu.2.2.2.2
  refine ⟨y, ?_, yc, yo, ?_⟩
  · unfold archSwitchToThread
    refine bm ⟨(x, s), by rw [getTcb_oneAD hk]; rfl, ?_⟩
    rw [hv]
    exact bm ⟨((), z), sw, bm ⟨((), { z with machineState := ms }), hm, hy⟩⟩
  · by_cases e : a = 3
    · subst e
      have ex : x = c10s_t3L q := KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hs.2.1))
      exact ⟨x', ya, yp.trans (by rw [ex]; rfl)⟩
    · exact ⟨c10s_t3L q, (yk 3 (Ne.symm e)).trans pu.2.1, rfl⟩

/-- The single-state facts of a world state with no current VCPU. -/
theorem c10s_schedN (d : Domain) (th : ObjRef) {w : ObjRef} (q : Priority) (h : c10s_Inv w (c10s_W d th (some (w, true)) q)) :
    SchedV wAagS ExL.lo (c10s_W d th none q) where
  link := c10s_link _ _ _ _
  vdom _ _ e := (nomatch e)
  lab := (c10s_schedV h).lab
  idleT _ := rfl
  sil := c10s_masked _ _ _ _
  smask _ := rfl

/-- Two real runs with `SchedEq`, `AffectsEquiv` and different outcomes. -/
def c10s_Two (m n : SMonad DetExt Unit) (s t : State DetExt) : Prop :=
  ∃ x ∈ (m s).1, ∃ y ∈ (n t).1, SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2

theorem c10s_ne3 {x y : State DetExt} {q q' : Priority} (hne : q ≠ q') (hx : ∃ t, x.kheap 3 = some (.tcb t) ∧ t.tcbPriority = q)
    (hy : ∃ t, y.kheap 3 = some (.tcb t) ∧ t.tcbPriority = q') : x ≠ y := fun h => by
  obtain ⟨a, ka, pa⟩ := hx
  obtain ⟨b, kb, pb⟩ := hy
  subst h
  obtain rfl : a = b := KernelObject.tcb.inj (Option.some.inj (ka.symm.trans kb))
  exact hne (pa.symm.trans pb)

theorem c10s_sw (d : Domain) (th a w : ObjRef) (hw : w ≠ 3) (inv : ∀ p, c10s_Inv w (c10s_W d th (some (w, true)) p))
    (vc : ∀ p, ∃ g, (c10s_W d th none p).kheap w = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none)
    (X : Priority → Tcb) (hk : ∀ p, (c10s_W d th none p).kheap a = some (.tcb (X p)))
    (hX : ∀ p, (X p).tcbArch.tcbVcpu = some w ∧ (X p).tcbFlags = ∅ ∧ (X p).tcbVtable = .nullCap ∧ (X p).tcbDomain = d)
    {q q' : Priority} (hne : q ≠ q') : c10s_Two (archSwitchToThread a) (archSwitchToThread a) (c10s_W d th none q) (c10s_W d th none q') := by
  have Q : ∀ p, c10s_Q w none p (c10s_W d th none p) := fun p => ⟨c10s_ref _ _ _ _, (c10s_k _ _ _ _).2.1, vc p, rfl, rfl⟩
  obtain ⟨x, hx, -, -, x3⟩ := c10s_exSw hw (Q q) (hk q) (hX q).1 (hX q).2.1 (hX q).2.2.1
  obtain ⟨y, hy, -, -, y3⟩ := c10s_exSw hw (Q q') (hk q') (hX q').1 (hX q').2.1 (hX q').2.2.1
  have P := c10s_pair d th none hne
  have r := archSwitchToThreadV_rr (aag := wAagS) (l := ExL.lo) P.1.sched P.2.1 (c10s_schedN d th q (inv q)) (c10s_schedN d th q' (inv q'))
    (c10s_vrel _ _ _ _ _) (c10s_fpuDom _ _ _ _) (c10s_fpuDom _ _ _ _) (c10s_ref _ _ _ _).domMap (c10s_ref _ _ _ _).domMap c10s_distinct hcls_w
    (hk q) (hk q') (Or.inl rfl) (hX q).2.2.2 (hX q').2.2.2 hx hy
  exact ⟨x, hx, y, hy, r.1, r.2, c10s_ne3 hne x3 y3⟩

/-- A real `archSwitchToIdleThread` run with the active VCPU `w`: disable it, install the global VSpace. -/
theorem c10s_exIdle {w : ObjRef} (hw : w ≠ 3) {q : Priority} {s : State DetExt} (hs : c10s_Q w (some (w, true)) q s) :
    ∃ y ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) s).1, y.2.archState.armCurrentVcpu = some (w, false) ∧
      ∃ t, y.2.kheap 3 = some (.tcb t) ∧ t.tcbPriority = q := by
  obtain ⟨u, hu, pu⟩ := (show Lv (c10s_Q w (some (w, true)) q) (vcpuDisable (some w) : SMonad DetExt Unit) by
    unfold vcpuDisable disableVirtTimer vgicUpdate vcpuSaveReg; dsimp only; c10s_lq hw) s hs
  let z : State DetExt := { u.2 with archState := { u.2.archState with armCurrentVcpu := some (w, false) } }
  have sw : ((), z) ∈ ((vcpuSwitch none : SMonad DetExt Unit) s).1 := by
    unfold vcpuSwitch; dsimp only
    refine bm ⟨(some (w, true), s), by rw [← hs.2.2.2.1]; rfl, ?_⟩
    dsimp only
    refine bm ⟨((), z), ?_, rfl⟩
    unfold NonDet.when
    rw [if_pos rfl]
    exact bm ⟨u, hu, rfl⟩
  obtain ⟨ms, hm⟩ := c10s_global z
  refine ⟨((), { z with machineState := ms }), ?_, rfl, c10s_t3L q, pu.2.1, rfl⟩
  unfold archSwitchToIdleThread
  exact bm ⟨((), z), sw, hm⟩

theorem c10s_idle (d : Domain) (th w : ObjRef) (hw : w ≠ 3) (inv : ∀ p, c10s_Inv w (c10s_W d th (some (w, true)) p))
    (vc : ∀ p, ∃ g, (c10s_W d th (some (w, true)) p).kheap w = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none)
    {q q' : Priority} (hne : q ≠ q') :
    c10s_Two archSwitchToIdleThread archSwitchToIdleThread (c10s_W d th (some (w, true)) q) (c10s_W d th (some (w, true)) q') := by
  have Q : ∀ p, c10s_Q w (some (w, true)) p (c10s_W d th (some (w, true)) p) := fun p =>
    ⟨c10s_ref _ _ _ _, (c10s_k _ _ _ _).2.1, vc p, rfl, rfl⟩
  obtain ⟨x, hx, -, x3⟩ := c10s_exIdle hw (Q q)
  obtain ⟨y, hy, -, y3⟩ := c10s_exIdle hw (Q q')
  have P := c10s_pair d th (some (w, true)) hne
  have r := archSwitchToIdleThreadV_rr (aag := wAagS) (l := ExL.lo) P.1.sched P.2.1 (c10s_schedV (inv q)) (c10s_schedV (inv q'))
    (c10s_vrel _ _ _ _ _) (c10s_ref _ _ _ _).domMap (c10s_ref _ _ _ _).domMap c10s_distinct hcls_w hx hy
  exact ⟨x, hx, y, hy, r.1, r.2, c10s_ne3 hne x3 y3⟩

/-- Entry pair with no current VCPU, then both `archSwitchToThread` and (from the active VCPU `w`) `archSwitchToIdleThread`. -/
def c10s_Both (d : Domain) (th a w : ObjRef) (q q' : Priority) : Prop :=
  PasRefined wAagS (c10s_W d th none q) ∧ PasRefined wAagS (c10s_W d th none q') ∧ c10s_W d th none q ≠ c10s_W d th none q' ∧
  c10s_Two (archSwitchToThread a) (archSwitchToThread a) (c10s_W d th none q) (c10s_W d th none q') ∧
  c10s_Pair w (c10s_W d th (some (w, true)) q) (c10s_W d th (some (w, true)) q') ∧
  c10s_Two archSwitchToIdleThread archSwitchToIdleThread (c10s_W d th (some (w, true)) q) (c10s_W d th (some (w, true)) q')

/-- **`archSwitchToThreadV_rr` and `archSwitchToIdleThreadV_rr` on the world**, readable domain (thread `1`, VCPU `6`) and silent (thread `3`, VCPU `8`). -/
theorem c10s_switch_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧ (wAagS.canReadDomain loD ∧ c10s_Both loD 1 1 6 q q') ∧ (¬ wAagS.canReadDomain hiD ∧ c10s_Both hiD 3 3 8 q q') := by
  have W := c10s_world hne
  have k6 : ∀ (d : Domain) (th : ObjRef) (c) (p : Priority), ∃ g, (c10s_W d th c p).kheap 6 = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none :=
    fun _ _ _ _ => ⟨vLk, (c10s_k _ _ _ _).2.2.1, rfl⟩
  have k8 : ∀ (d : Domain) (th : ObjRef) (c) (p : Priority), ∃ g, (c10s_W d th c p).kheap 8 = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none :=
    fun _ _ _ _ => ⟨c10s_v8L, (c10s_k _ _ _ _).2.2.2, rfl⟩
  refine ⟨W.1, ⟨c10s_loRead, c10s_ref _ _ _ _, c10s_ref _ _ _ _, (c10s_pair _ _ _ hne).2.2, ?_, W.2.1.2.2,
      c10s_idle _ _ _ (by decide) c10s_invLo (k6 _ _ _) hne⟩,
    c10s_hiUnread, c10s_ref _ _ _ _, c10s_ref _ _ _ _, (c10s_pair _ _ _ hne).2.2, ?_, W.2.2.2.2, c10s_idle _ _ _ (by decide) c10s_invHi (k8 _ _ _) hne⟩
  · exact c10s_sw _ _ 1 6 (by decide) c10s_invLo (k6 _ _ _) (fun _ => tLk) (fun _ => (c10s_k _ _ _ _).1) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hne
  · exact c10s_sw _ _ 3 8 (by decide) c10s_invHi (k8 _ _ _) c10s_t3L (fun _ => (c10s_k _ _ _ _).2.1) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hne

end

end Fl4ProofsA64.P4
