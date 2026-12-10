/-
P4 (DESIGN.md §9), confidentiality **C11-W1 B(ii) (`ConfWitSchedVcpuAsym`)**: **two different silent candidates** for `archSwitchToThreadV_rr`.
The hidden-domain world of `ConfWitSchedVcpuA` with no current VCPU, plus a second silent thread without a VCPU at `idleScPtr` (a free
hidden address of `wAagS`). One run switches to thread `3` and restores VCPU `8`, the other switches to the new thread. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuC2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

def c11a_t : Tcb := { tcbF .running none with tcbDomain := hiD }
abbrev c11a_W (q : Priority) : State DetExt := updK (c10s_W hiD 3 none q) idleScPtr (.tcb c11a_t)

theorem c11a_free (q : Priority) : (c10s_W hiD 3 none q).kheap idleScPtr = none := by
  cases h : (c10s_W hiD 3 none q).kheap idleScPtr with
  | none => rfl
  | some ko =>
    rcases c10s_obj h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> exact absurd e (by decide)

theorem c11a_keep {q : Priority} {p : ObjRef} (hp : p ≠ idleScPtr) : (c11a_W q).kheap p = (c10s_W hiD 3 none q).kheap p :=
  Function.update_of_ne hp _ _

theorem c11a_new (q : Priority) : (c11a_W q).kheap idleScPtr = some (.tcb c11a_t) := by rw [updK_kheap, Function.update_self]

theorem c11a_obj {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (c11a_W q).kheap p = some ko) :
    (p = idleScPtr ∧ ko = .tcb c11a_t) ∨ (c10s_W hiD 3 none q).kheap p = some ko := by
  by_cases hp : p = idleScPtr
  · subst hp
    exact Or.inl ⟨rfl, (Option.some.inj ((c11a_new q).symm.trans h)).symm⟩
  · exact Or.inr ((c11a_keep hp).symm.trans h)

theorem c11a_old {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (c10s_W hiD 3 none q).kheap p = some ko) :
    (c11a_W q).kheap p = some ko :=
  (c11a_keep fun e => by rw [e, c11a_free] at h; cases h).trans h

theorem c11a_va (q : Priority) (v : ObjRef) : vcpuAt (c11a_W q) v = vcpuAt (c10s_W hiD 3 none q) v := by
  by_cases hv : v = idleScPtr
  · subst hv
    unfold vcpuAt
    rw [c11a_new, c11a_free]
  · unfold vcpuAt
    rw [c11a_keep hv]

theorem c11a_silent : Silent wAagS ExL.lo idleScPtr :=
  have nr : ¬ wAagS.canRead idleScPtr := fun h => by
    have := gD_reads (d := wAagS.objAbs idleScPtr) h
    simp [wAagS] at this
  ⟨nr, fun h => nr (by have := gD_reads (d := wAagS.objAbs idleScPtr) h.2; simp [wAagS] at this)⟩

theorem c11a_ref (q : Priority) : PasRefined wAagS (c11a_W q) := by
  have ne : NoEdgeObj (some (.tcb c11a_t)) := by
    refine ⟨fun idx cap h => ?_, fun t h => ?_, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ _ h => (nomatch h), fun e h => ?_, fun r h => ?_⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [c11a_t, tcbF, defaultTcb, ExtTcb.default]
    · cases h; simp [c11a_t, tcbF, tcbStToAuth, defaultTcb, defaultArchTcb, ExtTcb.default]
    · simp [PteIn] at h
    · simp [PoolEnt] at h
  have ch : ∀ x, (c11a_W q).kheap x ≠ (c10s_W hiD 3 none q).kheap x → x = idleScPtr := fun x h =>
    Classical.byContradiction fun e => h (c11a_keep e)
  refine PasRefined.of_noEdgeHeap (c10s_ref hiD 3 none q) (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
  · rw [ch x h, c11a_new]; exact ne
  · rw [ch x h] at hk ⊢
    rw [c11a_new] at hk
    cases hk
    show wAagS.objAbs idleScPtr ∈ wAagS.domainAbs hiD
    simp [wAagS]

theorem c11a_schedV (q : Priority) : SchedV wAagS ExL.lo (c11a_W q) :=
  have N := c10s_schedN hiD 3 q (c10s_invHi q)
  { link := ⟨fun t tcb v e1 e2 => by
        rcases c11a_obj e1 with ⟨-, h⟩ | h
        · cases h; cases e2
        · obtain ⟨vc, hv, ht⟩ := N.link.1 t tcb v h e2
          exact ⟨vc, (c11a_va q v).trans hv, ht⟩,
      fun v g t e1 e2 => by
        obtain ⟨tcb, hk, ht⟩ := N.link.2 v g t ((c11a_va q v).symm.trans e1) e2
        exact ⟨tcb, c11a_old hk, ht⟩⟩
    vdom := fun _ _ e => (nomatch e)
    lab := fun t x v hk hv => by
      rcases c11a_obj hk with ⟨-, h⟩ | h
      · cases h; cases hv
      · exact N.lab t x v h hv
    idleT := N.idleT
    sil := fun v g hs hv => N.sil v g hs ((c11a_va q v).symm.trans hv)
    smask := N.smask }

/-- A real `archSwitchToThread a` run to a thread without a VCPU from no current VCPU. -/
theorem c11a_exNone {a : ObjRef} {s : State DetExt} {x : Tcb} (hk : s.kheap a = some (.tcb x)) (hv : x.tcbArch.tcbVcpu = none)
    (hf : x.tcbFlags = ∅) (ht : x.tcbVtable = .nullCap) (hc : s.archState.armCurrentVcpu = none) (ho : s.archState.armCurrentFpuOwner = none) :
    ∃ y ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1, y.2.archState.armCurrentVcpu = none := by
  have sw : ((), s) ∈ ((vcpuSwitch none : SMonad DetExt Unit) s).1 := by
    unfold vcpuSwitch; dsimp only
    refine bm ⟨(none, s), by rw [← hc]; rfl, ?_⟩
    dsimp only
    exact Set.mem_singleton _
  obtain ⟨ms, hm⟩ := c10s_vmRoot hk ht
  obtain ⟨y, hy, yc, -⟩ := c10s_lazy (s := { s with machineState := ms }) hk hf ho
  refine ⟨y, ?_, yc.trans hc⟩
  unfold archSwitchToThread
  refine bm ⟨(x, s), by rw [getTcb_oneAD hk]; rfl, ?_⟩
  rw [hv]
  exact bm ⟨((), s), sw, bm ⟨((), { s with machineState := ms }), hm, hy⟩⟩

/-- **`archSwitchToThreadV_rr` on two different silent candidates**: one run switches to thread `3` (VCPU `8` restored), the other to the
VCPU-less thread at `idleScPtr`; the outcomes are related and differ. -/
theorem c11a_switch_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧ ¬ wAagS.canReadDomain hiD ∧ (3 : ObjRef) ≠ idleScPtr ∧ Silent wAagS ExL.lo 3 ∧ Silent wAagS ExL.lo idleScPtr ∧
    PasRefined wAagS (c11a_W q) ∧ PasRefined wAagS (c11a_W q') ∧ c11a_W q ≠ c11a_W q' ∧
    ∃ x ∈ ((archSwitchToThread 3 : SMonad DetExt Unit) (c11a_W q)).1,
    ∃ y ∈ ((archSwitchToThread idleScPtr : SMonad DetExt Unit) (c11a_W q')).1,
      x.2.archState.armCurrentVcpu = some (8, true) ∧ y.2.archState.armCurrentVcpu = none ∧
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have k3 : ∀ p, (c11a_W p).kheap 3 = some (.tcb (c10s_t3L p)) := fun p => c11a_old (c10s_k hiD 3 none p).2.1
  have P := c10s_pair hiD 3 none hne
  have fpu : ∀ p, FpuDom (c11a_W p) := fun p x h => by
    have e : (c11a_W p).archState.armCurrentFpuOwner = none := rfl
    rw [e] at h; cases h
  obtain ⟨x, hx, xc, -⟩ := c10s_exSw (a := 3) (w := 8) (by decide) (q := q) (s := c11a_W q)
    ⟨c11a_ref q, k3 q, ⟨c10s_v8L, c11a_old (c10s_k hiD 3 none q).2.2.2, rfl⟩, rfl, rfl⟩ (k3 q) rfl rfl rfl
  obtain ⟨y, hy, yc⟩ := c11a_exNone (c11a_new q') rfl rfl rfl rfl rfl
  have r := archSwitchToThreadV_rr (aag := wAagS) (l := ExL.lo)
    (P.1.write_same idleScPtr (ko := .tcb c11a_t) (fun _ h => KernelObject.noConfusion h)).sched
    (P.2.1.write_same idleScPtr (ko := .tcb c11a_t) (fun _ h => KernelObject.noConfusion h))
    (c11a_schedV q) (c11a_schedV q') (c10s_vrel hiD 3 none q q') (fpu q) (fpu q') (c11a_ref q).domMap (c11a_ref q').domMap
    c10s_distinct hcls_w (k3 q) (c11a_new q')
    (Or.inr ⟨fun h => h.elim silent3.1 silent3.2, fun h => h.elim c11a_silent.1 c11a_silent.2⟩) rfl rfl hx hy
  refine ⟨wAagS_wfNI, c10s_hiUnread, by decide, silent3, c11a_silent, c11a_ref q, c11a_ref q', fun h => hne ?_,
    x, hx, y, hy, xc, yc, r.1, r.2, fun h => ?_⟩
  · have e := (k3 q).symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (k3 q'))
    exact congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e))
  · rw [h, yc] at xc; cases xc

end

end Fl4ProofsA64.P4
