/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2g: the domain-switch witness, part 2 (the run of `scheduleChooseNewThread`)**. On a state with
the domain time up, the schedule `lo → hi`, no FPU owner, and the hidden thread alone in the high domain's queue, every run of
`scheduleChooseNewThread` ends with `xwp_t2` current (its schedule context unchanged), the current domain `hi`, and the FPU owner `some xwp_t2`
when `xwp_t2`'s FPU is enabled, `none` when it is disabled. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfWitSchedTopX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem xfe_upd_sc {f : Tcb → Tcb} (hf : ∀ t, (f t).tcbSchedContext = t.tcbSchedContext) {p : Option ObjRef}
    {K : ObjRef → Option KernelObject} {t : ObjRef} {x : Tcb} (h : K t = some (.tcb x)) :
    ∃ x', xfe_upd f p K t = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := by
  unfold xfe_upd
  split_ifs
  · exact ⟨f x, by simp [h, xfe_obj], hf x⟩
  · exact ⟨x, h, rfl⟩

theorem xfe_heap_sc {σ : State DetExt} {new : Option ObjRef} {t : ObjRef} {x : Tcb} (h : σ.kheap t = some (.tcb x)) :
    ∃ x', xfe_heap σ new t = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := by
  obtain ⟨x1, h1, d1⟩ := xfe_upd_sc (f := xfe_save (readFpuStateVal σ.machineState.machineStateRest)) (fun _ => rfl)
    (p := σ.archState.x64CurrentFpuOwner) h
  obtain ⟨x2, h2, d2⟩ := xfe_upd_sc (f := xfe_flag false) (fun _ => rfl) (p := σ.archState.x64CurrentFpuOwner) h1
  obtain ⟨x3, h3, d3⟩ := xfe_upd_sc (f := xfe_flag true) (fun _ => rfl) (p := new) h2
  exact ⟨x3, h3, d3.trans (d2.trans d1)⟩

/-- `archSwitchToThread t`: the candidate's TCB keeps its schedule context. -/
theorem arch_sc [X86HwP] {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {z : Unit × State DetExt}
    (hz : z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) :
    ∃ x', z.2.kheap t = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := by
  unfold archSwitchToThread at hz
  obtain ⟨y1, hy1, h1⟩ := bind_mem hz
  obtain ⟨c, e1⟩ := xas_setVmRoot t σ y1 hy1
  have hk1 : (xcb_setCr3 σ c).kheap t = some (.tcb x) := hk
  have hk1' : y1.2.kheap t = some (.tcb x) := by rw [e1]; exact hk1
  obtain ⟨u, hu, hl⟩ := xfe_lazy h1
  rw [e1] at hl
  rcases hl with ⟨_, M, e, _⟩ | ⟨_, _, M, e, _⟩ | ⟨_, _, M, e, _⟩
  · rw [e]; exact ⟨x, hk, rfl⟩
  · rw [e]; exact ⟨x, hk, rfl⟩
  · rw [e]
    exact xfe_heap_sc hk1

/-- `archSwitchToThread t` from a state without an FPU owner: the owner afterwards is `t` when its FPU is enabled, none when disabled. -/
theorem arch_own [X86HwP] {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (ho : σ.archState.x64CurrentFpuOwner = none) {z : Unit × State DetExt}
    (hz : z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) :
    z.2.archState.x64CurrentFpuOwner = (if TcbFlag.fpuDisabled ∈ x.tcbFlags then none else some t) := by
  by_cases hd : TcbFlag.fpuDisabled ∈ x.tcbFlags
  · rw [if_pos hd, xaw_owner hk (Or.inl hd) hz, ho]
  · rw [if_neg hd]
    unfold archSwitchToThread at hz
    obtain ⟨y1, hy1, h1⟩ := bind_mem hz
    obtain ⟨c, e1⟩ := xas_setVmRoot t σ y1 hy1
    have hk1 : (xcb_setCr3 σ c).kheap t = some (.tcb x) := hk
    obtain ⟨u, hu, hl⟩ := xfe_lazy h1
    rw [e1] at hl hu
    have ux : u = x := KernelObject.tcb.inj (Option.some.inj (hu.symm.trans hk1))
    subst ux
    rcases hl with ⟨hd', _⟩ | ⟨_, ho', _⟩ | ⟨_, _, M, e, _⟩
    · exact absurd hd' hd
    · exact absurd ho' (by show ¬ σ.archState.x64CurrentFpuOwner = some t; rw [ho]; simp)
    · rw [e]

theorem xsd_hi_ne : xwp_hiD ≠ xwp_loD := fun h => xwp_ne h.symm

/-- **`scheduleChooseNewThread` into the hidden domain**: the thread picked is `xwp_t2`. -/
theorem scn_wit [X86HwP] {σ : State DetExt} {x : Tcb} (hz : σ.domainTime = 0) (hdk : DomKeyX σ = (xsd_dl, 0, 0))
    (ho : σ.archState.x64CurrentFpuOwner = none) (hk : σ.kheap xwp_t2 = some (.tcb x)) (hsc : x.tcbSchedContext = some xwp_s2)
    (hq : ∀ p, σ.readyQueues xwp_hiD p = if p = 0 then [xwp_t2] else [])
    {f : Unit × State DetExt} (hf : f ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) σ).1) :
    f.2.curThread = xwp_t2 ∧ (∃ xs, f.2.kheap xwp_t2 = some (.tcb xs) ∧ xs.tcbSchedContext = some xwp_s2) ∧
      f.2.curDomain = xwp_hiD ∧ f.2.archState.x64CurrentFpuOwner = (if TcbFlag.fpuDisabled ∈ x.tcbFlags then none else some xwp_t2) := by
  unfold scheduleChooseNewThread at hf
  obtain ⟨a1, ha1, h1⟩ := bind_mem hf
  have e1 : a1 = (σ.domainTime, σ) := ha1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  have ex : f = ((), { c.2 with schedulerAction := .resumeCurThread }) := h3
  obtain ⟨-, hb⟩ := (when_memS ha2).resolve_right (fun h => h.1 hz)
  obtain ⟨p1, hp1, hp2⟩ := bind_mem hb
  obtain ⟨M, hM, -, -⟩ := xfe_switch (new := none) hp1
  have en := nextDomain_evalX hp2
  rw [en] at hc
  have hdk' : DomKeyX p1.2 = (xsd_dl, 0, 0) := by rw [hM]; exact hdk
  have hcd : (the (xsd_dl[1]?)) = (xwp_hiD, 5) := rfl
  have hn : ¬ (the (xsd_dl[1]?) = domainEndMarker) := by
    rw [hcd]; unfold domainEndMarker xwp_hiD; decide
  have hidx : ndIdxX (DomKeyX p1.2) = 1 := by
    rw [hdk']; unfold ndIdxX; exact if_neg hn
  have hcurD : (wuResetX (ndFX p1.2)).curDomain = xwp_hiD := by
    show (the (DomKeyX p1.2).1[ndIdxX (DomKeyX p1.2)]?).1 = _
    rw [hidx, hdk']; exact congrArg Prod.fst hcd
  have hrq : (wuResetX (ndFX p1.2)).readyQueues = σ.readyQueues := by rw [hM]; rfl
  have hkρ : (wuResetX (ndFX p1.2)).kheap xwp_t2 = some (.tcb x) := by
    rw [hM]
    show xfe_heap σ none xwp_t2 = _
    unfold xfe_heap
    rw [ho, xfe_upd_none, xfe_upd_none, xfe_upd_none]
    exact hk
  have hoρ : (wuResetX (ndFX p1.2)).archState.x64CurrentFpuOwner = none := by rw [hM]; rfl
  rcases chooseThread_casesX hc with ⟨he, -⟩ | ⟨hne, h1⟩
  · exfalso
    have := he 0
    rw [hrq, hcurD, hq 0] at this
    simp at this
  · have hmax : maxNonEmptyQueue ((wuResetX (ndFX p1.2)).readyQueues (wuResetX (ndFX p1.2)).curDomain) = [xwp_t2] := by
      rw [hrq, hcurD]
      have hs : {prio | σ.readyQueues xwp_hiD prio ≠ []} = {0} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hq p]
        by_cases h : p = 0 <;> simp [h]
      unfold maxNonEmptyQueue
      rw [hs]
      have h0 : setMax ({0} : Set Priority) = 0 := Set.mem_singleton_iff.mp (setMax_memX _ ⟨0, rfl⟩)
      rw [h0, hq 0]
      simp
    rw [hmax] at h1
    change c ∈ ((guardedSwitchTo xwp_t2 : SMonad DetExt Unit) (wuResetX (ndFX p1.2))).1 at h1
    obtain ⟨-, z, hz', e⟩ := guardedSwitchTo_evalX hkρ h1
    obtain ⟨x', hx', hx's⟩ := arch_sc hkρ hz'
    have F := (arch_factsX hkρ hz').2
    have O := arch_own hkρ hoρ hz'
    subst ex
    rw [e]
    exact ⟨rfl, ⟨x', hx', hx's.trans hsc⟩, F.1.trans hcurD, O⟩

end

end Fl4Proofs.P4
