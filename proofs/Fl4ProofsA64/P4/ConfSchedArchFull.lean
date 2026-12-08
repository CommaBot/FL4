/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a-full: `archSwitchToThread` with no FPU `[S]`** (only the VCPU-free `[S]` remains).

`archSwitchToThread_full_rr`: for two candidates that are the same observed thread, or both unobserved by the subject and by `l`, the two runs keep `ReadsEquiv` and `AffectsEquiv`, FPU-disabled or
FPU-enabled alike (each flag combination, including the mixed one). Observed candidate: the two runs take the same branch (`archSwitchToThread_rr` / `lazyFpuRestore_rr`). Unobserved candidate: each run is
equivalent to its own start (`switch_silent`), because the FPU owner is unobserved: `FpuDom` puts it in the current domain, `domMap` and `DomainsDistinct` give that domain one label (`owner_silent`).
Premises: the VCPU-free **[S]** (no current VCPU, the candidate has none), `FpuDom` on both states, `PasRefined.domMap` in the raw form, `DomainsDistinct`, the candidate in the current domain.
-/
import Fl4ProofsA64.P4.ConfSchedArchFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **A step that only rewrites unobserved state** is `StatesEquivFor` to its own start: the heap is rewritten TCB-to-TCB and agrees on the observed objects, the arch state keeps
the fields the equivalences read (`ArchKeep`), the machine memory/devices/VCPU state are kept, and the hardware FPU view of the observed objects is unchanged. -/
theorem StatesEquivFor.ofFpu {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} (σ : State DetExt)
    (K : ObjRef → Option KernelObject) (M : MachineState) (A : ArchState)
    (hk : ∀ x, P x → K x = σ.kheap x) (hc : ∀ p, K p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ K p = some (.tcb t'))
    (hm : M.underlyingMemory = σ.machineState.underlyingMemory ∧ M.deviceState = σ.machineState.deviceState ∧ M.vcpuState = σ.machineState.vcpuState)
    (ht : A.armAsidTable = σ.archState.armAsidTable) (hvc : A.armCurrentVcpu = σ.archState.armCurrentVcpu)
    (hn : A.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs) (hf : ∀ x, P x → hwFpuOf { σ with kheap := K, machineState := M, archState := A } x = hwFpuOf σ x) :
    StatesEquivFor P Q R S σ { σ with kheap := K, machineState := M, archState := A } := by
  have hp : ∀ p, asidPoolOf { σ with kheap := K, machineState := M, archState := A } p = asidPoolOf σ p := fun p => by
    rcases hc p with h | ⟨t, t', h1, h2⟩
    · simp [asidPoolOf, h]
    · simp [asidPoolOf, h1, h2]
  have hv : ∀ p, vcpuAt { σ with kheap := K, machineState := M, archState := A } p = vcpuAt σ p := fun p => by
    rcases hc p with h | ⟨t, t', h1, h2⟩
    · simp [vcpuAt, h]
    · simp [vcpuAt, h1, h2]
  exact
    { kheap := fun x hx => (hk x hx).symm
      machine := ⟨fun x _ => hm.1.symm ▸ rfl, fun x _ => hm.2.1.symm ▸ rfl⟩
      cdt := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun c _ _ => ⟨congrFun ht.symm _, fun p _ => ⟨by rw [hp], fun q q' h1 h2 => by rw [hp, h1] at h2; cases h2; rfl⟩⟩
      hyp := fun x _ => ⟨hn.symm, by rw [hvc], by simp [hwVcpuOf, hv, hm.2.2, hvc, hn]⟩
      fpu := fun x hx => (hf x hx).symm
      releaseQueue := rfl }

theorem ofFpu2 {aag : PASA L} {l : L} (σ : State DetExt) (K : ObjRef → Option KernelObject) (M : MachineState) (A : ArchState)
    (hk : ∀ x, aag.canRead x ∨ aag.canAffect l x → K x = σ.kheap x)
    (hc : ∀ p, K p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ K p = some (.tcb t'))
    (hm : M.underlyingMemory = σ.machineState.underlyingMemory ∧ M.deviceState = σ.machineState.deviceState ∧ M.vcpuState = σ.machineState.vcpuState)
    (hm2 : M.irqState = σ.machineState.irqState ∧ M.timeState = σ.machineState.timeState ∧
      M.lastMachineTime = σ.machineState.lastMachineTime ∧ M.irqMasks = σ.machineState.irqMasks)
    (ht : A.armAsidTable = σ.archState.armAsidTable) (hvc : A.armCurrentVcpu = σ.archState.armCurrentVcpu)
    (hn : A.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs)
    (hf : ∀ x, aag.canRead x ∨ aag.canAffect l x → hwFpuOf { σ with kheap := K, machineState := M, archState := A } x = hwFpuOf σ x) :
    ReadsEquiv aag σ { σ with kheap := K, machineState := M, archState := A } ∧
      AffectsEquiv aag l σ { σ with kheap := K, machineState := M, archState := A } := by
  have lab : ∀ {d x}, SubjectReads aag.policy aag.subject d → (aag.objAbs x = d) → aag.canRead x := fun hd e => by
    show SubjectReads aag.policy aag.subject (aag.objAbs _)
    rw [e]; exact hd
  have hS : ∀ d, SubjectReads aag.policy aag.subject d → StatesEquivForLabels aag (· = d) σ { σ with kheap := K, machineState := M, archState := A } :=
    fun d hd => StatesEquivFor.ofFpu σ K M A (fun x e => hk x (Or.inl (lab hd e))) hc hm ht hvc hn (fun x e => hf x (Or.inl (lab hd e)))
  exact ⟨{ ReadsEquiv.refl aag σ with
      states := hS
      irqState := hm2.1.symm
      timeState := hm2.2.1.symm
      lastMachineTime := hm2.2.2.1.symm
      irqMasks := hm2.2.2.2.symm },
    fun hc' => StatesEquivFor.ofFpu σ K M A (fun x hx => hk x (Or.inr ⟨hc', hx⟩)) hc hm ht hvc hn (fun x hx => hf x (Or.inr ⟨hc', hx⟩))⟩

/-- `archSwitchToThread` up to the FPU step: `vcpuSwitch` (no-op, **[S]**) and `setVmRoot` leave a `swF` state from which `lazyFpuRestore` runs. -/
theorem switch_prefix {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb)) (hc : σ.archState.armCurrentVcpu = none)
    (hv : tcb.tcbArch.tcbVcpu = none) {x : Unit × State DetExt} (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    ∃ a' mr, ArchKeep a' σ ∧ x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) (swF σ a' mr σ.machineState.fpuEnabled)).1 := by
  unfold archSwitchToThread at h
  obtain ⟨⟨t1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy1
  simp only at hg hs
  have ht1 : t1 = tcb := by
    have : getTcb a σ = some tcb := by simp [getTcb, readObject, hk]
    rw [this] at hg
    exact (Option.some.inj hg).symm
  rw [hs, ht1, hv] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := vcpuSwitch_none_eval hc hy2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨a', mr', t', v', n', o', e3⟩ := setVmRoot_sw a σ y3 hy3
  exact ⟨a', mr', ⟨t', v', n', o'⟩, by rw [← e3]; exact h3⟩

/-- With `FpuDom`, the FPU owner shares the (single) label of the current domain with a candidate of that domain: it is unobserved when the candidate is. -/
theorem owner_silent {aag : PASA L} {l : L} {σ : State DetExt} {a : ObjRef} {tA : Tcb}
    (hdm : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain) (hd : aag.DomainsDistinct) (hf : FpuDom σ)
    (hk : σ.kheap a = some (.tcb tA)) (hda : tA.tcbDomain = σ.curDomain) (hs : ¬ (aag.canRead a ∨ aag.canAffect l a)) :
    ∀ o, σ.archState.armCurrentFpuOwner = some o → ¬ (aag.canRead o ∨ aag.canAffect l o) := by
  intro o ho hq
  obtain ⟨tO, hko, hdo⟩ := hf o ho
  obtain ⟨l0, e⟩ := hd tA.tcbDomain
  have h1 := hdm a tA hk
  have h2 := hdm o tO hko
  rw [hdo, ← hda, e] at h2
  rw [e] at h1
  have eo : aag.objAbs o = aag.objAbs a := (show aag.objAbs o = l0 from h2).trans (show aag.objAbs a = l0 from h1).symm
  apply hs
  rcases hq with hq | hq
  · exact Or.inl (by show SubjectReads aag.policy aag.subject (aag.objAbs a); rw [← eo]; exact hq)
  · exact Or.inr ⟨hq.1, by rw [← eo]; exact hq.2⟩

theorem swR_equiv {aag : PASA L} {l : L} {σ : State DetExt} {a' : ArchState} (mr : MachineStateRest) (ka : ArchKeep a' σ) :
    ReadsEquiv aag σ (swF σ a' mr σ.machineState.fpuEnabled) ∧ AffectsEquiv aag l σ (swF σ a' mr σ.machineState.fpuEnabled) :=
  ofFpu2 σ σ.kheap (swF σ a' mr σ.machineState.fpuEnabled).machineState a' (fun _ _ => rfl) (fun _ => Or.inl rfl) ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩ ka.tbl ka.vcpu ka.nlr (fun x _ => by simp [hwFpuOf, swF, ka.own])

/-- A candidate unobserved by the subject and by `l`, with an unobserved FPU owner: each run is `ReadsEquiv`/`AffectsEquiv` to its own start. -/
theorem switch_silent {aag : PASA L} {l : L} {σ : State DetExt} {a : ObjRef} {tA : Tcb} (hk : σ.kheap a = some (.tcb tA))
    (hc : σ.archState.armCurrentVcpu = none) (hv : tA.tcbArch.tcbVcpu = none)
    (hown : ∀ o, σ.archState.armCurrentFpuOwner = some o → ¬ (aag.canRead o ∨ aag.canAffect l o))
    (hs : ¬ (aag.canRead a ∨ aag.canAffect l a)) {x : Unit × State DetExt} (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    ReadsEquiv aag σ x.2 ∧ AffectsEquiv aag l σ x.2 := by
  by_cases hf : TcbFlag.fpuDisabled ∈ tA.tcbFlags
  · obtain ⟨a', mr, ka, e⟩ := archSwitchToThread_eval ⟨hc, tA, hk, hv, hf⟩ h
    rw [e]
    exact ofFpu2 σ σ.kheap (swF σ a' mr false).machineState a' (fun _ _ => rfl) (fun _ => Or.inl rfl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ka.tbl ka.vcpu ka.nlr (fun x hx => by
        have hne : σ.archState.armCurrentFpuOwner ≠ some x := fun ho => hown x ho hx
        simp [hwFpuOf, ka.own, hne])
  · obtain ⟨a', mr, ka, hl⟩ := switch_prefix hk hc hv h
    obtain ⟨mr2, e⟩ := lazyFpuOn_eval (σ := swF σ a' mr σ.machineState.fpuEnabled) hk hf hl
    rw [e]
    have hn1 : ∀ o, (swF σ a' mr σ.machineState.fpuEnabled).archState.armCurrentFpuOwner = some o → ¬ (aag.canRead o ∨ aag.canAffect l o) :=
      fun o ho => hown o (by simpa [swF, ka.own] using ho)
    have h2 := ofFpu2 (aag := aag) (l := l) (swF σ a' mr σ.machineState.fpuEnabled) (fpuPost (swF σ a' mr σ.machineState.fpuEnabled) a tA mr2).kheap
      (fpuPost (swF σ a' mr σ.machineState.fpuEnabled) a tA mr2).machineState (fpuPost (swF σ a' mr σ.machineState.fpuEnabled) a tA mr2).archState
      (fun x hx => by
        have hne : x ≠ a := fun e' => hs (e' ▸ hx)
        by_cases c : (swF σ a' mr σ.machineState.fpuEnabled).archState.armCurrentFpuOwner ≠ some a
        · simp [fpuPost, c, Function.update_of_ne hne, fpuKh_other _ (fun ho => hn1 x ho hx)]
        · simp [fpuPost, c])
      (fun p => fpuPost_cases (σ := swF σ a' mr σ.machineState.fpuEnabled) (mr := mr2) hk p) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      (fun x hx => by
        have hne : a ≠ x := fun e' => hs (e' ▸ hx)
        have hno : ¬ (swF σ a' mr σ.machineState.fpuEnabled).archState.armCurrentFpuOwner = some x := fun ho => hn1 x ho hx
        simp [hwFpuOf, fpuPost, hne, hno])
    have h1 := swR_equiv (aag := aag) (l := l) mr ka
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- **`archSwitchToThread`**, with no FPU `[S]` (only the VCPU-free `[S]`): the candidate is the same observed thread in both runs, or unobserved in both; in the
unobserved case the candidate's domain is the current domain and `FpuDom` puts the FPU owner in that domain, whose single label is unobserved. -/
theorem archSwitchToThread_full_rr {aag : PASA L} {l : L} {s t : State DetExt} {a b : ObjRef} {tA tB : Tcb} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hcs : s.archState.armCurrentVcpu = none) (hct : t.archState.armCurrentVcpu = none)
    (hka : s.kheap a = some (.tcb tA)) (hkb : t.kheap b = some (.tcb tB)) (hva : tA.tcbArch.tcbVcpu = none) (hvb : tB.tcbArch.tcbVcpu = none)
    (hsw : a = b ∨ (¬ (aag.canRead a ∨ aag.canAffect l a) ∧ ¬ (aag.canRead b ∨ aag.canAffect l b)))
    (hds : ∀ p y, s.kheap p = some (.tcb y) → aag.objAbs p ∈ aag.domainAbs y.tcbDomain)
    (hdt : ∀ p y, t.kheap p = some (.tcb y) → aag.objAbs p ∈ aag.domainAbs y.tcbDomain) (hd : aag.DomainsDistinct)
    (hfs : FpuDom s) (hft : FpuDom t) (hda : tA.tcbDomain = s.curDomain) (hdb : tB.tcbDomain = t.curDomain)
    {p q : Unit × State DetExt} (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1)
    (hq : q ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) : ReadsEquiv aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  by_cases hQ : aag.canRead a ∨ aag.canAffect l a
  · obtain rfl : a = b := hsw.resolve_right fun h => h.1 hQ
    obtain rfl : tA = tB := by
      have h0 := kheap_eq_of_obs hI hA hQ
      rw [hka, hkb] at h0
      exact KernelObject.tcb.inj (Option.some.inj h0)
    by_cases hf : TcbFlag.fpuDisabled ∈ tA.tcbFlags
    · exact archSwitchToThread_rr hI hA ⟨hcs, tA, hka, hva, hf⟩ ⟨hct, tA, hkb, hvb, hf⟩ hp hq
    · obtain ⟨a1, m1, k1, hl1⟩ := switch_prefix hka hcs hva hp
      obtain ⟨a2, m2, k2, hl2⟩ := switch_prefix hkb hct hvb hq
      have e1 := swR_equiv (aag := aag) (l := l) m1 k1
      have e2 := swR_equiv (aag := aag) (l := l) m2 k2
      exact lazyFpuRestore_rr (e1.1.symm.trans (hI.trans e2.1)) (e1.2.symm.trans (hA.trans e2.2)) hka hkb hf hf (Or.inl rfl) hl1 hl2
  · have hQ' : ¬ (aag.canRead b ∨ aag.canAffect l b) := hsw.elim (fun e => e ▸ hQ) (·.2)
    obtain ⟨r1, r2⟩ := switch_silent (l := l) hka hcs hva (owner_silent hds hd hfs hka hda hQ) hQ hp
    obtain ⟨r3, r4⟩ := switch_silent (l := l) hkb hct hvb (owner_silent hdt hd hft hkb hdb hQ') hQ' hq
    exact ⟨r1.symm.trans (hI.trans r3), r2.symm.trans (hA.trans r4)⟩

end

end Fl4ProofsA64.P4
