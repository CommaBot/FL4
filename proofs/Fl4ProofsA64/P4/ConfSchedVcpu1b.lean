/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage V5-2b: `archSwitchToThread`, `archSwitchToIdleThread`, `archPrepareNextDomain` with VCPUs**, at
the scheduler's relation `SchedEq`. In a readable current domain the runs go in lock-step; in a silent one each `vcpuSwitch` / `vcpuFlush` is
equivalent to its own start. Premises: `SchedV` (single state, with [S] `v5s_SilVMasked`), `VRel` (readable domain, [S] shared virtual-timer IRQ
state), `FpuDom`, the domain label map, `DomainsDistinct` and the readable-or-silent split of domains. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpu1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L}

/-- `SchedV` depends only on the heap, the arch state, the machine state and the current domain. -/
theorem SchedV.frame {σ σ' : State DetExt} (h : SchedV aag l σ) (hk : σ'.kheap = σ.kheap) (ha : σ'.archState = σ.archState)
    (hm : σ'.machineState = σ.machineState) (hd : σ'.curDomain = σ.curDomain) : SchedV aag l σ' := by
  have hv : ∀ p, vcpuAt σ' p = vcpuAt σ p := fun p => by simp only [vcpuAt, hk]
  exact
    { link := by unfold VcpuLink; simp only [hv, hk]; exact h.link
      vdom := by unfold VcpuDom VcpuIn; simp only [hv, hk, ha, hd]; exact h.vdom
      lab := by simp only [hk]; exact h.lab
      idleT := by unfold VTimerIdle; simp only [ha, hm]; exact h.idleT
      sil := by unfold v5s_SilVMasked; simp only [hv]; exact h.sil
      smask := fun s => by unfold VtM; rw [hm]; exact h.smask (hd ▸ s) }

theorem VRel.frame {s t s' t' : State DetExt} (h : VRel aag s t) (hd : s'.curDomain = s.curDomain) (is : s'.interruptStates = s.interruptStates)
    (it : t'.interruptStates = t.interruptStates) (ns : s'.archState.armGicvcpuNumlistregs = s.archState.armGicvcpuNumlistregs)
    (nt : t'.archState.armGicvcpuNumlistregs = t.archState.armGicvcpuNumlistregs) : VRel aag s' t' := fun r => by
  obtain ⟨st, n, h64, a, b, c, d⟩ := h (hd ▸ r)
  exact ⟨st, n, h64, by unfold VTimerSt; rw [is]; exact a, by unfold VTimerSt; rw [it]; exact b, ns.trans c, nt.trans d⟩

/-- `archSwitchToThread` is `vcpuSwitch`, then address-space plumbing, then `lazyFpuRestore`. -/
theorem v5_prefix {σ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : σ.kheap a = some (.tcb tcb)) {x : Unit × State DetExt}
    (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) :
    ∃ y ∈ ((vcpuSwitch tcb.tcbArch.tcbVcpu : SMonad DetExt Unit) σ).1, ∃ a' mr, ArchKeep a' y.2 ∧
      x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) (swF y.2 a' mr y.2.machineState.fpuEnabled)).1 := by
  unfold archSwitchToThread at h
  obtain ⟨⟨t1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy1
  simp only at hg hs
  have ht1 : t1 = tcb := by
    have : getTcb a σ = some tcb := by simp [getTcb, readObject, hk]
    rw [this] at hg
    exact (Option.some.inj hg).symm
  rw [hs, ht1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨a', mr', t', v', n', o', e3⟩ := setVmRoot_sw a y2.2 y3 hy3
  exact ⟨y2, hy2, a', mr', ⟨t', v', n', o'⟩, by rw [← e3]; exact h3⟩

/-- `lazyFpuRestore` of a thread with the FPU disabled switches the FPU off. -/
theorem v5_lazyOff {τ : State DetExt} {a : ObjRef} {tcb : Tcb} (hk : τ.kheap a = some (.tcb tcb)) (hf : TcbFlag.fpuDisabled ∈ tcb.tcbFlags)
    {x : Unit × State DetExt} (h : x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) τ).1) : ∃ mr, x.2 = swF τ τ.archState mr false := by
  unfold lazyFpuRestore at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨tcb4, hk4, e4⟩ := threadGet_memZ hy
  obtain rfl : tcb4 = tcb := KernelObject.tcb.inj (Option.some.inj (hk4.symm.trans hk))
  rw [e4, if_pos hf] at h1
  obtain ⟨ms, es, hm⟩ := doMachineOp_mem h1
  obtain ⟨mr, hmr⟩ := fpuToggle_eval false (Or.inr rfl) hm
  exact ⟨mr, by rw [es, hmr]; rfl⟩

/-- `vcpuSwitch` keeps TCBs. -/
theorem v5_swTcb {a : ObjRef} {tcb : Tcb} (v : Option ObjRef) : Kp (fun σ => σ.kheap a = some (.tcb tcb)) (vcpuSwitch v : SMonad DetExt Unit) :=
  v5_kpSwitch ⟨fun _ _ h => h, fun vr f σ g _ h hg => by
    have e : a ≠ vr := fun r => by subst r; simp [vcpuAt, h] at hg
    simp only [updHeap, Function.update_apply, if_neg e]; exact h⟩ (fun _ _ h => h) v

/-- `vcpuSwitch` keeps the FPU owner. -/
theorem v5_swOwner (o : Option ObjRef) (v : Option ObjRef) : Kp (fun σ => σ.archState.armCurrentFpuOwner = o) (vcpuSwitch v : SMonad DetExt Unit) :=
  v5_kpSwitch ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩ (fun _ _ h => h) v

/-- The same observed candidate in a readable current domain: lock-step. -/
theorem v5_switchObs {s t : State DetExt} {a : ObjRef} {tA : Tcb} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hs : SchedV aag l s)
    (ht : SchedV aag l t) (hV : VRel aag s t) (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hr : aag.canReadDomain s.curDomain) (hka : s.kheap a = some (.tcb tA)) (hkb : t.kheap a = some (.tcb tA)) (hda : tA.tcbDomain = s.curDomain)
    {p q : Unit × State DetExt} (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1)
    (hq : q ∈ ((archSwitchToThread a : SMonad DetExt Unit) t).1) : SchedEq aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  obtain ⟨y1, hy1, a1, m1, k1, hl1⟩ := v5_prefix hka hp
  obtain ⟨y2, hy2, a2, m2, k2, hl2⟩ := v5_prefix hkb hq
  obtain ⟨hc, hrd⟩ := v5_curEq hS hs ht hms hmt hd hr
  obtain ⟨st, n, h64, vs, vt, ns, nt⟩ := hV hr
  have sw : ∀ σ : State DetExt, SchedV aag l σ → σ.kheap a = some (.tcb tA) → VTimerSt st σ → σ.archState.armGicvcpuNumlistregs = n →
      σ.archState.armCurrentVcpu = s.archState.armCurrentVcpu → SwP st n tA.tcbArch.tcbVcpu s.archState.armCurrentVcpu σ :=
    fun σ h hk v e c => ⟨c, v, e, fun vr en ec => by
      obtain ⟨_, _, g, _, _, _, hg⟩ := v5_cur h (c.trans ec)
      exact ⟨g, hg⟩, fun new en => by
      obtain ⟨g, hg, _⟩ := h.link.1 a tA new hk en
      exact ⟨g, hg⟩⟩
  have hn : ∀ new, tA.tcbArch.tcbVcpu = some new → aag.canRead new := fun new e => by
    have ra := v5_domRead hms hd hr hka hda
    unfold PAS.canRead at ra ⊢; rw [hs.lab a tA new hka e]; exact ra
  obtain ⟨S1, A1⟩ := v5_switch_sched (aag := aag) (l := l) h64 hrd hn hS hA (sw s hs hka vs ns rfl) (sw t ht hkb vt nt hc.symm) hy1 hy2
  have w1 := swR_equiv (aag := aag) (l := l) m1 k1
  have w2 := swR_equiv (aag := aag) (l := l) m2 k2
  have Sw := w1.1.sched.symm.trans (S1.trans w2.1.sched)
  have Aw := w1.2.symm.trans (A1.trans w2.2)
  have K1 := v5_swTcb (a := a) (tcb := tA) _ s hka y1 hy1
  have K2 := v5_swTcb (a := a) (tcb := tA) _ t hkb y2 hy2
  by_cases hf : TcbFlag.fpuDisabled ∈ tA.tcbFlags
  · obtain ⟨mr1, e1⟩ := v5_lazyOff (τ := swF y1.2 a1 m1 y1.2.machineState.fpuEnabled) K1 hf hl1
    obtain ⟨mr2, e2⟩ := v5_lazyOff (τ := swF y2.2 a2 m2 y2.2.machineState.fpuEnabled) K2 hf hl2
    rw [e1, e2]
    exact ⟨Sw.swF' ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩, fun c => StatesEquivFor.swF (Aw c) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨mr1, e1⟩ := lazyFpuOn_eval (σ := swF y1.2 a1 m1 y1.2.machineState.fpuEnabled) K1 hf hl1
    obtain ⟨mr2, e2⟩ := lazyFpuOn_eval (σ := swF y2.2 a2 m2 y2.2.machineState.fpuEnabled) K2 hf hl2
    rw [e1, e2]
    exact ⟨SchedEq.fpuPost Sw K1 K2, fun c => StatesEquivFor.fpuPost (Aw c) K1 K2 (Or.inl rfl)⟩

/-- `lazyFpuRestore` of an unobserved thread with an unobserved FPU owner is equivalent to its own start. -/
theorem v5_lazySil {τ : State DetExt} {a : ObjRef} {tA : Tcb} (hk : τ.kheap a = some (.tcb tA))
    (hown : ∀ o, τ.archState.armCurrentFpuOwner = some o → ¬ (aag.canRead o ∨ aag.canAffect l o)) (hs : ¬ (aag.canRead a ∨ aag.canAffect l a))
    {x : Unit × State DetExt} (h : x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) τ).1) : ReadsEquiv aag τ x.2 ∧ AffectsEquiv aag l τ x.2 := by
  by_cases hf : TcbFlag.fpuDisabled ∈ tA.tcbFlags
  · obtain ⟨mr, e⟩ := v5_lazyOff hk hf h
    rw [e]
    exact ofFpu2 τ τ.kheap (swF τ τ.archState mr false).machineState τ.archState (fun _ _ => rfl) (fun _ => Or.inl rfl) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun z hz => by
        have hne : τ.archState.armCurrentFpuOwner ≠ some z := fun ho => hown z ho hz
        simp [hwFpuOf, hne])
  · obtain ⟨mr, e⟩ := lazyFpuOn_eval hk hf h
    rw [e]
    exact ofFpu2 τ (fpuPost τ a tA mr).kheap (fpuPost τ a tA mr).machineState (fpuPost τ a tA mr).archState
      (fun z hz => by
        have hne : z ≠ a := fun e' => hs (e' ▸ hz)
        by_cases c : τ.archState.armCurrentFpuOwner ≠ some a
        · simp [fpuPost, c, Function.update_of_ne hne, fpuKh_other _ (fun ho => hown z ho hz)]
        · simp [fpuPost, c])
      (fun p => fpuPost_cases (σ := τ) (mr := mr) hk p) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      (fun z hz => by
        have hne : a ≠ z := fun e' => hs (e' ▸ hz)
        have hno : ¬ τ.archState.armCurrentFpuOwner = some z := fun ho => hown z ho hz
        simp [hwFpuOf, fpuPost, hne, hno])

/-- A candidate of a silent current domain: one run is equivalent to its own start. -/
theorem v5_switchSil {σ : State DetExt} {a : ObjRef} {tA : Tcb} (h : SchedV aag l σ) (hf : FpuDom σ)
    (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : DomSil aag l σ.curDomain)
    (hk : σ.kheap a = some (.tcb tA)) (hda : tA.tcbDomain = σ.curDomain) {p : Unit × State DetExt}
    (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) : ReadsEquiv aag σ p.2 ∧ AffectsEquiv aag l σ p.2 := by
  obtain ⟨y, hy, a', mr, k, hl⟩ := v5_prefix hk hp
  have sa := silent_of_dom hm hd hk hda
  have hv : ∀ new, tA.tcbArch.tcbVcpu = some new → Silent aag l new := fun new e => by
    have s := sa
    unfold Silent PAS.canRead PAS.canAffect at s ⊢
    rw [h.lab a tA new hk e]; exact s
  have e1 := (v5s_vcpuSwitch_silent hv (v5_curSil h hm hd) h.sil (h.smask hd) hy).1
  have e2 := swR_equiv (aag := aag) (l := l) mr k
  have K := v5_swTcb (a := a) (tcb := tA) _ σ hk y hy
  have O : y.2.archState.armCurrentFpuOwner = σ.archState.armCurrentFpuOwner := v5_swOwner _ _ σ rfl y hy
  have e3 := v5_lazySil (aag := aag) (l := l) (τ := swF y.2 a' mr y.2.machineState.fpuEnabled) K (fun o ho q => by
      have ho' : σ.archState.armCurrentFpuOwner = some o := by rw [← O, ← k.own]; exact ho
      obtain ⟨tcb, hk', hd'⟩ := hf o ho'
      have so := silent_of_dom hm hd hk' hd'
      exact q.elim so.1 so.2) (fun q => q.elim sa.1 sa.2) hl
  exact ⟨e1.1.trans (e2.1.trans e3.1), e1.2.trans (e2.2.trans e3.2)⟩

/-- **`archSwitchToThread` with VCPUs**: the candidate is the same observed thread in both runs, or unobserved in both. -/
theorem archSwitchToThreadV_rr {s t : State DetExt} {a b : ObjRef} {tA tB : Tcb} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hs : SchedV aag l s) (ht : SchedV aag l t) (hV : VRel aag s t) (hfs : FpuDom s) (hft : FpuDom t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hka : s.kheap a = some (.tcb tA)) (hkb : t.kheap b = some (.tcb tB))
    (hsw : a = b ∨ (¬ (aag.canRead a ∨ aag.canAffect l a) ∧ ¬ (aag.canRead b ∨ aag.canAffect l b)))
    (hda : tA.tcbDomain = s.curDomain) (hdb : tB.tcbDomain = t.curDomain) {p q : Unit × State DetExt}
    (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1) (hq : q ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) :
    SchedEq aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  rcases hcls s.curDomain with hr | hsil
  · have ra := v5_domRead hms hd hr hka hda
    obtain rfl : a = b := hsw.resolve_right fun h => h.1 (Or.inl ra)
    obtain rfl : tA = tB := by
      have h0 : s.kheap a = t.kheap a := kheap_eq_of_obs (hS 0 .resumeCurThread) (hA.setCA 0 .resumeCurThread) (Or.inl ra)
      rw [hka, hkb] at h0
      exact KernelObject.tcb.inj (Option.some.inj h0)
    exact v5_switchObs hS hA hs ht hV hms hmt hd hr hka hkb hda hp hq
  · obtain ⟨r1, r2⟩ := v5_switchSil hs hfs hms hsil hka hda hp
    obtain ⟨r3, r4⟩ := v5_switchSil ht hft hmt (hdt ▸ hsil) hkb hdb hq
    exact ⟨r1.sched.symm.trans (hS.trans r3.sched), r2.symm.trans (hA.trans r4)⟩

/-! ### `archSwitchToIdleThread` -/

theorem v5_idlePrefix {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1) :
    ∃ y ∈ ((vcpuSwitch none : SMonad DetExt Unit) σ).1, ∃ mr, x.2 = restSet y.2 mr := by
  unfold archSwitchToIdleThread at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  unfold setGlobalUserVspace at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain rfl : y2 = (y1.2.archState.armUsGlobalVspace, y1.2) := hy2
  unfold setVSpaceRoot at h2
  obtain ⟨mr, hmr⟩ := doMachineOp_lift_rest _ h2
  exact ⟨y1, hy1, mr, hmr⟩

theorem archSwitchToIdleThreadV_rr {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hs : SchedV aag l s)
    (ht : SchedV aag l t) (hV : VRel aag s t) (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {p q : Unit × State DetExt}
    (hp : p ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) s).1) (hq : q ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) t).1) :
    SchedEq aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  obtain ⟨y1, hy1, m1, e1⟩ := v5_idlePrefix hp
  obtain ⟨y2, hy2, m2, e2⟩ := v5_idlePrefix hq
  have key : SchedEq aag y1.2 y2.2 ∧ AffectsEquiv aag l y1.2 y2.2 := by
    rcases hcls s.curDomain with hr | hsil
    · obtain ⟨hc, hrd⟩ := v5_curEq hS hs ht hms hmt hd hr
      obtain ⟨st, n, h64, vs, vt, ns, nt⟩ := hV hr
      have sw : ∀ σ : State DetExt, SchedV aag l σ → VTimerSt st σ → σ.archState.armGicvcpuNumlistregs = n →
          σ.archState.armCurrentVcpu = s.archState.armCurrentVcpu → SwP st n none s.archState.armCurrentVcpu σ :=
        fun σ h v e c => ⟨c, v, e, fun vr en ec => by
          obtain ⟨_, _, g, _, _, _, hg⟩ := v5_cur h (c.trans ec)
          exact ⟨g, hg⟩, fun _ en => by cases en⟩
      exact v5_switch_sched h64 hrd (fun _ e => by cases e) hS hA (sw s hs vs ns rfl) (sw t ht vt nt hc.symm) hy1 hy2
    · have r1 := (v5s_vcpuSwitch_silent (fun _ e => by cases e) (v5_curSil hs hms hsil) hs.sil (hs.smask hsil) hy1).1
      have r2 := (v5s_vcpuSwitch_silent (fun _ e => by cases e) (v5_curSil ht hmt (hdt ▸ hsil)) ht.sil (ht.smask (hdt ▸ hsil)) hy2).1
      exact ⟨r1.1.sched.symm.trans (hS.trans r2.1.sched), r1.2.symm.trans (hA.trans r2.2)⟩
  rw [e1, e2]
  exact ⟨key.1.restSet m1 m2, key.2.restSet m1 m2⟩

/-! ### `archPrepareNextDomain` -/

theorem v5_cmFlush {c : ObjRef} {a : SchedulerAction} : v5_Cm c a (vcpuFlush : SMonad DetExt Unit) := by
  obtain ⟨sv, ds, -, -⟩ := v5_cmOps (c := c) (a := a)
  unfold vcpuFlush vcpuInvalidateActive
  repeat' first
    | with_reducible exact sv _ | with_reducible exact ds _ | with_reducible apply v5_Cm.bind | with_reducible apply v5_Cm.when
    | with_reducible exact v5_Cm.pure _ | with_reducible exact v5_Cm.gets _ (fun _ => rfl)
    | with_reducible exact v5_Cm.modify _ (fun _ => rfl) | split | with_reducible intro _

/-- `vcpuFlush` of a silent current VCPU stays inside the silent frame. -/
theorem v5_flushSil {σ : State DetExt} (hc : ∀ w en, σ.archState.armCurrentVcpu = some (w, en) → Silent aag l w) (ht : VtM σ)
    {y : Unit × State DetExt} (h : y ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) : ReadsEquiv aag σ y.2 ∧ AffectsEquiv aag l σ y.2 := by
  have inv : Kp (v5s_F aag l σ) (vcpuInvalidateActive : SMonad DetExt Unit) := fun τ hτ z hz => by
    unfold vcpuInvalidateActive at hz
    obtain ⟨a, ha, h1⟩ := bind_mem hz
    obtain rfl : a = (τ.archState.armCurrentVcpu, τ) := ha
    obtain ⟨c, e⟩ : ∃ c, τ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
    rw [e] at h1
    rcases c with _ | ⟨w, _ | _⟩ <;> dsimp only at h1
    all_goals first
      | exact Kp.bind (v5s_disable (fun _ e => by cases e) ht) (fun _ => v5s_setCur (fun _ _ e => by cases e)) τ hτ z h1
      | exact v5s_setCur (fun _ _ e => by cases e) τ hτ z h1
  have F : v5s_F aag l σ y.2 := by
    have h0 : v5s_F aag l σ σ := v5s_F.refl hc
    unfold vcpuFlush at h
    obtain ⟨a, ha, h1⟩ := bind_mem h
    obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
    obtain ⟨c, e⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
    rw [e] at h1
    rcases c with _ | ⟨w, en⟩
    · unfold NonDet.when at h1
      rw [if_neg (by simp)] at h1
      obtain rfl : y = ((), σ) := h1
      exact h0
    · unfold NonDet.when at h1
      rw [if_pos (by simp)] at h1
      exact Kp.bind (v5s_save (hc w en e)) (fun _ => inv) σ h0 y h1
  exact F.equiv hc

theorem archPrepareNextDomainV_rr {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hs : SchedV aag l s)
    (ht : SchedV aag l t) (hV : VRel aag s t) (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {p q : Unit × State DetExt}
    (hp : p ∈ ((archPrepareNextDomain : SMonad DetExt Unit) s).1) (hq : q ∈ ((archPrepareNextDomain : SMonad DetExt Unit) t).1) :
    SchedEq aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  unfold archPrepareNextDomain at hp hq
  obtain ⟨y1, hy1, h1⟩ := bind_mem hp
  obtain ⟨y2, hy2, h2⟩ := bind_mem hq
  obtain ⟨m1, e1⟩ := switchLocalFpuOwner_none_eval h1
  obtain ⟨m2, e2⟩ := switchLocalFpuOwner_none_eval h2
  have key : SchedEq aag y1.2 y2.2 ∧ AffectsEquiv aag l y1.2 y2.2 := by
    rcases hcls s.curDomain with hr | hsil
    · obtain ⟨hc, hrd⟩ := v5_curEq hS hs ht hms hmt hd hr
      obtain ⟨st, n, h64, vs, vt, ns, nt⟩ := hV hr
      rcases e : s.archState.armCurrentVcpu with _ | ⟨vr, en⟩
      · have noop : ∀ σ : State DetExt, σ.archState.armCurrentVcpu = none → ∀ z ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1, z.2 = σ :=
          fun σ e0 z hz => by
            unfold vcpuFlush at hz
            obtain ⟨a, ha, k⟩ := bind_mem hz
            obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
            unfold NonDet.when at k
            rw [if_neg (by simp [e0])] at k
            obtain rfl : z = ((), σ) := k
            rfl
        rw [noop s e y1 hy1, noop t (hc ▸ e) y2 hy2]
        exact ⟨hS, hA⟩
      · have cv : ∀ σ : State DetExt, SchedV aag l σ → σ.archState.armCurrentVcpu = some (vr, en) → σ.archState.armGicvcpuNumlistregs = n →
            CurVcpu vr en n σ := fun σ h ec en' => by
          obtain ⟨_, _, g, _, _, _, hg⟩ := v5_cur h ec
          exact ⟨ec, en', g, hg⟩
        have go : ∀ k b, ReadsEquiv aag (setCA y1.2 k b) (setCA y2.2 k b) ∧ AffectsEquiv aag l (setCA y1.2 k b) (setCA y2.2 k b) := fun k b =>
          flush_rr aag l vr en (hrd vr en e) n (hS k b) (hA.setCA k b) (cv s hs e ns) (cv t ht (hc ▸ e) nt)
            (v5_cmFlush s y1 hy1) (v5_cmFlush t y2 hy2)
        refine ⟨fun k b => (go k b).1, fun h => ?_⟩
        have q := (go 0 .resumeCurThread).2 h
        exact { kheap := q.kheap, machine := q.machine, cdt := q.cdt, cdtList := q.cdtList, isOriginal := q.isOriginal, irqStates := q.irqStates,
                irqNode := q.irqNode, readyQueues := q.readyQueues, asids := q.asids, hyp := q.hyp, fpu := q.fpu, releaseQueue := q.releaseQueue }
    · have r1 := v5_flushSil (v5_curSil hs hms hsil) (hs.smask hsil) hy1
      have r2 := v5_flushSil (v5_curSil ht hmt (hdt ▸ hsil)) (ht.smask (hdt ▸ hsil)) hy2
      exact ⟨r1.1.sched.symm.trans (hS.trans r2.1.sched), r1.2.symm.trans (hA.trans r2.2)⟩
  rw [e1, e2]
  exact ⟨key.1.fpuOff m1 m2, key.2.fpuOff m1 m2⟩

end

end Fl4ProofsA64.P4
