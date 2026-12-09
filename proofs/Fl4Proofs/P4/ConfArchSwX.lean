/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d: `arch_switch_to_thread`, `arch_prepare_next_domain` and `fpu_release`**
(l4v `ArchSchedule_IF`, `FPU_IF`). Silent case: each run is equivalent to its own start. `XasFpuDom` (the FPU owner is a TCB of
the current domain) with `domMap` and `DomainsDistinct` gives the owner and the candidate one label, so a run is either wholly
observed (paired, `ConfFpuRRX`) or wholly silent. Preservation of `XasFpuDom` by invocations is not proved here.
Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfFpuRRX
import Fl4Proofs.P4.ConfArchSwBaseX
import Fl4Proofs.P4.AcCsMon

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xas_upd_ne {f : Tcb → Tcb} {p : Option ObjRef} {K : ObjRef → Option KernelObject} {x : ObjRef} (h : p ≠ some x) :
    xfe_upd f p K x = K x := by simp [xfe_upd, h]

/-- Objects change only from TCB to TCB. -/
def xas_tcbs (K0 K : ObjRef → Option KernelObject) : Prop :=
  ∀ p, K p = K0 p ∨ ∃ t t', K0 p = some (.tcb t) ∧ K p = some (.tcb t')

theorem xas_tcbs_upd {f : Tcb → Tcb} {p : Option ObjRef} {K0 K : ObjRef → Option KernelObject} (h : xas_tcbs K0 K) :
    xas_tcbs K0 (xfe_upd f p K) := by
  intro q
  by_cases hp : p = some q
  · have e : xfe_upd f p K q = (K q).map (xfe_obj f) := by simp [xfe_upd, hp]
    rw [e]
    rcases h q with h1 | ⟨t, t', h1, h2⟩
    · rw [h1]
      cases hk : K0 q with
      | none => exact Or.inl rfl
      | some ko => cases ko <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl, rfl⟩
    · exact Or.inr ⟨t, f t', h1, by rw [h2]; rfl⟩
  · rw [xas_upd_ne hp]
    exact h q

theorem xas_silent_switch {aag : PASX L} {l : L} {σ : State DetExt} {new : Option ObjRef} {M : MachineState}
    (k : XcbMKeep σ.machineState M) (ho : ∀ x, σ.archState.x64CurrentFpuOwner = some x → ¬xfr_obs aag l x)
    (hn : ∀ x, new = some x → ¬xfr_obs aag l x) :
    ReadsEquivX aag σ (xfe_post σ new M) ∧ AffectsEquivX aag l σ (xfe_post σ new M) := by
  have o : ∀ x, xfr_obs aag l x → σ.archState.x64CurrentFpuOwner ≠ some x := fun x hx e => ho x e hx
  have n : ∀ x, xfr_obs aag l x → new ≠ some x := fun x hx e => hn x e hx
  refine xas_silent σ (xfe_heap σ new) M new (fun x hx => ?_) ?_ k fun x hx => ?_
  · unfold xfe_heap
    rw [xas_upd_ne (n x hx), xas_upd_ne (o x hx), xas_upd_ne (o x hx)]
  · exact xas_tcbs_upd (xas_tcbs_upd (xas_tcbs_upd fun _ => Or.inl rfl))
  · simp [hwFpuOfX, n x hx, o x hx]

theorem xas_silent_tog {aag : PASX L} {l : L} {σ σ' : State DetExt} {b : Bool} (h : xfe_tog σ σ' b)
    (ho : ∀ x, σ.archState.x64CurrentFpuOwner = some x → ¬xfr_obs aag l x) :
    ReadsEquivX aag σ σ' ∧ AffectsEquivX aag l σ σ' := by
  obtain ⟨M, e, k, _, _⟩ := h
  rw [e]
  refine xas_silent σ σ.kheap M σ.archState.x64CurrentFpuOwner (fun _ _ => rfl) (fun _ => Or.inl rfl) k fun x hx => ?_
  have : σ.archState.x64CurrentFpuOwner ≠ some x := fun e => ho x e hx
  simp [hwFpuOfX, this]

theorem xas_silent_lazy [X86HwP] {aag : PASX L} {l : L} {σ : State DetExt} {a : ObjRef} (ha : ¬xfr_obs aag l a)
    (ho : ∀ x, σ.archState.x64CurrentFpuOwner = some x → ¬xfr_obs aag l x) {y : Unit × State DetExt}
    (hy : y ∈ ((lazyFpuRestore a : SMonad DetExt Unit) σ).1) : ReadsEquivX aag σ y.2 ∧ AffectsEquivX aag l σ y.2 := by
  obtain ⟨_, _, c⟩ := xfe_lazy hy
  rcases c with ⟨_, g⟩ | ⟨_, _, g⟩ | ⟨_, _, M, e, k, _⟩
  · exact xas_silent_tog g ho
  · exact xas_silent_tog g ho
  · rw [e]
    exact xas_silent_switch k ho fun x ex => by
      cases ex
      exact ha

/-- The FPU owner is a thread of the current domain. -/
def XasFpuDom (σ : State DetExt) : Prop :=
  ∀ x, σ.archState.x64CurrentFpuOwner = some x → ∃ t, σ.kheap x = some (.tcb t) ∧ t.tcbDomain = σ.curDomain

/-- The entry facts of the arch switch: `XasFpuDom` and l4v `pas_refined`'s domain map. -/
structure XasDom (aag : PASX L) (σ : State DetExt) : Prop where
  fpu : XasFpuDom σ
  domMap : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain

/-- Observation depends on the label only. -/
theorem xas_obs_label {aag : PASX L} {l : L} {x y : ObjRef} (h : aag.objAbs x = aag.objAbs y) :
    xfr_obs aag l x ↔ xfr_obs aag l y := by
  unfold xfr_obs PAS.canRead PAS.canAffect
  rw [h]

theorem xas_owner_label {aag : PASX L} {σ : State DetExt} (hd : XasDom aag σ) {lb : L}
    (e : aag.domainAbs σ.curDomain = {lb}) {x : ObjRef} (hx : σ.archState.x64CurrentFpuOwner = some x) :
    aag.objAbs x = lb := by
  obtain ⟨t, hk, ht⟩ := hd.fpu x hx
  have := hd.domMap x t hk
  rw [ht, e] at this
  simpa using this

/-- `arch_switch_to_thread` for the two runs' candidates: the same thread when either is observed. -/
theorem xas_switch_pair [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (distinct : aag.DomainsDistinct) (hs : XasDom aag s) (ht : XasDom aag t)
    {a b : ObjRef} {u v : Tcb} (ha : s.kheap a = some (.tcb u)) (had : u.tcbDomain = s.curDomain)
    (hb : t.kheap b = some (.tcb v)) (hbd : v.tcbDomain = t.curDomain) (hab : xfr_obs aag l a ∨ xfr_obs aag l b → a = b)
    {x y : Unit × State DetExt} (hx : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold archSwitchToThread at hx hy
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨⟨_, t1⟩, g1, g2⟩ := bind_mem hy
  obtain ⟨c, es⟩ := xas_setVmRoot a s _ h1
  obtain ⟨d, et⟩ := xas_setVmRoot b t _ g1
  rw [show s1 = _ from es] at h2
  rw [show t1 = _ from et] at g2
  have hI' := xcb_reads_cr3 hI c d
  have hA' := xcb_affects_cr3 hA c d
  obtain ⟨lb, e⟩ := distinct s.curDomain
  have e' : aag.domainAbs t.curDomain = {lb} := by rw [← hI.curDomain]; exact e
  have la : aag.objAbs a = lb := by
    have := hs.domMap a u ha
    rw [had, e] at this
    simpa using this
  have lb' : aag.objAbs b = lb := by
    have := ht.domMap b v hb
    rw [hbd, e'] at this
    simpa using this
  have os : ∀ z, s.archState.x64CurrentFpuOwner = some z → (xfr_obs aag l z ↔ xfr_obs aag l a) :=
    fun z hz => xas_obs_label ((xas_owner_label hs e hz).trans la.symm)
  have ot : ∀ z, t.archState.x64CurrentFpuOwner = some z → (xfr_obs aag l z ↔ xfr_obs aag l b) :=
    fun z hz => xas_obs_label ((xas_owner_label ht e' hz).trans lb'.symm)
  by_cases obs : xfr_obs aag l a ∨ xfr_obs aag l b
  · have eab := hab obs
    subst eab
    have oa : xfr_obs aag l a := obs.elim id id
    exact (xfr_rr_lazy oa _ _ hI' hA' (fun z hz => (os z hz).2 oa) (fun z hz => (ot z hz).2 oa) _ h2 _ g2).2
  · have na : ¬xfr_obs aag l a := fun h => obs (Or.inl h)
    have nb : ¬xfr_obs aag l b := fun h => obs (Or.inr h)
    have S := xas_silent_lazy (σ := xcb_setCr3 s c) na (fun z hz h => na ((os z hz).1 h)) h2
    have T := xas_silent_lazy (σ := xcb_setCr3 t d) nb (fun z hz h => nb ((ot z hz).1 h)) g2
    exact ⟨S.1.symm.trans (hI'.trans T.1), S.2.symm.trans (hA'.trans T.2)⟩

/-- `arch_prepare_next_domain` respects the equivalences: observed domain by the paired lemma, other domains silent. -/
theorem archPrepareNextDomain_rr [X86HwP] {aag : PASX L} {l : L} (distinct : aag.DomainsDistinct) :
    ReadsRespectsX aag l (fun s => XasDom aag s) (archPrepareNextDomain : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨lb, e⟩ := distinct s.curDomain
  have e' : aag.domainAbs t.curDomain = {lb} := by rw [← hI.curDomain]; exact e
  by_cases hz : ∃ z, aag.objAbs z = lb ∧ xfr_obs aag l z
  · obtain ⟨z, hl, hobs⟩ := hz
    exact xfr_rr_prepare s t hI hA
      (fun a ha => (xas_obs_label ((xas_owner_label hs e ha).trans hl.symm)).2 hobs)
      (fun a ha => (xas_obs_label ((xas_owner_label ht e' ha).trans hl.symm)).2 hobs) x hx y hy
  · have ns : ∀ a, s.archState.x64CurrentFpuOwner = some a → ¬xfr_obs aag l a :=
      fun a ha h => hz ⟨a, xas_owner_label hs e ha, h⟩
    have nt : ∀ a, t.archState.x64CurrentFpuOwner = some a → ¬xfr_obs aag l a :=
      fun a ha h => hz ⟨a, xas_owner_label ht e' ha, h⟩
    obtain ⟨M, ex, k, _⟩ := xfe_switch (new := none) hx
    obtain ⟨N, ey, k', _⟩ := xfe_switch (new := none) hy
    have S := xas_silent_switch (aag := aag) (l := l) (σ := s) (new := none) (M := M) k ns (fun a h => by cases h)
    have T := xas_silent_switch (aag := aag) (l := l) (σ := t) (new := none) (M := N) k' nt (fun a h => by cases h)
    rw [ex]; rw [ey]
    exact ⟨Subsingleton.elim _ _, S.1.symm.trans (hI.trans T.1), S.2.symm.trans (hA.trans T.2)⟩

/-! ### `XasFpuDom` is kept -/

theorem xas_keep_prepare [X86HwP] {σ : State DetExt} {y : Unit × State DetExt}
    (hy : y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : XasFpuDom y.2 := by
  obtain ⟨M, ex, _⟩ := xfe_switch (new := none) hy
  intro z hz
  rw [ex] at hz
  cases hz

theorem xas_keep_c3 {σ : State DetExt} (hσ : XasFpuDom σ) (c : Cr3) : XasFpuDom (xcb_setCr3 σ c) :=
  fun z hz => hσ z hz

theorem xas_keep_idle {σ : State DetExt} (hσ : XasFpuDom σ) {y : Unit × State DetExt}
    (hy : y ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1) : XasFpuDom y.2 := by
  obtain ⟨c, e⟩ := xas_idle σ y hy
  rw [e]
  exact xas_keep_c3 hσ c

/-- `next_domain` keeps it when no thread owns the FPU, which `arch_prepare_next_domain` establishes first. -/
theorem xas_keep_next {σ : State DetExt} (ho : σ.archState.x64CurrentFpuOwner = none) {y : Unit × State DetExt}
    (hy : y ∈ ((nextDomain : SMonad DetExt Unit) σ).1) : XasFpuDom y.2 := by
  unfold nextDomain at hy
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨e, ey⟩ := doExtendedOp_mem h2
  have h3 : s1.archState = σ.archState := by rw [(Prod.mk.inj h1).2]
  intro z hz
  rw [ey] at hz
  have : σ.archState.x64CurrentFpuOwner = some z := by rw [← h3]; exact hz
  rw [ho] at this
  cases this

theorem xas_keep_switch [X86HwP] {σ : State DetExt} (hσ : XasFpuDom σ) {a : ObjRef} {u : Tcb}
    (ha : σ.kheap a = some (.tcb u)) (had : u.tcbDomain = σ.curDomain) {y : Unit × State DetExt}
    (hy : y ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) : XasFpuDom y.2 := by
  unfold archSwitchToThread at hy
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨c, es⟩ := xas_setVmRoot a σ _ h1
  rw [show s1 = _ from es] at h2
  have hσ' : XasFpuDom (xcb_setCr3 σ c) := xas_keep_c3 hσ c
  obtain ⟨t, hk, hc⟩ := xfe_lazy h2
  have tog : ∀ {b : Bool}, xfe_tog (xcb_setCr3 σ c) y.2 b → XasFpuDom y.2 := by
    intro b ⟨M, e, _⟩
    rw [e]
    exact hσ'
  rcases hc with ⟨_, g⟩ | ⟨_, _, g⟩ | ⟨_, hne, M, e, _⟩
  · exact tog g
  · exact tog g
  · intro z hz
    rw [e] at hz
    have ez : z = a := (Option.some.inj hz).symm
    subst ez
    rw [e]
    refine ⟨xfe_flag true u, ?_, had⟩
    show xfe_heap (xcb_setCr3 σ c) (some z) z = _
    unfold xfe_heap
    have ha' : (xcb_setCr3 σ c).kheap z = some (.tcb u) := ha
    simp only [xfe_upd, ite_true, if_neg hne]
    rw [ha']
    rfl

end

end Fl4Proofs.P4
