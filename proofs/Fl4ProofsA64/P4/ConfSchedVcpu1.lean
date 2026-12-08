/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage V5-2: the scheduler's arch steps with VCPUs** (`archSwitchToThread`, `archSwitchToIdleThread`,
`archPrepareNextDomain`). In a readable current domain the two runs go in lock-step; in a silent one each run is equivalent to its own start.
Premises: single-state `SchedV` (with [S] `v5s_SilVMasked` and the masked virtual timer of a silent current domain), two-state `VRel` (readable domain
only, with [S] the shared virtual-timer IRQ state). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpuSil
import Fl4ProofsA64.P4.ConfSchedTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L}

/-- A VCPU has the label of the TCB bound to it (`control` edges stay inside one label). -/
theorem v5_vcpuLab (wf : PolicyWfNI aag) {σ : State DetExt} (hP : PasRefined aag σ) {t v : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hv : x.tcbArch.tcbVcpu = some v) : aag.objAbs v = aag.objAbs t :=
  (wf.control_same (Or.inl ⟨t, rfl⟩) (hP.objs t .control v (.hrefTcb t v ⟨x, by simp [tcbOf, hk], hv⟩))).symm

/-- The single-state VCPU facts of the scheduler. -/
structure SchedV (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  link : VcpuLink σ
  vdom : VcpuDom σ
  lab : ∀ t x v, σ.kheap t = some (.tcb x) → x.tcbArch.tcbVcpu = some v → aag.objAbs v = aag.objAbs t
  idleT : VTimerIdle σ
  sil : v5s_SilVMasked aag l σ
  smask : DomSil aag l σ.curDomain → VtM σ

/-- What the two runs share about the VCPU hardware, only in a readable current domain. -/
def VRel (aag : PASA L) (s t : State DetExt) : Prop :=
  aag.canReadDomain s.curDomain → ∃ st n, n ≤ 2 ^ 64 ∧ VTimerSt st s ∧ VTimerSt st t ∧
    s.archState.armGicvcpuNumlistregs = n ∧ t.archState.armGicvcpuNumlistregs = n

/-- The current VCPU is bound to a TCB of the current domain, and has its label. -/
theorem v5_cur {σ : State DetExt} (h : SchedV aag l σ) {vr : ObjRef} {en : Bool} (hc : σ.archState.armCurrentVcpu = some (vr, en)) :
    ∃ t x g, σ.kheap t = some (.tcb x) ∧ x.tcbDomain = σ.curDomain ∧ aag.objAbs vr = aag.objAbs t ∧ vcpuAt σ vr = some g := by
  obtain ⟨g, t, x, h1, h2, h3, h4⟩ := h.vdom vr en hc
  obtain ⟨x', k, hv⟩ := h.link.2 vr g t h1 h2
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj (h3.symm.trans k))
  exact ⟨t, x, g, h3, h4, h.lab t x vr h3 hv, h1⟩

theorem v5_curSil {σ : State DetExt} (h : SchedV aag l σ) (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hd : DomSil aag l σ.curDomain) : ∀ vr en, σ.archState.armCurrentVcpu = some (vr, en) → Silent aag l vr := fun vr en hc => by
  obtain ⟨t, x, _, hk, hx, e, _⟩ := v5_cur h hc
  have s := silent_of_dom hm hd hk hx
  unfold Silent PAS.canRead PAS.canAffect at s ⊢
  rw [e]; exact s

/-- In a readable domain with one label, every thread of the domain is readable. -/
theorem v5_domRead {σ : State DetExt} (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    {d : Domain} (hr : aag.canReadDomain d) {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (hx : x.tcbDomain = d) : aag.canRead p := by
  obtain ⟨l0, e⟩ := hd d
  obtain ⟨l1, h1, r⟩ := hr
  have m := hm p x hk
  rw [hx, e] at m; rw [e] at h1
  show SubjectReads aag.policy aag.subject (aag.objAbs p)
  rw [show aag.objAbs p = l1 from (show aag.objAbs p = l0 from m).trans (show l1 = l0 from h1).symm]; exact r

/-- In a readable current domain the two runs have the same current VCPU, and it is readable. -/
theorem v5_curEq {s t : State DetExt} (hI : SchedEq aag s t) (hs : SchedV aag l s) (ht : SchedV aag l t)
    (hms : ∀ p x, s.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hmt : ∀ p x, t.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : aag.DomainsDistinct)
    (hr : aag.canReadDomain s.curDomain) :
    s.archState.armCurrentVcpu = t.archState.armCurrentVcpu ∧ ∀ vr en, s.archState.armCurrentVcpu = some (vr, en) → aag.canRead vr := by
  have hI0 := hI 0 .resumeCurThread
  have hdt : s.curDomain = t.curDomain := hI0.curDomain
  have rd : ∀ (σ : State DetExt), SchedV aag l σ → (∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) →
      aag.canReadDomain σ.curDomain → ∀ vr en, σ.archState.armCurrentVcpu = some (vr, en) → aag.canRead vr := fun σ h hm hr vr en hc => by
    obtain ⟨t, x, _, hk, hx, e, _⟩ := v5_cur h hc
    have := v5_domRead hm hd hr hk hx
    unfold PAS.canRead at this ⊢; rw [e]; exact this
  have same : ∀ vr, aag.canRead vr → curVcpuOf s.archState.armCurrentVcpu vr = curVcpuOf t.archState.armCurrentVcpu vr :=
    fun vr h => ((hI0.states _ h).hyp vr rfl).2.1
  have full : ∀ (c : Option (ObjRef × Bool)) vr en, curVcpuOf c vr = some en → c = some (vr, en) := fun c vr en h => by
    rcases c with _ | ⟨p, b⟩
    · cases h
    · unfold curVcpuOf at h; dsimp only at h; split at h
      · next e => subst e; cases h; rfl
      · cases h
  refine ⟨?_, rd s hs hms hr⟩
  rcases hc : s.archState.armCurrentVcpu with _ | ⟨vr, en⟩
  · rcases hc' : t.archState.armCurrentVcpu with _ | ⟨vr, en⟩
    · rfl
    · have q := same vr (rd t ht hmt (hdt ▸ hr) vr en hc')
      rw [hc, hc'] at q; simp [curVcpuOf] at q
  · have q := same vr (rd s hs hms hr vr en hc)
    rw [hc] at q
    exact (full _ vr en (q.symm.trans (by simp [curVcpuOf]))).symm

end

end Fl4ProofsA64.P4
