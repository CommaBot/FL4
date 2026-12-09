/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d-0: the arch steps of the scheduler at `SchedEqX` level**.
The FPU/CR3 steps of the arch switch are lifted from `ReadsEquivX` to `SchedEqX` (every `setCAX` view is a `ReadsEquivX` pair).
Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfSchedNdX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### The arch steps at `SchedEqX` level -/

theorem xfr_tog_S {aag : PASX L} {l : L} {s t s' t' : State DetExt} {b : Bool} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (h : xfe_tog s s' b) (h' : xfe_tog t t' b) : SchedEqX aag s' t' ∧ AffectsEquivX aag l s' t' := by
  obtain ⟨M, e, k, r, n⟩ := h
  obtain ⟨N, e', k', r', n'⟩ := h'
  have hF : XcbFpuStep s.machineState t.machineState M N := fun h1 _ => by
    rw [r, r', n, n']
    exact ⟨h1, rfl⟩
  rw [e, e']
  exact ⟨fun c a => xcb_reads_machine (hS c a) k k' hF, fun hc => xcb_states_machine (hA hc) k k' hF⟩

theorem xfr_post_S {aag : PASX L} {l : L} {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (ho : s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner) {new : Option ObjRef} {M N : MachineState}
    (k : XcbMKeep s.machineState M) (k' : XcbMKeep t.machineState N) (hi : xfe_img s new M) (hi' : xfe_img t new N) :
    SchedEqX aag (xfe_post s new M) (xfe_post t new N) ∧ AffectsEquivX aag l (xfe_post s new M) (xfe_post t new N) :=
  ⟨fun c a => (xfr_post (hS c a) (fun hc => StatesEquivForX.setCAX (hA hc) c a) ho k k' hi hi').1,
    fun hc => xfr_states (hA hc) ho k k' hi hi'⟩

theorem xfr_lazy_S [X86HwP] {aag : PASX L} {l : L} {a : ObjRef} (ha : xfr_obs aag l a) {s t : State DetExt}
    (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t) (hs : ∀ x, s.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x)
    (ht : ∀ x, t.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x) {x y : Unit × State DetExt}
    (hx : x ∈ ((lazyFpuRestore a : SMonad DetExt Unit) s).1) (hy : y ∈ ((lazyFpuRestore a : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have hA0 : AffectsEquivX aag l (setCAX s 0 .resumeCurThread) (setCAX t 0 .resumeCurThread) :=
    fun hc => StatesEquivForX.setCAX (hA hc) _ _
  obtain ⟨u, hu, c⟩ := xfe_lazy hx
  obtain ⟨u', hu', c'⟩ := xfe_lazy hy
  have eu : u = u' := by
    have h : s.kheap a = t.kheap a ∧ hwFpuOfX s a = hwFpuOfX t a := xfr_at (hS 0 .resumeCurThread) hA0 ha
    rw [hu, hu'] at h
    cases h.1
    rfl
  subst eu
  have ho0 := xfr_owner (hS 0 .resumeCurThread) hA0 hs ht
  have ho : s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner := ho0
  rcases c with ⟨hd, g⟩ | ⟨hd, hoa, g⟩ | ⟨hd, hoa, M, ex, k, i⟩
  · rcases c' with ⟨_, g'⟩ | ⟨hd', _⟩ | ⟨hd', _⟩
    · exact xfr_tog_S hS hA g g'
    · exact absurd hd hd'
    · exact absurd hd hd'
  · rcases c' with ⟨hd', _⟩ | ⟨_, _, g'⟩ | ⟨_, hoa', _⟩
    · exact absurd hd' hd
    · exact xfr_tog_S hS hA g g'
    · exact absurd (ho ▸ hoa) hoa'
  · rcases c' with ⟨hd', _⟩ | ⟨_, hoa', _⟩ | ⟨_, _, N, ey, k', i'⟩
    · exact absurd hd' hd
    · exact absurd (ho.symm ▸ hoa') hoa
    · rw [ex, ey]
      exact xfr_post_S hS hA ho k k' i i'

/-- `xas_switch_pair` for `SchedEqX` inputs (the current thread and the action are not compared). -/
theorem xas_switch_sched [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hS : SchedEqX aag s t)
    (hA : AffectsEquivX aag l s t) (distinct : aag.DomainsDistinct) (hs : XasDom aag s) (ht : XasDom aag t)
    {a b : ObjRef} {u v : Tcb} (ha : s.kheap a = some (.tcb u)) (had : u.tcbDomain = s.curDomain)
    (hb : t.kheap b = some (.tcb v)) (hbd : v.tcbDomain = t.curDomain) (hab : xfr_obs aag l a ∨ xfr_obs aag l b → a = b)
    {x y : Unit × State DetExt} (hx : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) : SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold archSwitchToThread at hx hy
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨⟨_, t1⟩, g1, g2⟩ := bind_mem hy
  obtain ⟨c, es⟩ := xas_setVmRoot a s _ h1
  obtain ⟨d, et⟩ := xas_setVmRoot b t _ g1
  rw [show s1 = _ from es] at h2
  rw [show t1 = _ from et] at g2
  have hI' : SchedEqX aag (xcb_setCr3 s c) (xcb_setCr3 t d) := fun c0 a0 => xcb_reads_cr3 (hS c0 a0) c d
  have hA' := xcb_affects_cr3 hA c d
  obtain ⟨lb, e⟩ := distinct s.curDomain
  have e' : aag.domainAbs t.curDomain = {lb} := by rw [← (hS 0 .resumeCurThread).curDomain]; exact e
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
    exact xfr_lazy_S oa hI' hA' (fun z hz => (os z hz).2 oa) (fun z hz => (ot z hz).2 oa) h2 g2
  · have na : ¬xfr_obs aag l a := fun h => obs (Or.inl h)
    have nb : ¬xfr_obs aag l b := fun h => obs (Or.inr h)
    have S := xas_silent_lazy (σ := xcb_setCr3 s c) na (fun z hz h => na ((os z hz).1 h)) h2
    have T := xas_silent_lazy (σ := xcb_setCr3 t d) nb (fun z hz h => nb ((ot z hz).1 h)) g2
    exact ⟨S.1.sched.symm.trans (hI'.trans T.1.sched), S.2.symm.trans (hA'.trans T.2)⟩

/-- `archPrepareNextDomain` in two `SchedEqX` runs (observed domain: paired; other domains: silent). -/
theorem prepare_schedX [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hS : SchedEqX aag s t)
    (hA : AffectsEquivX aag l s t) (distinct : aag.DomainsDistinct) (hs : XasDom aag s) (ht : XasDom aag t)
    {x y : Unit × State DetExt} (hx : x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) t).1) : SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨lb, e⟩ := distinct s.curDomain
  have e' : aag.domainAbs t.curDomain = {lb} := by rw [← (hS 0 .resumeCurThread).curDomain]; exact e
  obtain ⟨M, ex, k, i⟩ := xfe_switch (new := none) hx
  obtain ⟨N, ey, k', i'⟩ := xfe_switch (new := none) hy
  rw [ex, ey]
  by_cases hz : ∃ z, aag.objAbs z = lb ∧ xfr_obs aag l z
  · obtain ⟨z, hl, hobs⟩ := hz
    have hA0 : AffectsEquivX aag l (setCAX s 0 .resumeCurThread) (setCAX t 0 .resumeCurThread) :=
      fun hc => StatesEquivForX.setCAX (hA hc) _ _
    have ho0 := xfr_owner (hS 0 .resumeCurThread) hA0 (fun a ha => (xas_obs_label ((xas_owner_label hs e ha).trans hl.symm)).2 hobs)
        (fun a ha => (xas_obs_label ((xas_owner_label ht e' ha).trans hl.symm)).2 hobs)
    have ho : s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner := ho0
    exact xfr_post_S hS hA ho k k' i i'
  · have ns : ∀ a, s.archState.x64CurrentFpuOwner = some a → ¬xfr_obs aag l a := fun a ha h => hz ⟨a, xas_owner_label hs e ha, h⟩
    have nt : ∀ a, t.archState.x64CurrentFpuOwner = some a → ¬xfr_obs aag l a := fun a ha h => hz ⟨a, xas_owner_label ht e' ha, h⟩
    have S := xas_silent_switch (aag := aag) (l := l) (σ := s) (new := none) (M := M) k ns (fun a h => by cases h)
    have T := xas_silent_switch (aag := aag) (l := l) (σ := t) (new := none) (M := N) k' nt (fun a h => by cases h)
    exact ⟨S.1.sched.symm.trans (hS.trans T.1.sched), S.2.symm.trans (hA.trans T.2)⟩

end

end Fl4Proofs.P4
