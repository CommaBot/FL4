/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d: the FPU switch in the observed case** (l4v `FPU_IF`). Observed means
readable by the subject or by `l` (`xfr_obs`). When the owners and the candidate are observed, both runs take the same branch and
their post-states are paired. Named premise: [P] `X86HwP`.
-/
import Fl4Proofs.P4.ConfFpuEvalX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Observed by the subject, or by `l` when the subject can affect `l`. -/
def xfr_obs (aag : PASX L) (l : L) (x : ObjRef) : Prop := aag.canRead x ∨ aag.canAffect l x

theorem xfr_at {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {x : ObjRef} (hx : xfr_obs aag l x) : s.kheap x = t.kheap x ∧ hwFpuOfX s x = hwFpuOfX t x := by
  rcases hx with h | ⟨hc, h⟩
  · exact ⟨(hI.states _ h).kheap x rfl, (hI.states _ h).fpu x rfl⟩
  · exact ⟨(hA hc).kheap x h, (hA hc).fpu x h⟩

theorem xfr_owner_iff {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {x : ObjRef} (hx : xfr_obs aag l x) :
    s.archState.x64CurrentFpuOwner = some x ↔ t.archState.x64CurrentFpuOwner = some x := by
  have e := (xfr_at hI hA hx).2
  unfold hwFpuOfX at e
  by_cases a : s.archState.x64CurrentFpuOwner = some x
  · by_cases b : t.archState.x64CurrentFpuOwner = some x
    · exact ⟨fun _ => b, fun _ => a⟩
    · simp [a, b] at e
  · by_cases b : t.archState.x64CurrentFpuOwner = some x
    · simp [a, b] at e
    · exact ⟨fun h => absurd h a, fun h => absurd h b⟩

/-- Observed owners are the same owner. -/
theorem xfr_owner {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : ∀ x, s.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x)
    (ht : ∀ x, t.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x) :
    s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner := by
  cases a : s.archState.x64CurrentFpuOwner with
  | some x => exact ((xfr_owner_iff hI hA (hs x a)).1 a).symm
  | none =>
    cases b : t.archState.x64CurrentFpuOwner with
    | none => rfl
    | some y =>
      have := (xfr_owner_iff hI hA (ht y b)).2 b
      rw [a] at this
      cases this

/-- The heap updates of the switch keep the ASID pools. -/
theorem xfr_pool (f : Tcb → Tcb) (p : Option ObjRef) (σ : State DetExt) (q : ObjRef) :
    asidPoolOfX { σ with kheap := xfe_upd f p σ.kheap } q = asidPoolOfX σ q := by
  have h : xfe_upd f p σ.kheap q = σ.kheap q ∨ xfe_upd f p σ.kheap q = (σ.kheap q).map (xfe_obj f) := by
    unfold xfe_upd
    by_cases hp : p = some q
    · exact Or.inr (by simp [hp])
    · exact Or.inl (by simp [hp])
  unfold asidPoolOfX
  dsimp only
  rcases h with h | h
  · simp only [h]
  · cases hk : σ.kheap q with
    | none => simp [h, hk]
    | some ko => cases ko <;> simp [h, hk, xfe_obj]

theorem xfr_pool_upd (f : Tcb → Tcb) (p : Option ObjRef) (σ : State DetExt) (K : ObjRef → Option KernelObject) (q : ObjRef) :
    asidPoolOfX { σ with kheap := xfe_upd f p K } q = asidPoolOfX { σ with kheap := K } q :=
  xfr_pool f p { σ with kheap := K } q

theorem xfr_pool_heap (s : State DetExt) (new : Option ObjRef) (q : ObjRef) :
    asidPoolOfX { s with kheap := xfe_heap s new } q = asidPoolOfX s q :=
  (xfr_pool_upd _ _ s _ q).trans ((xfr_pool_upd _ _ s _ q).trans (xfr_pool_upd _ _ s _ q))

theorem xfr_upd_congr {f : Tcb → Tcb} {p : Option ObjRef} {K K' : ObjRef → Option KernelObject} {x : ObjRef}
    (h : K x = K' x) : xfe_upd f p K x = xfe_upd f p K' x := by
  unfold xfe_upd
  rw [h]

/-- Paired post-states of the switch, for two runs with the same owner. -/
theorem xfr_states {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t)
    (ho : s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner) {new : Option ObjRef} {M N : MachineState}
    (k : XcbMKeep s.machineState M) (k' : XcbMKeep t.machineState N) (hi : xfe_img s new M) (hi' : xfe_img t new N) :
    StatesEquivForX P Q R S T (xfe_post s new M) (xfe_post t new N) := by
  have hsv : ∀ x, P x →
      xfe_upd (xfe_save (readFpuStateVal s.machineState.machineStateRest)) s.archState.x64CurrentFpuOwner s.kheap x =
      xfe_upd (xfe_save (readFpuStateVal t.machineState.machineStateRest)) t.archState.x64CurrentFpuOwner t.kheap x := by
    intro x hx
    have hk : s.kheap x = t.kheap x := h.kheap x hx
    rw [← ho]
    unfold xfe_upd
    by_cases hp : s.archState.x64CurrentFpuOwner = some x
    · have e := h.fpu x hx
      unfold hwFpuOfX at e
      simp only [← ho, hp, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      simp [hp, hk, e.1]
    · simp [hp, hk]
  exact
    { h with
      kheap := fun x hx => by
        show xfe_heap s new x = xfe_heap t new x
        unfold xfe_heap
        refine xfr_upd_congr ?_
        rw [← ho]
        exact xfr_upd_congr (by simpa only [← ho] using hsv x hx)
      machine := ⟨fun x hx => by simpa [k.mem, k'.mem] using h.machine.1 x hx,
        fun x hx => by simpa [k.dev, k'.dev] using h.machine.2 x hx⟩
      irqMasks := by simpa [k.masks, k'.masks] using h.irqMasks
      asids := fun a ha hr => by
        have e := h.asids a ha hr
        have p1 : ∀ q, asidPoolOfX (xfe_post s new M) q = asidPoolOfX s q := fun q => xfr_pool_heap s new q
        have p2 : ∀ q, asidPoolOfX (xfe_post t new N) q = asidPoolOfX t q := fun q => xfr_pool_heap t new q
        unfold EquivAsidX at e ⊢
        simpa only [p1, p2] using e
      fpu := fun x hx => by
        show (if new = some x then some (readFpuStateVal M.machineStateRest, M.fpuEnabled) else none) =
          (if new = some x then some (readFpuStateVal N.machineStateRest, N.fpuEnabled) else none)
        by_cases hn : new = some x
        · subst hn
          obtain ⟨e1, u, hu, r⟩ := hi
          obtain ⟨e1', u', hu', r'⟩ := hi'
          have eu := hsv x hx
          rw [hu, hu'] at eu
          cases eu
          simp [e1, e1', r, r']
        · simp [hn] }

theorem xfr_post {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (ho : s.archState.x64CurrentFpuOwner = t.archState.x64CurrentFpuOwner) {new : Option ObjRef} {M N : MachineState}
    (k : XcbMKeep s.machineState M) (k' : XcbMKeep t.machineState N) (hi : xfe_img s new M) (hi' : xfe_img t new N) :
    ReadsEquivX aag (xfe_post s new M) (xfe_post t new N) ∧ AffectsEquivX aag l (xfe_post s new M) (xfe_post t new N) :=
  ⟨{ hI with
      states := fun d hd => xfr_states (hI.states d hd) ho k k' hi hi'
      irqState := by simpa [k.irqState, k'.irqState] using hI.irqState
      timeState := by simpa [k.timeState, k'.timeState] using hI.timeState
      lastMachineTime := by simpa [k.lastTime, k'.lastTime] using hI.lastMachineTime },
    fun hc => xfr_states (hA hc) ho k k' hi hi'⟩

theorem xfr_tog {aag : PASX L} {l : L} {s t s' t' : State DetExt} {b : Bool} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (h : xfe_tog s s' b) (h' : xfe_tog t t' b) :
    ReadsEquivX aag s' t' ∧ AffectsEquivX aag l s' t' := by
  obtain ⟨M, e, k, r, n⟩ := h
  obtain ⟨N, e', k', r', n'⟩ := h'
  have hF : XcbFpuStep s.machineState t.machineState M N := fun h1 _ => by
    rw [r, r', n, n']
    exact ⟨h1, rfl⟩
  rw [e, e']
  exact ⟨xcb_reads_machine hI k k' hF, fun hc => xcb_states_machine (hA hc) k k' hF⟩

/-- l4v `switch_local_fpu_owner_reads_respects`, observed owner (or none). -/
theorem xfr_rr_switch [X86HwP] {aag : PASX L} {l : L} (new : Option ObjRef) :
    ReadsRespectsX aag l (fun s => ∀ x, s.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x)
      (switchLocalFpuOwner new : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨M, ex, k, i⟩ := xfe_switch hx
  obtain ⟨N, ey, k', i'⟩ := xfe_switch hy
  rw [ex, ey]
  exact ⟨rfl, xfr_post hI hA (xfr_owner hI hA hs ht) k k' i i'⟩

theorem xfr_rr_prepare [X86HwP] {aag : PASX L} {l : L} :
    ReadsRespectsX aag l (fun s => ∀ x, s.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x)
      (archPrepareNextDomain : SMonad DetExt Unit) := xfr_rr_switch none

theorem xfr_rr_lazy [X86HwP] {aag : PASX L} {l : L} {a : ObjRef} (ha : xfr_obs aag l a) :
    ReadsRespectsX aag l (fun s => ∀ x, s.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x)
      (lazyFpuRestore a : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨u, hu, c⟩ := xfe_lazy hx
  obtain ⟨u', hu', c'⟩ := xfe_lazy hy
  have eu : u = u' := by
    have h := (xfr_at hI hA ha).1
    rw [hu, hu'] at h
    cases h
    rfl
  subst eu
  have ho := xfr_owner hI hA hs ht
  rcases c with ⟨hd, g⟩ | ⟨hd, hoa, g⟩ | ⟨hd, hoa, M, ex, k, i⟩
  · rcases c' with ⟨_, g'⟩ | ⟨hd', _⟩ | ⟨hd', _⟩
    · exact ⟨rfl, xfr_tog hI hA g g'⟩
    · exact absurd hd hd'
    · exact absurd hd hd'
  · rcases c' with ⟨hd', _⟩ | ⟨_, _, g'⟩ | ⟨_, hoa', _⟩
    · exact absurd hd' hd
    · exact ⟨rfl, xfr_tog hI hA g g'⟩
    · exact absurd (ho ▸ hoa) hoa'
  · rcases c' with ⟨hd', _⟩ | ⟨_, hoa', _⟩ | ⟨_, _, N, ey, k', i'⟩
    · exact absurd hd' hd
    · exact absurd (ho.symm ▸ hoa') hoa
    · rw [ex, ey]
      exact ⟨rfl, xfr_post hI hA ho k k' i i'⟩

/-- l4v `fpu_release_reads_respects`, observed thread. No condition on the owner. -/
theorem xfr_rr_release [X86HwP] {aag : PASX L} {l : L} {a : ObjRef} (ha : xfr_obs aag l a) :
    ReadsRespectsX aag l (fun _ => True) (fpuRelease a : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  unfold fpuRelease at hx hy
  obtain ⟨⟨c, s0⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨ec, es⟩ := Prod.mk.inj (show (c, s0) = (s.archState.x64CurrentFpuOwner, s) from h1)
  rw [es, ec] at h2
  obtain ⟨⟨d, t0⟩, g1, g2⟩ := bind_mem hy
  obtain ⟨ed, et⟩ := Prod.mk.inj (show (d, t0) = (t.archState.x64CurrentFpuOwner, t) from g1)
  rw [et, ed] at g2
  have iff := xfr_owner_iff hI hA ha
  unfold NonDet.when at h2 g2
  by_cases o : s.archState.x64CurrentFpuOwner = some a
  · have o' := iff.1 o
    rw [ite_eq_left o] at h2
    rw [ite_eq_left o'] at g2
    have hs : ∀ z, s.archState.x64CurrentFpuOwner = some z → xfr_obs aag l z := fun z e => by
      rw [o] at e
      cases e
      exact ha
    have ht : ∀ z, t.archState.x64CurrentFpuOwner = some z → xfr_obs aag l z := fun z e => by
      rw [o'] at e
      cases e
      exact ha
    exact xfr_rr_switch none s t hI hA hs ht x h2 y g2
  · have o' : ¬t.archState.x64CurrentFpuOwner = some a := fun h => o (iff.2 h)
    rw [ite_eq_right o] at h2
    rw [ite_eq_right o'] at g2
    rw [pure_mem h2, pure_mem g2]
    exact ⟨rfl, hI, hA⟩

end

end Fl4Proofs.P4
