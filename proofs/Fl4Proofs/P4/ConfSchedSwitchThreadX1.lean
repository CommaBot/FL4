/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the `switchThread` arm of `schedule` in two runs** (l4v
`schedule_switch_thread_branch`). Both runs have the same candidate. The current thread is readable and the same, or it is
the idle thread and not schedulable. The branch either requeues the candidate and chooses again, or switches to it.

[S]: the current domain and the candidate are readable (a hidden domain with different candidates is not covered).
[P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedQDomX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xss_append_sub {t z : ObjRef} {q : List ObjRef} (h : z ∈ tcbSchedAppend t q) : z ∈ q ∨ z = t := by
  unfold tcbSchedAppend at h
  split_ifs at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)

theorem xss_enq_frame {σ : State DetExt} {b : Bool} {c : ObjRef} {x : Tcb} (hk : σ.kheap c = some (.tcb x))
    {e : Unit × State DetExt} (he : e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1) :
    e.2.kheap = σ.kheap ∧ e.2.curDomain = σ.curDomain ∧ e.2.idleThread = σ.idleThread := by
  rcases when_memS he with ⟨-, h⟩ | ⟨-, h⟩
  · rw [tcbSchedAction_eqZ _ hk] at h
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h]
    exact ⟨rfl, rfl, rfl⟩

/-- The current thread's priority as the branch reads it. -/
def xssPrio (c it : ObjRef) (x : Tcb) : Priority := if c ≠ it then x.tcbPriority else 0

/-- `scheduleSwitchThreadFastfail` and the highest-priority test, as one condition. -/
def xssRej (c : ObjRef) (x xp : Tcb) (σ : State DetExt) : Prop :=
  decide (c ≠ σ.idleThread → xp.tcbPriority < xssPrio c σ.idleThread x) = true ∧
    ¬ decide (isHighestPrio σ.curDomain xp.tcbPriority σ) = true

/-- The candidate goes back into its queue and a new thread is chosen. -/
def xssRequeue (act : ObjRef → List ObjRef → List ObjRef) (p : ObjRef) : SMonad DetExt Unit := do
  tcbSchedAction act p
  setSchedulerAction .chooseNewThread
  scheduleChooseNewThread

/-- The switch to the candidate. -/
def xssSwitch (p : ObjRef) : SMonad DetExt Unit := do
  guardedSwitchTo p
  setSchedulerAction .resumeCurThread

/-- **The three ways through the branch.** -/
theorem xss_cases {σ : State DetExt} {p c : ObjRef} {b : Bool} {xc xp : Tcb} (hc : σ.kheap c = some (.tcb xc))
    (hp : σ.kheap p = some (.tcb xp)) {x : Unit × State DetExt}
    (hx : x ∈ ((scheduleSwitchThreadBranch p c b : SMonad DetExt Unit) σ).1) :
    ∃ e ∈ ((NonDet.when (b = true) (tcbSchedAction tcbSchedEnqueue c) : SMonad DetExt Unit) σ).1,
      (xssRej c xc xp e.2 ∧ x ∈ ((xssRequeue tcbSchedEnqueue p) e.2).1) ∨
      (¬ xssRej c xc xp e.2 ∧ (b = true ∧ xssPrio c e.2.idleThread xc = xp.tcbPriority) ∧
        x ∈ ((xssRequeue tcbSchedAppend p) e.2).1) ∨
      (¬ xssRej c xc xp e.2 ∧ ¬ (b = true ∧ xssPrio c e.2.idleThread xc = xp.tcbPriority) ∧ x ∈ ((xssSwitch p) e.2).1) := by
  unfold scheduleSwitchThreadBranch at hx
  obtain ⟨e, he, h1⟩ := bind_mem hx
  have fr := xss_enq_frame hc he
  have hp' : e.2.kheap p = some (.tcb xp) := by rw [fr.1]; exact hp
  have hc' : e.2.kheap c = some (.tcb xc) := by rw [fr.1]; exact hc
  refine ⟨e, he, ?_⟩
  obtain ⟨i, hi, h2⟩ := bind_mem h1
  have ei : i = (e.2.idleThread, e.2) := hi
  rw [ei] at h2
  dsimp only at h2
  obtain ⟨tp, htp, h3⟩ := bind_mem h2
  obtain ⟨x1, hk1, e1⟩ := threadGet_memZ htp
  have hx1 : x1 = xp := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hp'))
  rw [e1, hx1] at h3
  dsimp only at h3
  have h4 : x ∈ ((scheduleSwitchThreadFastfail c e.2.idleThread (xssPrio c e.2.idleThread xc) xp.tcbPriority >>= fun fastfail =>
      NonDet.gets (fun s : State DetExt => s.curDomain) >>= fun curDom =>
      NonDet.gets (fun s : State DetExt => decide (isHighestPrio curDom xp.tcbPriority s)) >>= fun highest =>
      if fastfail = true ∧ ¬highest = true then xssRequeue tcbSchedEnqueue p
      else if b = true ∧ xssPrio c e.2.idleThread xc = xp.tcbPriority then xssRequeue tcbSchedAppend p
      else xssSwitch p : SMonad DetExt Unit) e.2).1 := by
    unfold xssPrio
    by_cases h : c ≠ e.2.idleThread
    · rw [if_pos h] at h3 ⊢
      obtain ⟨cp, hcp, k⟩ := bind_mem h3
      obtain ⟨x2, hk2, e2⟩ := threadGet_memZ hcp
      have hx2 : x2 = xc := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hc'))
      rw [e2, hx2] at k
      exact k
    · rw [if_neg h] at h3 ⊢
      first
        | exact h3
        | (obtain ⟨cp, hcp, k⟩ := bind_mem h3
           have e2 : cp = ((0 : Priority), e.2) := hcp
           rw [e2] at k
           exact k)
  obtain ⟨ff, hff, h5⟩ := bind_mem h4
  have eff : ff = (decide (c ≠ e.2.idleThread → xp.tcbPriority < xssPrio c e.2.idleThread xc), e.2) := hff
  rw [eff] at h5
  dsimp only at h5
  obtain ⟨cd, hcd, h6⟩ := bind_mem h5
  have ecd : cd = (e.2.curDomain, e.2) := hcd
  rw [ecd] at h6
  dsimp only at h6
  obtain ⟨hh, hhh, h7⟩ := bind_mem h6
  have ehh : hh = (decide (isHighestPrio e.2.curDomain xp.tcbPriority e.2), e.2) := hhh
  rw [ehh] at h7
  dsimp only at h7
  by_cases r : xssRej c xc xp e.2
  · rw [if_pos (show _ ∧ _ from r)] at h7
    exact Or.inl ⟨r, h7⟩
  · rw [if_neg (show ¬ (_ ∧ _) from r)] at h7
    by_cases q : b = true ∧ xssPrio c e.2.idleThread xc = xp.tcbPriority
    · rw [if_pos q] at h7
      exact Or.inr (Or.inl ⟨r, q, h7⟩)
    · rw [if_neg q] at h7
      exact Or.inr (Or.inr ⟨r, q, h7⟩)

theorem xss_requeue_rr [X86HwP] (aag : PASX L) (l : L) (act : ObjRef → List ObjRef → List ObjRef)
    (hsub : ∀ c q z, z ∈ act c q → z ∈ q ∨ z = c) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hQs : ChQX aag l s) (hQt : ChQX aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hidle : s.idleThread = t.idleThread) {p : ObjRef} {xp : Tcb} (hps : s.kheap p = some (.tcb xp))
    (hpt : t.kheap p = some (.tcb xp)) {x y : Unit × State DetExt} (hx : x ∈ ((xssRequeue act p) s).1)
    (hy : y ∈ ((xssRequeue act p) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CtOutX aag l x.2.curThread y.2.curThread ∧
      x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread := by
  unfold xssRequeue at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨b, hb, g1⟩ := bind_mem hy
  rw [tcbSchedAction_eqZ _ hps] at ha
  rw [tcbSchedAction_eqZ _ hpt] at hb
  rw [Set.mem_singleton_iff.mp ha] at h1
  rw [Set.mem_singleton_iff.mp hb] at g1
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain ⟨d, hdd, g2⟩ := bind_mem g1
  have ec : c = ((), { rqMap s xp.tcbDomain xp.tcbPriority (act p) with schedulerAction := .chooseNewThread }) := hc
  have ed : d = ((), { rqMap t xp.tcbDomain xp.tcbPriority (act p) with schedulerAction := .chooseNewThread }) := hdd
  rw [ec] at h2
  rw [ed] at g2
  obtain ⟨e1, e2⟩ := rqMap_equiv hS hA xp.tcbDomain xp.tcbPriority (act p)
  have q1 := hQs.rqMap hps (act p) (fun q z hz => hsub p q z hz)
  have q2 := hQt.rqMap hpt (act p) (fun q z hz => hsub p q z hz)
  have S := SchedEqX.actUpd e1 .chooseNewThread .chooseNewThread (rqMap s xp.tcbDomain xp.tcbPriority (act p)).reprogramTimer
    (rqMap t xp.tcbDomain xp.tcbPriority (act p)).reprogramTimer
  have A := AffectsEquivX.actUpd e2 .chooseNewThread .chooseNewThread (rqMap s xp.tcbDomain xp.tcbPriority (act p)).reprogramTimer
    (rqMap t xp.tcbDomain xp.tcbPriority (act p)).reprogramTimer
  have i1 : ChQX aag l { rqMap s xp.tcbDomain xp.tcbPriority (act p) with schedulerAction := .chooseNewThread } :=
    ⟨q1.dom, q1.qdom, q1.fpu, q1.idle⟩
  have i2 : ChQX aag l { rqMap t xp.tcbDomain xp.tcbPriority (act p) with schedulerAction := .chooseNewThread } :=
    ⟨q2.dom, q2.qdom, q2.fpu, q2.idle⟩
  obtain ⟨f1, f2, ct, sa1, sa2, -⟩ := scn_rrX aag l S A i1.toChInX i2.toChInX hd hcls hidle h2 g2
  exact ⟨f1, f2, ct, sa1, sa2⟩

theorem xss_switch_rr [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hQs : ChQX aag l s) (hQt : ChQX aag l t) (hd : aag.DomainsDistinct) {p : ObjRef} {xp : Tcb}
    (hps : s.kheap p = some (.tcb xp)) (hpt : t.kheap p = some (.tcb xp)) (hrd : aag.canRead p) {x y : Unit × State DetExt}
    (hx : x ∈ ((xssSwitch p) s).1) (hy : y ∈ ((xssSwitch p) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CtOutX aag l x.2.curThread y.2.curThread ∧
      x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread := by
  unfold xssSwitch at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨b, hb, g1⟩ := bind_mem hy
  obtain ⟨da, z1, hz1, e1⟩ := guardedSwitchTo_evalX hps ha
  obtain ⟨db, z2, hz2, e2⟩ := guardedSwitchTo_evalX hpt hb
  obtain ⟨hsw, hAsw⟩ := xas_switch_sched hS hA hd ⟨hQs.fpu, hQs.dom⟩ ⟨hQt.fpu, hQt.dom⟩ hps da hpt db (fun _ => rfl) hz1 hz2
  have S := (rqMap_equiv hsw hAsw xp.tcbDomain xp.tcbPriority (tcbSchedDequeue p)).1.ctBoth p p
  have A := (rqMap_equiv hsw hAsw xp.tcbDomain xp.tcbPriority (tcbSchedDequeue p)).2.ctBoth p p
  rw [← e1, ← e2] at S A
  have ex : x = ((), { a.2 with schedulerAction := .resumeCurThread }) := h1
  have ey : y = ((), { b.2 with schedulerAction := .resumeCurThread }) := g1
  have ca : a.2.curThread = p := by rw [e1]
  have cb : b.2.curThread = p := by rw [e2]
  rw [ex, ey]
  exact ⟨SchedEqX.actUpd S .resumeCurThread .resumeCurThread a.2.reprogramTimer b.2.reprogramTimer,
    AffectsEquivX.actUpd A .resumeCurThread .resumeCurThread a.2.reprogramTimer b.2.reprogramTimer,
    Or.inl ⟨ca.trans cb.symm, Or.inl (ca.symm ▸ hrd)⟩, rfl, rfl⟩

/-- **The `switchThread` arm in two runs.** -/
theorem xss_branch_rr [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hQs : ChQX aag l s) (hQt : ChQX aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hidle : s.idleThread = t.idleThread) (hdr : aag.canReadDomain s.curDomain) {c : ObjRef} {xs xt : Tcb}
    (hks : s.kheap c = some (.tcb xs)) (hkt : t.kheap c = some (.tcb xt)) {bs bt : Bool}
    (hcl : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ (c = s.idleThread ∧ bs = false ∧ bt = false))
    {p : ObjRef} {xp : Tcb} (hps : s.kheap p = some (.tcb xp)) (hpt : t.kheap p = some (.tcb xp)) (hrd : aag.canRead p)
    {x y : Unit × State DetExt} (hx : x ∈ ((scheduleSwitchThreadBranch p c bs : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((scheduleSwitchThreadBranch p c bt : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ CtOutX aag l x.2.curThread y.2.curThread ∧
      x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread := by
  obtain ⟨e, he, hx'⟩ := xss_cases hks hps hx
  obtain ⟨f, hf, hy'⟩ := xss_cases hkt hpt hy
  have hcl' : (aag.canRead c ∧ bs = bt ∧ xs = xt) ∨ SilentX aag l c := by
    rcases hcl with h | ⟨h, -, -⟩
    · exact Or.inl h
    · exact Or.inr (h ▸ hQs.idle)
  obtain ⟨S, A, q1, q2, i1, i2⟩ := enq_rrX aag l tcbSchedEnqueue (fun _ _ _ hz => enq_sub hz) hS hA hQs hQt hd hks hkt hcl' he hf
  have fe := xss_enq_frame hks he
  have ff := xss_enq_frame hkt hf
  have pe : e.2.kheap p = some (.tcb xp) := by rw [fe.1]; exact hps
  have pf : f.2.kheap p = some (.tcb xp) := by rw [ff.1]; exact hpt
  have ide : e.2.idleThread = f.2.idleThread := by rw [i1, i2]; exact hidle
  have hdt : e.2.curDomain = f.2.curDomain := (S 0 .resumeCurThread).curDomain
  have hq : e.2.readyQueues e.2.curDomain = f.2.readyQueues f.2.curDomain := by
    obtain ⟨l', hm, hr'⟩ := hdr
    rw [← fe.2.1] at hm
    rw [← hdt]
    exact ((S 0 .resumeCurThread).states l' hr').readyQueues e.2.curDomain ⟨l', hm, rfl⟩
  have hv : xssPrio c e.2.idleThread xs = xssPrio c f.2.idleThread xt := by
    rw [← ide]
    unfold xssPrio
    rcases hcl with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · rw [h]
    · have n : ¬ c ≠ e.2.idleThread := fun k => k (h.trans i1.symm)
      rw [if_neg n, if_neg n]
  have hb : bs = bt := by
    rcases hcl with ⟨-, h, -⟩ | ⟨-, h, h'⟩
    · exact h
    · rw [h, h']
  have hH : decide (isHighestPrio e.2.curDomain xp.tcbPriority e.2) = decide (isHighestPrio f.2.curDomain xp.tcbPriority f.2) := by
    refine decide_eq_decide.mpr ?_
    unfold isHighestPrio
    rw [hq]
  have hR : xssRej c xs xp e.2 ↔ xssRej c xt xp f.2 := by
    unfold xssRej
    rw [hH, hv, ide]
  have hQ : (bs = true ∧ xssPrio c e.2.idleThread xs = xp.tcbPriority) ↔
      (bt = true ∧ xssPrio c f.2.idleThread xt = xp.tcbPriority) := by rw [hb, hv]
  rcases hx' with ⟨r, h⟩ | ⟨r, q, h⟩ | ⟨r, q, h⟩ <;> rcases hy' with ⟨r', g⟩ | ⟨r', q', g⟩ | ⟨r', q', g⟩
  · exact xss_requeue_rr aag l _ (fun _ _ _ hz => enq_sub hz) S A q1 q2 hd hcls ide pe pf h g
  · exact absurd (hR.1 r) r'
  · exact absurd (hR.1 r) r'
  · exact absurd (hR.2 r') r
  · exact xss_requeue_rr aag l _ (fun _ _ _ hz => xss_append_sub hz) S A q1 q2 hd hcls ide pe pf h g
  · exact absurd (hQ.1 q) q'
  · exact absurd (hR.2 r') r
  · exact absurd (hQ.2 q') q
  · exact xss_switch_rr aag l S A q1 q2 hd pe pf hrd h g

end

end Fl4Proofs.P4
