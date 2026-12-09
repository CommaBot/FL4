/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `invokeDomain`** (l4v `invoke_domain_reads_respects`): `invokeDomainSet` here, and the
dispatcher over it and the two schedule arms of `ConfDomSchedX`.

`invokeSetDomain t d` releases the FPU when the domain changes (`xfr_rr_release`; no VCPU step on x86_64) and then `setDomain` moves the
thread between ready queues. The thread is readable, so its TCB, its old queue and `schedulable` agree in the two runs; the FPU release
keeps each thread's context pointer and the scheduler action (`xdom_release`).

Premises, all [S] (`XdomOk`): the target and its scheduling context are readable; `RschPre` (readable pending switch target and its context)
for `setDomain` and for `domainSetStart`. [P] `X86HwP` (the FPU release). No [J]/[W].
-/
import Fl4Proofs.P4.ConfDomSchedX
import Fl4Proofs.P4.ConfTcbBaseX
import Fl4Proofs.P4.ConfSchedOpsX
import Fl4Proofs.P4.ConfTopTimeX
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P4.ConfFpuRRX
import Fl4Proofs.P4.ConfVsMapX
import Fl4Proofs.P3.NtfnSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A TCB rewrite that keeps the context pointer, through one heap layer of the FPU switch. -/
theorem xdom_upd_back {f : Tcb → Tcb} (hf : ∀ t, (f t).tcbSchedContext = t.tcbSchedContext) {p : Option ObjRef}
    {K : ObjRef → Option KernelObject} {q : ObjRef} {z : Tcb} (h : xfe_upd f p K q = some (.tcb z)) :
    ∃ z0, K q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext := by
  unfold xfe_upd at h
  split_ifs at h
  · cases hk : K q with
    | none => rw [hk] at h; cases h
    | some o =>
      rw [hk] at h
      cases o <;> try (simp [xfe_obj] at h; done)
      rename_i t
      have e : f t = z := by simpa [xfe_obj] using h
      exact ⟨t, rfl, by rw [← e, hf]⟩
  · exact ⟨z, h, rfl⟩

theorem xdom_upd_fwd {f : Tcb → Tcb} (hf : ∀ t, (f t).tcbSchedContext = t.tcbSchedContext) (p : Option ObjRef)
    {K : ObjRef → Option KernelObject} {q : ObjRef} {x : Tcb} (h : K q = some (.tcb x)) :
    ∃ x', xfe_upd f p K q = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := by
  unfold xfe_upd
  split_ifs
  · exact ⟨f x, by rw [h]; rfl, hf x⟩
  · exact ⟨x, h, rfl⟩

/-- **`archPrepareSetDomain` keeps context pointers and the scheduler action.** -/
theorem xdom_release [X86HwP] {p : ObjRef} {d : Domain} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((archPrepareSetDomain p d : SMonad DetExt Unit) σ).1) :
    y.2.schedulerAction = σ.schedulerAction ∧
      (∀ q z, y.2.kheap q = some (.tcb z) → ∃ z0, σ.kheap q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext) ∧
      ∀ q x, σ.kheap q = some (.tcb x) → ∃ x', y.2.kheap q = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := by
  have same : y = ((), σ) → y.2.schedulerAction = σ.schedulerAction ∧
      (∀ q z, y.2.kheap q = some (.tcb z) → ∃ z0, σ.kheap q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext) ∧
      ∀ q x, σ.kheap q = some (.tcb x) → ∃ x', y.2.kheap q = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext := fun e => by
    rw [e]
    exact ⟨rfl, fun _ z hz => ⟨z, hz, rfl⟩, fun _ x hx => ⟨x, hx, rfl⟩⟩
  unfold archPrepareSetDomain at h
  obtain ⟨⟨c, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ec, es⟩ := Prod.mk.inj (show (c, s0) = (σ.curDomain, σ) from h1)
  rw [es, ec] at h2
  unfold NonDet.when at h2
  split_ifs at h2
  swap
  · exact same (pure_mem h2)
  unfold fpuRelease at h2
  obtain ⟨⟨o, s1⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨eo, es1⟩ := Prod.mk.inj (show (o, s1) = (σ.archState.x64CurrentFpuOwner, σ) from h3)
  rw [es1, eo] at h4
  unfold NonDet.when at h4
  split_ifs at h4
  swap
  · exact same (pure_mem h4)
  obtain ⟨M, e, -, -⟩ := xfe_switch h4
  rw [e]
  have f0 : ∀ v t, (xfe_save v t).tcbSchedContext = t.tcbSchedContext := fun _ _ => rfl
  have f1 : ∀ b t, (xfe_flag b t).tcbSchedContext = t.tcbSchedContext := fun _ _ => rfl
  refine ⟨rfl, fun q z hz => ?_, fun q x hx => ?_⟩
  · change xfe_heap σ none q = _ at hz
    unfold xfe_heap at hz
    obtain ⟨z1, h1, e1⟩ := xdom_upd_back (f1 true) hz
    obtain ⟨z2, h2, e2⟩ := xdom_upd_back (f1 false) h1
    obtain ⟨z3, h3, e3⟩ := xdom_upd_back (f0 _) h2
    exact ⟨z3, h3, e3.trans (e2.trans e1)⟩
  · obtain ⟨x1, h1, e1⟩ := xdom_upd_fwd (f0 (readFpuStateVal σ.machineState.machineStateRest)) σ.archState.x64CurrentFpuOwner hx
    obtain ⟨x2, h2, e2⟩ := xdom_upd_fwd (f1 false) σ.archState.x64CurrentFpuOwner h1
    obtain ⟨x3, h3, e3⟩ := xdom_upd_fwd (f1 true) none h2
    refine ⟨x3, ?_, e3.trans (e2.trans e1)⟩
    change xfe_heap σ none q = _
    unfold xfe_heap
    exact h3

/-- The writes of `setDomain` up to its `schedulable` test. -/
def xdom_w (σ : State DetExt) (tp : ObjRef) (x : Tcb) (d : Domain) : State DetExt :=
  updK (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)) tp (.tcb { x with tcbDomain := d })

/-- **`setDomain`** of a readable thread. -/
theorem setDomain_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tp : ObjRef} (ht : aag.canRead tp) {x : Tcb} (hk : s.kheap tp = some (.tcb x))
    (hsc : ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) (rs : RschPre aag s) (d : Domain) :
    ERun aag l (setDomain tp d : SMonad DetExt Unit) s t := fun a ha b hb => by
  have hk' : t.kheap tp = some (.tcb x) := (xcl_kheap hI hA (Or.inl ht)).symm.trans hk
  have run : ∀ σ : State DetExt, σ.kheap tp = some (.tcb x) → setDomain tp d σ =
      (do let sched ← NonDet.gets (schedulable tp)
          NonDet.when sched <| tcbSchedAction tcbSchedEnqueue tp
          NonDet.when (tp = σ.curThread) rescheduleRequired : SMonad DetExt Unit) (xdom_w σ tp x d) := fun σ h => by
    unfold setDomain
    rw [nd_gets_bind]
    rw [nd_bind_one (tcbSchedAction_eqZ _ h)]
    rw [nd_bind_one (show threadSetDomain (Z := DetExt) tp d (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)) =
      ({((), xdom_w σ tp x d)}, False) from threadSet_eq (fun tcb => { tcb with tcbDomain := d }) h)]
  rw [run s hk] at ha
  rw [run t hk', ← hI.curThread] at hb
  have R := rqMap_readsX hI hA x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)
  have W := xbl_write2 R.1 R.2 tp (a := .tcb { x with tcbDomain := d }) (b := .tcb { x with tcbDomain := d }) trivial trivial
    (fun _ => rfl)
  have kw : ∀ σ : State DetExt, (xdom_w σ tp x d).kheap tp = some (.tcb { x with tcbDomain := d }) := fun σ => by
    rw [xdom_w, updK_kheap, Function.update_self]
  have sch : schedulable tp (xdom_w s tp x d) = schedulable tp (xdom_w t tp x d) :=
    schedulable_agreeX W.1 ht (fun y sc hy e => by
      have hy' : (xdom_w s tp x d).kheap tp = some (.tcb y) := hy
      rw [kw s] at hy'
      rw [← KernelObject.tcb.inj (Option.some.inj hy')] at e
      exact hsc sc e)
  have rw1 : RschPre aag (xdom_w s tp x d) := by
    refine ⟨rs.sw, fun q y sc e hy h => ?_⟩
    rw [xdom_w, updK_kheap] at hy
    by_cases c : q = tp
    · rw [c, Function.update_self] at hy
      rw [← KernelObject.tcb.inj (Option.some.inj hy)] at h
      exact rs.sc q x sc e (c ▸ hk) h
    · rw [Function.update_of_ne c] at hy
      exact rs.sc q y sc e hy h
  rw [nd_gets_bind] at ha hb
  rw [← sch] at hb
  obtain ⟨c, hc, ha1⟩ := bind_mem ha
  obtain ⟨e, he, hb1⟩ := bind_mem hb
  have enq : e.1 = c.1 ∧ ReadsEquivX aag c.2 e.2 ∧ AffectsEquivX aag l c.2 e.2 ∧ RschPre aag c.2 := by
    unfold NonDet.when at hc he
    split_ifs at hc he
    · rw [tcbSchedAction_eqZ _ (kw s)] at hc
      rw [tcbSchedAction_eqZ _ (kw t)] at he
      rw [Set.mem_singleton_iff.mp hc, Set.mem_singleton_iff.mp he]
      have R2 := rqMap_readsX W.1 W.2 d x.tcbPriority (tcbSchedEnqueue tp)
      exact ⟨rfl, R2.1, R2.2, ⟨rw1.sw, rw1.sc⟩⟩
    · rw [pure_mem hc, pure_mem he]
      exact ⟨rfl, W.1, W.2, rw1⟩
  obtain ⟨-, I2, A2, r2⟩ := enq
  unfold NonDet.when at ha1 hb1
  split_ifs at ha1 hb1
  · exact resched_rr I2 A2 r2 a ha1 b hb1
  · rw [pure_mem ha1, pure_mem hb1]
    exact ⟨rfl, I2, A2⟩

/-- **`invokeSetDomain`**. -/
theorem invokeSetDomain_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {tp : ObjRef} (ht : aag.canRead tp) {x : Tcb} (hk : s.kheap tp = some (.tcb x))
    (hsc : ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) (rs : RschPre aag s) (d : Domain) :
    ERun aag l (invokeSetDomain tp d : SMonad DetExt Unit) s t := by
  unfold invokeSetDomain
  have prep : ERun aag l (archPrepareSetDomain tp d : SMonad DetExt Unit) s t := fun a ha b hb => by
    unfold archPrepareSetDomain at ha hb
    rw [nd_gets_bind] at ha hb
    rw [← hI.curDomain] at hb
    unfold NonDet.when at ha hb
    split_ifs at ha hb
    · exact xfr_rr_release (Or.inl ht) s t hI hA trivial trivial a ha b hb
    · rw [pure_mem ha, pure_mem hb]
      exact ⟨rfl, hI, hA⟩
  refine rr_bind prep (fun _ s1 t1 h1 _ I1 A1 => ?_)
  obtain ⟨act, back, fwd⟩ := xdom_release h1
  obtain ⟨x', hk1, ex⟩ := fwd tp x hk
  have r1 : RschPre aag s1 := by
    refine ⟨fun p e => rs.sw p (act.symm.trans e), fun p y sc e hy h => ?_⟩
    obtain ⟨y0, h0, e0⟩ := back p y hy
    exact rs.sc p y0 sc (act.symm.trans e) h0 (e0.trans h)
  exact setDomain_rr I1 A1 ht hk1 (fun sc e => hsc sc (ex.symm.trans e)) r1 d

/-- The premises of each domain arm. -/
def XdomOk (aag : PASX L) (s : State DetExt) : DomainInvocation → Prop
  | .invokeDomainSet tp _ => aag.canRead tp ∧ RschPre aag s ∧
      ∃ x, s.kheap tp = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc
  | .invokeDomainScheduleSetStart _ => RschPre aag s
  | .invokeDomainScheduleConfigure _ _ _ => True

/-- **`invoke_domain_reads_respects`**. -/
theorem invokeDomain_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (i : DomainInvocation) (h : XdomOk aag s i) :
    ERun aag l (invokeDomain i : SMonad DetExt Unit) s t := by
  cases i with
  | invokeDomainSet tp d =>
    obtain ⟨ht, rs, x, hk, hsc⟩ := h
    exact invokeSetDomain_rr hI hA ht hk hsc rs d
  | invokeDomainScheduleSetStart n => exact fun a ha b hb => domainSetStart_rr hI hA h.sw h.sc n ha hb
  | invokeDomainScheduleConfigure n d dur => exact fun a ha b hb => domainScheduleConfigure_rr hI hA n d dur ha hb

/-- The `invokeDomain` arm of `performInvocation`. -/
theorem xdom_perform_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (block call donate : Bool) (i : DomainInvocation) (h : XdomOk aag s i) :
    ERun aag l (performInvocation block call donate (.invokeDomain i) : PMonad DetExt (List Data)) s t := by
  unfold performInvocation
  exact liftE_rr (rr_bind (invokeDomain_rr hI hA i h) fun _ _ _ _ _ I A => pureRR I A _)

end

end Fl4Proofs.P4
