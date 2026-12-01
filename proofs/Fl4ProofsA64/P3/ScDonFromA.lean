/-
P3 (aarch64, A64-P3-MCS gen 11): **`sched_context_donate` of a bound SC** on `SchedSRA` (ruling 02:05Z gen-11
item 3: the donation of `reply_push`; x86 `P3/XTopJointPushDon`'s `testReschedule_curN` / `donate_curN_eq` (spec)
and `P3/ScCallPushRef`'s `push_donate_refines` (its donation half), ported).

* `unbTStA` / `unbTStA_kheap`: the spec state after `tcb_sched_context := none` at one TCB.
* `setRqA_selfA`, **`tcbReleaseRemove_notA`** (x86 `tcbReleaseRemove_not`), **`testReschedule_posA`** /
  **`testReschedule_negA`** (x86 `testReschedule_curN`, here for any action): the spec pieces.
* **`donate_fromSpecA`** (x86 `donate_curN_eq`, any scheduler action): l4v `sched_context_donate p d` of an SC
  bound to `f` (in no queue) is the dequeue / release-remove no-ops, `f`'s unbinding, `test_reschedule f` (whose
  outcome `σR` is given) and the binding to `d` (`donStA σR`).
* **`SchedSRA.unbindTA`** (x86 `SchedRel.set_tcb_sc` with `v = 0`, the TCB half of `unbindA`): `f.SC := 0` of a
  thread in no release queue keeps `SchedSRA` (same `Z`), the spec unbinding only the TCB (`unbTStA`; the SC still
  names `f`); `SchedSRN.unbT_mfr`: its frame `MFrA`.
* **`sc_donate_fromA`** (x86 `push_donate_refines`' donation): FL4's `schedcontext::donate sc d` of an SC bound to
  `f` (`f.SC = sc`) against l4v `sched_context_donate`: single spec outcome, `SchedSRB … (specPtr d)` after (`rd`
  everywhere but at `d`, as `donateB`) and the frame `MFrA`. The `test_reschedule` of FL4 (`f` current, or the switch
  target) is matched case by case (`reschedule_required_refinesA`).

No named premise. Hypotheses: `hsc` / `hf` / `hd` (related objects), `hsc0`, `hfs` (`f` is bound to `sc`), `hds0`
(`d` has no SC: `reply_push`'s case selector), `hfd`; `hfon` (`f` on the current core), `hnqs` / `hnr` (`f` in no
queue: IPC's `NotQueued` of the blocked caller, `SchedOpsEA.notQueued`), `hst` (`StEqA`); `hstall` (case selector:
FL4's `remote_tcb_stall f` stalls nothing, A64 P1 `stall_none` for a local thread without a bound VCPU); `hmig` (`d`
on the SC's core: `migrate_tcb` is the no-op, as `donate_localA`); `hni` (the SC not idle, for
`ScInvA.tcbScNotIdle`).
-/
import Fl4ProofsA64.P3.ScRetA
import Fl4ProofsA64.P3.ScIdleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

/-- The spec state after `tcb_sched_context := none` at `T` alone (the SC keeps its `sc_tcb`). -/
def unbTStA (σ : State Unit) (T : ObjRef) (xt : Tcb) : State Unit :=
  updKSc σ T (.tcb { xt with tcbSchedContext := none })

theorem unbTStA_kheap (σ : State Unit) (T : ObjRef) (xt : Tcb) (p : ObjRef) :
    (unbTStA σ T xt).kheap p = if p = T then some (.tcb { xt with tcbSchedContext := none }) else σ.kheap p := by
  unfold unbTStA; rw [updKSc_kheap, Function.update_apply]

theorem setRqA_selfA (σ : State Unit) (p : Priority) : setRqA σ p (σ.readyQueues 0 p) = σ := by
  have h : (fun d' p' => if d' = 0 ∧ p' = p then σ.readyQueues 0 p else σ.readyQueues d' p') = σ.readyQueues := by
    funext d' p'
    by_cases e : d' = 0 ∧ p' = p
    · rw [if_pos e, e.1, e.2]
    · rw [if_neg e]
  unfold setRqA; rw [h]

/-- `tcb_release_remove` of a thread in no release queue (x86 `tcbReleaseRemove_not`). -/
theorem tcbReleaseRemove_notA {σ : State Unit} {t : ObjRef} (ht : t ∉ σ.releaseQueue) :
    tcbReleaseRemove (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bindSc]
  unfold Fl4Spec.NonDet.when
  rw [if_neg (fun h => ht (by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h1
    rw [e] at h2 ⊢; simp only [List.head?_cons, the_someA] at h2; rw [h2]; exact List.mem_cons_self))]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := State Unit) () σ = ({((), σ)}, False) from rfl), nd_pure_bindSc]
  unfold setReleaseQueue tcbSchedDequeue
  rw [List.filter_eq_self.2 fun a ha => by
    have : t ≠ a := fun e => ht (e ▸ ha)
    simpa using this]
  rfl

/-- `test_reschedule f` when `f` is current or the switch target (x86 `testReschedule_curN`). -/
theorem testReschedule_posA {σ : State Unit} {f : ObjRef}
    (h : f = σ.curThread ∨ σ.schedulerAction = .switchThread f) :
    testReschedule (Z := Unit) f σ = rescheduleRequired (Z := Unit) σ := by
  unfold testReschedule
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_pure_bindSc]
  unfold Fl4Spec.NonDet.when
  rw [if_pos]
  rcases h with h | h
  · exact Or.inl h
  · right; rw [h]; try exact rfl

/-- `test_reschedule f` when `f` is neither current nor the switch target: nothing. -/
theorem testReschedule_negA {σ : State Unit} {f : ObjRef} (h1 : f ≠ σ.curThread)
    (h2 : σ.schedulerAction ≠ .switchThread f) : testReschedule (Z := Unit) f σ = ({((), σ)}, False) := by
  unfold testReschedule
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_pure_bindSc]
  unfold Fl4Spec.NonDet.when
  rw [if_neg]
  · rfl
  rintro (h | h)
  · exact h1 h
  · rcases hsa : σ.schedulerAction with _ | p | _ <;> rw [hsa] at h h2
    all_goals first | exact (show False from h).elim | exact h2 (by rw [show f = p from h])

/-- **`sched_context_donate` of an SC bound to a thread in no queue** (module docstring; x86 `donate_curN_eq`). -/
theorem donate_fromSpecA {σ σR : State Unit} {p d f : ObjRef} {y : SchedContext} {n : Nat} {xf xd : Tcb}
    (hkp : σ.kheap p = some (.schedContext y n)) (hyf : y.scTcb = some f) (hkf : σ.kheap f = some (.tcb xf))
    (hdom : xf.tcbDomain = 0) (hnqs : ∀ q, f ∉ σ.readyQueues 0 q) (hnr : f ∉ σ.releaseQueue)
    (hR : testReschedule (Z := Unit) f (unbTStA σ f xf) = ({((), σR)}, False))
    (hkR : σR.kheap = (unbTStA σ f xf).kheap) (hkd : σ.kheap d = some (.tcb xd)) (hfd : f ≠ d) :
    schedContextDonate (Z := Unit) p d σ = ({((), donStA σR p d y n xd)}, False) := by
  have hpf : p ≠ f := fun e => by rw [e, hkf] at hkp; cases hkp
  have hpd : p ≠ d := fun e => by rw [e, hkd] at hkp; cases hkp
  have hg : getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(y.scTcb, σ)}, False) := by
    unfold getScObjRef; rw [nd_bind_oneSc (getSchedContext_eqA hkp)]; rfl
  have hQ : setRqA σ xf.tcbPriority (tcbSchedDequeue f (σ.readyQueues 0 xf.tcbPriority)) = σ := by
    have h1 : tcbSchedDequeue f (σ.readyQueues 0 xf.tcbPriority) = σ.readyQueues 0 xf.tcbPriority := by
      unfold tcbSchedDequeue
      exact List.filter_eq_self.2 fun a ha => by
        have : f ≠ a := fun e => hnqs _ (e ▸ ha)
        simpa using this
    rw [h1, setRqA_selfA]
  have hkp1 : σR.kheap p = some (.schedContext y n) := by rw [hkR, unbTStA_kheap, if_neg hpf]; exact hkp
  have hkd1 : (updKSc σR p (.schedContext { y with scTcb := some d } n)).kheap d = some (.tcb xd) := by
    rw [updKSc_kheap, Function.update_of_ne (Ne.symm hpd), hkR, unbTStA_kheap, if_neg (Ne.symm hfd)]; exact hkd
  unfold schedContextDonate
  rw [nd_bind_oneSc hg, hyf]
  unfold Fl4Spec.NonDet.when
  rw [if_pos (by simp)]
  have hin : (do
      let fromTptr ← Fl4Spec.NonDet.assertOpt (some f)
      tcbSchedAction tcbSchedDequeue fromTptr
      tcbReleaseRemove fromTptr
      setTcbObjRef tcbSchedContextUpdate fromTptr none
      testReschedule fromTptr : SMonad Unit Unit) σ = ({((), σR)}, False) := by
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some f) σ = ({(f, σ)}, False) from rfl)]
    rw [nd_bind_oneSc (tcbSchedAction_eqA hkf hdom _), hQ]
    rw [nd_bind_oneSc (tcbReleaseRemove_notA hnr)]
    show (threadSet _ f >>= _) σ = _
    rw [nd_bind_oneSc (threadSet_eqSc _ hkf)]
    exact hR
  rw [nd_bind_oneSc hin]
  show (updateSchedContext p _ >>= _) σR = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hkp1 _)]
  rw [show scTcbUpdate (fun _ => some d) y = { y with scTcb := some d } from rfl]
  show threadSet _ d _ = _
  rw [threadSet_eqSc _ hkd1]
  rfl

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The TCB half of the unbinding** (module docstring; x86 `SchedRel.set_tcb_sc` with `v = 0`). -/
theorem SchedSRA.unbindTA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hsc0 : sc ≠ 0#u64) (hts : L.mem s (scA t) = sc) (hnr : specPtr t ∉ σ.releaseQueue) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    WritesIn st s (L.wr s (scA t) 0#u64) (fun b => b = scA t) ∧
    SchedSRA st Z m κ (L.wr s (scA t) 0#u64) (unbTStA σ (specPtr t) xt) := by
  set σ2 := unbTStA σ (specPtr t) xt with hσ2
  have hk2 : ∀ p, p ≠ specPtr t → σ2.kheap p = σ.kheap p := fun p h => by
    rw [hσ2, unbTStA_kheap, if_neg h]
  have hk2T : σ2.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := none }) := by
    rw [hσ2, unbTStA_kheap, if_pos rfl]
  -- the SC of a binding is not `t`
  have hpT : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p → p ≠ specPtr t := by
    intro u x p hu hp e
    obtain ⟨y, n, hy, -⟩ := H.inv.back u x p hu hp
    rw [e, hkt] at hy; cases hy
  have hTk : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ2.kheap u = some (.tcb x') ∧
      x'.tcbState = x.tcbState ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
    intro u x hu
    by_cases e1 : u = specPtr t
    · rw [e1, hkt] at hu; cases hu; rw [e1]; exact ⟨_, hk2T, rfl, rfl, rfl⟩
    · exact ⟨x, by rw [hk2 u e1]; exact hu, rfl, rfl, rfl⟩
  have hB : ∀ q o, σ2.kheap q = some o → (∀ x, o ≠ .tcb x) → σ.kheap q = some o := by
    intro q o hq ho
    by_cases e1 : q = specPtr t
    · rw [e1, hk2T] at hq; cases hq; exact absurd rfl (ho _)
    · rwa [hk2 q e1] at hq
  have hinv : ScInvA m σ2 := by
    have hR := H.inv.relKeep (σ' := σ2) rfl
      (fun u hu x hx => ⟨x, by rw [hk2 u (fun e => hnr (e ▸ hu))]; exact hx, rfl⟩)
      (fun u _ x p hx hp => hk2 p (hpT u x p hx hp))
    refine ⟨fun p y n hy => H.inv.refills p y n (hB _ _ hy (fun _ h => by cases h)),
      fun p y n hy => H.inv.rr p y n (hB _ _ hy (fun _ h => by cases h)),
      fun q z hz => H.inv.ntfnIdle q z (hB _ _ hz (fun _ h => by cases h)),
      fun q z hz => H.inv.ntfnIdleOf q z (hB _ _ hz (fun _ h => by cases h)), hR.1, hR.2,
      fun u x p hx hp => ?_, fun u x p hx hp hi => ?_⟩
    · by_cases e1 : u = specPtr t
      · rw [e1, hk2T] at hx; cases hx; cases hp
      · rw [hk2 u e1] at hx
        obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x p hx hp
        exact ⟨y, n, by rw [hk2 p (hpT u x p hx hp)]; exact hy, hyu⟩
    · by_cases e1 : u = specPtr t
      · rw [e1, hk2T] at hx; cases hx; cases hp
      · rw [hk2 u e1] at hx
        exact H.inv.tcbScNotIdle u x p hx hp hi
  -- the FL4 write
  have hT := H.core.tcbs t ht
  have hTf := hT.fits
  have hTa := hT.align
  have hv2 : (scA t).val = t.val + 3464 := by
    show (wa t 3464#u64).val = _
    rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
    omega
  have hA2 : Aligned (scA t) := by unfold Aligned; rw [hv2]; omega
  set s' := L.wr s (scA t) 0#u64 with hs'
  have hw : WritesIn st s s' (fun b => b = scA t) := writesIn_wr hA2
  have hw2 : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t) := hw.mono fun _ h => Or.inr h
  obtain ⟨-, -, tK, -⟩ := H.donW hsc ht hw2
  have hkc : ∀ c ∈ Z.C, σ2.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨y, k, hy, -⟩ := H.scr.sc c hc
    exact hk2 _ (fun e => by rw [e, hkt] at hy; cases hy)
  have hS2 : ScStateRelA st Z.C m s' σ2 :=
    H.scr.frame (fun a ha hfa => hw.mem_eq ha (fun e => by
      have := H.scp.th_out hfa ((H.thT t).2 ht)
      simp only [ObjKindA.size] at this
      rw [e, hv2] at this; omega)) hkc
  have hP2 : ScPlacedA Z.th (L.ksb s) Z.C m σ2 := H.scp.of_kheap hkc
  have hst0 : L.mem s' (scA t) = 0#u64 := by rw [hs', L.mem_wr _ _ _ _ hA2 hA2, if_pos rfl]
  have N2 := H.rebuild2 (σ2 := σ2) hsc ht hw2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hS2 hP2 hTk
    (fun u hu => by
      by_cases e : u = t
      · subst e; refine ⟨_, hk2T, ?_⟩; rw [hst0]; simp [optScA]
      · have hne : specPtr u ≠ specPtr t := fun h => e (specPtr_inj h)
        obtain ⟨x, h1, h3⟩ := H.sch.tcb u hu
        refine ⟨x, by rw [hk2 _ hne]; exact h1, ?_⟩
        rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp) (fun h => absurd h e)]
        exact h3)
    (fun u hu h => by
      by_cases e : u = t
      · subst e; rw [hst0] at h; exact absurd rfl h
      · rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp)
          (fun h => absurd h e)] at h ⊢
        exact H.rest.scMem u hu h)
    hinv
  refine ⟨hw, N2, fun u x hx hc => ?_⟩
  intro x' scp y k h1 h2 h3 h4 h5
  by_cases e1 : u = specPtr t
  · rw [e1, hk2T] at h1; cases h1; cases h2
  rw [hk2 u e1] at hx h1
  rw [hk2 scp (hpT u x' scp h1 h2)] at h3
  exact H.rd u x hx hc x' scp y k h1 h2 h3 h4 h5

/-- The TCB half of the unbinding as the frame `MFrA`. -/
theorem SchedSRN.unbT_mfr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (_H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (fun b => b = scA t)) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) : MFrA (st := st) Z m s s' σ (unbTStA σ (specPtr t) xt) := by
  refine ⟨hw.mono fun _ e => Or.inr (Or.inr ⟨t, ht, Or.inl e⟩), ⟨fun p o hp h3 h4 => ?_, fun p x hp => ?_⟩,
    fun p y n hp => ?_⟩
  · rw [unbTStA_kheap, if_neg (fun e => by subst e; rw [hkt] at hp; cases hp; exact h4 xt rfl)]; exact hp
  · by_cases e : p = specPtr t
    · subst e; rw [hkt] at hp; cases hp
      exact ⟨_, by rw [unbTStA_kheap, if_pos rfl], none, rfl⟩
    · exact ⟨x, by rw [unbTStA_kheap, if_neg e]; exact hp, x.tcbSchedContext, rfl⟩
  · rw [unbTStA_kheap] at hp
    by_cases e : p = specPtr t
    · rw [if_pos e] at hp; cases hp
    · rw [if_neg e] at hp; exact ⟨y, hp⟩

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`schedcontext::donate` of a bound SC refines `sched_context_donate`** (module docstring). -/
theorem sc_donate_fromA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc f d : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hf : f ∈ Z.T) (hfs : L.mem s (scA f) = sc)
    (hd : d ∈ Z.T) (hds0 : L.mem s (scA d) = 0#u64) (hfd : f ≠ d) (hfon : L.mem s (affA f) = L.cpu s)
    (hnqs : ∀ d p, specPtr f ∉ σ.readyQueues d p) (hnr : specPtr f ∉ σ.releaseQueue)
    (hstall : smp.remote_tcb_stall st ar s a f = ok (s, a))
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hni : NotIdleScA m (scNameA m sc)) :
    schedcontext.donate st ar s a sc d ⦃ r => r.2 = a ∧ ∃ σ' Q',
      Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) ∧
      SchedSRB st { Z with Q := Q' } m κ r.1 σ' (specPtr d) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hsc
  obtain ⟨xf, hkf, hxf⟩ := H.sch.tcb f hf
  obtain ⟨xd, hkd, hxd⟩ := H.sch.tcb d hd
  have hTf := H.core.tcbs f hf
  have hf0 : f ≠ 0#u64 := fun e => hTf.ne0 (by rw [e]; rfl)
  have hf1 : f ≠ 1#u64 := fun e => by have := hTf.align; rw [e] at this; simp at this
  have hfd' : specPtr f ≠ specPtr d := fun e => hfd (specPtr_inj e)
  have hxfs : xf.tcbSchedContext = some (scNameA m sc) := by
    rw [hxf, hfs]; unfold optScA; rw [if_neg hsc0]; rfl
  have hyf : xs.scTcb = some (specPtr f) := by
    obtain ⟨y, n, hy, hyu⟩ := H.inv.back _ xf _ hkf hxfs
    rw [hks] at hy; cases hy; exact hyu
  have hwf : L.mem s (scTcbA sc) = f := by
    have h := hx.tcb
    rw [hyf, ← scTcbA_eqSc] at h
    by_cases e : L.mem s (scTcbA sc) = 0#u64
    · rw [e, optRefS_zero] at h; cases h
    · rw [optRefS_ne e] at h; exact (specPtr_inj (Option.some.inj h)).symm
  have hdom : xf.tcbDomain = 0 := by
    obtain ⟨x, h1, h2, -⟩ := H.rest.prio f hf; rw [hkf] at h1; cases h1; exact h2
  have hq0 := H.toSchedSRN.qBit0 hf hfon hnqs
  have hr0 : (L.mem s (inqA f) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra h
    have hm := (H.core.released f hf).1 h
    rw [hfon] at hm
    exact hnr (by rw [H.rest.rel]; exact List.mem_map_of_mem hm)
  -- the unbinding of `f`
  set s1 := L.wr s (scA f) 0#u64 with hs1
  set σ1 := unbTStA σ (specPtr f) xf with hσ1
  obtain ⟨hwU, H1⟩ := H.unbindTA hsc hf hsc0 hfs hnr hkf
  have F1 : MFrA (st := st) Z m s s1 σ σ1 := H.toSchedSRN.unbT_mfr hf hwU hkf
  have hst1 : StEqA Z.T (L.mem s1) σ1 := by
    obtain ⟨-, -, tK, -⟩ := H.donW hsc hf (hwU.mono fun _ h => Or.inr h)
    refine hst.keep (fun u hu => by rw [stA_eq, tK u hu 3328#u64 (by simp) (by simp) (fun _ => by simp)])
      (fun u x hx => ?_)
    rw [hσ1, unbTStA_kheap] at hx
    by_cases e : u = specPtr f
    · rw [if_pos e] at hx; cases hx; exact ⟨xf, by rw [e]; exact hkf, rfl⟩
    · rw [if_neg e] at hx; exact ⟨x, hx, rfl⟩
  -- the end of the `from` branch
  have fin : ∀ (s6 : S) (σR : Fl4SpecA64.State Unit) (Q1 : U64 → U64 → List U64),
      SchedSRA st { Z with Q := Q1 } m κ s6 σR →
      Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) → σR.kheap = σ1.kheap →
      MFrA (st := st) Z m s1 s6 σ1 σR →
      (do
        let s2 ← obj.Sc.set_tcb st sc s6 d
        let s3 ← obj.Tcb.set_sc st d s2 sc
        let i1 ← obj.Sc.cpu st sc s3
        smp.migrate_tcb st ar s3 a d i1) ⦃ r => r.2 = a ∧ ∃ σ' Q',
          Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) ∧
          SchedSRB st { Z with Q := Q' } m κ r.1 σ' (specPtr d) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
    intro s6 σR Q1 H6 hR hkR F6
    have hNf : scNameA m sc ≠ specPtr f := fun e => by rw [e, hkf] at hks; cases hks
    have hks6 : σR.kheap (scNameA m sc) = some (.schedContext xs ns) := by
      rw [hkR, hσ1, unbTStA_kheap, if_neg hNf]; exact hks
    have hkd6 : σR.kheap (specPtr d) = some (.tcb xd) := by
      rw [hkR, hσ1, unbTStA_kheap, if_neg (Ne.symm hfd')]; exact hkd
    have hds6 : L.mem s6 (scA d) = 0#u64 := by
      obtain ⟨x6, h6, e6⟩ := H6.sch.tcb d hd
      rw [hkd6] at h6; cases h6
      rw [hds0] at hxd
      by_contra hne
      rw [hxd] at e6; unfold optScA at e6; rw [if_neg hne] at e6; simp at e6
    have hfree : ∀ u x, σR.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some (scNameA m sc) := by
      intro u x hu hp
      rw [hkR, hσ1, unbTStA_kheap] at hu
      by_cases e : u = specPtr f
      · rw [if_pos e] at hu; cases hu; cases hp
      · rw [if_neg e] at hu
        obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x _ hu hp
        rw [hks] at hy; cases hy; rw [hyf] at hyu; cases hyu; exact e rfl
    have N7 := H6.donateG hsc hd hsc0 hfree hds6 hni hks6 hkd6
    obtain ⟨hA1, hA2, -⟩ := H6.toSchedSRN.donAddr hsc hd
    have hw7 : WritesIn st s6 (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) (fun b => b = scTcbA sc ∨ b = scA d) :=
      (writesIn_wr hA1).trans (writesIn_wr hA2)
    have hNd : scNameA m sc ≠ specPtr d := fun e => by rw [e, hkd] at hks; cases hks
    have hK7 := SKeepA.two (ys := { xs with scTcb := some (specPtr d) }) (o := some (scNameA m sc))
      (fun p => donStA_kheap hNd p) hks6 hkd6
    have F7 : MFrA (st := st) { Z with Q := Q1 } m s6 (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) σR
        (donStA σR (scNameA m sc) (specPtr d) xs ns xd) :=
      ⟨hw7.mono fun _ hb => H6.toSchedSRN.mwr_two hsc hd hb, hK7.1, hK7.2⟩
    refine WP.spec_bind (set_tcb_specSc s6 sc d) ?_
    rintro s2 rfl
    refine WP.spec_bind (set_sc_specSc _ d sc) ?_
    rintro s3 rfl
    refine WP.spec_bind (obj.Sc.cpu.spec _ sc) ?_
    rintro cpu rfl
    have hmig3 : L.mem (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) (affA d) =
        L.mem (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) (scCoreA sc) := by
      have e1 := N7.sch.aff d hd
      have e2 := H.sch.aff d hd
      rw [e2] at e1; replace e1 := Option.some.inj e1
      rw [N7.scCore sc hsc, ← H.scCore sc hsc, ← hmig]
      exact (UScalar.eq_of_val_eq e1).symm
    unfold smp.migrate_tcb
    refine WP.spec_bind (obj.Tcb.affinity.spec _ d) ?_
    rintro i rfl
    rw [hmig3]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨by trivial, _, Q1, donate_fromSpecA hks hyf hkf hdom (fun q => hnqs 0 q) hnr hR hkR hkd hfd', N7, ?_⟩
    exact (F1.trans F6 rfl rfl).trans F7 rfl rfl
  -- the program
  unfold schedcontext.donate
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [hwf]
  refine WP.spec_bind (obj.Tcb.is_null.spec _) ?_
  rintro b rfl
  rw [decide_eq_false hf0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (Pₘ := fun r => r.2 = a ∧ ∃ σR Q1, SchedSRA st { Z with Q := Q1 } m κ r.1 σR ∧
      Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
      MFrA (st := st) Z m s1 r.1 σ1 σR) ?_ ?_
  · refine WP.spec_bind (Pₘ := fun r => r = (s, a)) (by rw [hstall]; exact (WP.spec_ok _).2 rfl) ?_
    rintro ⟨s2, a2⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst s2 a2
    refine WP.spec_bind (sched.dequeue.noop s f hq0) ?_
    rintro s3 e3
    subst s3
    refine WP.spec_bind (sched.release_remove.noop s f hr0) ?_
    rintro s4 e4
    subst s4
    refine WP.spec_bind (set_sc_specSc s f 0#u64) ?_
    rintro s5 rfl
    refine WP.spec_bind (sched.cur_thread.spec _) ?_
    rintro ct rfl
    refine WP.spec_bind (Pₘ := fun b1 => b1 = decide (f = L.curW s1))
      (by unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; exact (WP.spec_ok _).2 rfl) ?_
    rintro b1 rfl
    have hct : σ1.curThread = specPtr (L.curW s1) := H1.sch.curThread
    have resch : ∀ (_hpos : specPtr f = σ1.curThread ∨ σ1.schedulerAction = .switchThread (specPtr f)),
        sched.reschedule_required st s1 ⦃ s6 => ∃ σR Q1, SchedSRA st { Z with Q := Q1 } m κ s6 σR ∧
            Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
            MFrA (st := st) Z m s1 s6 σ1 σR ⦄ := fun hpos =>
      WP.spec_mono (reschedule_required_refinesA H1 hst1) fun _ ⟨σR, Q1, h1, hk1, _, hw1, H6⟩ =>
        ⟨σR, Q1, H6, (testReschedule_posA hpos).trans h1, hk1, MFrA.of_sw hk1 hw1⟩
    by_cases ec : f = L.curW s1
    · rw [decide_eq_true ec]
      simp only [↓reduceIte]
      exact WP.spec_bind (resch (Or.inl (by rw [hct, ← ec]))) fun _ h => (WP.spec_ok _).2 ⟨rfl, h⟩
    · rw [decide_eq_false ec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (Pₘ := fun t1 => ∃ σR Q1, SchedSRA st { Z with Q := Q1 } m κ t1 σR ∧
          Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
          MFrA (st := st) Z m s1 t1 σ1 σR) ?_ fun _ h => (WP.spec_ok _).2 ⟨rfl, h⟩
      refine WP.spec_bind (sched.action.spec _) ?_
      rintro i1 rfl
      by_cases ea : f = L.actionW s1
      · rw [if_pos ea]
        refine resch (Or.inr ?_)
        rw [H1.sch.act, ← ea]; unfold actOfA; rw [if_neg hf0, if_neg hf1]
      · rw [if_neg ea]
        exact (WP.spec_ok _).2 ⟨σ1, Z.Q, H1, testReschedule_negA (fun e => ec (specPtr_inj (e.trans hct)))
          (fun e => ea (specPtr_inj (actOfA_switchA (H1.sch.act.symm.trans e)).2.2)), rfl, MFrA.refl Z m s1 σ1⟩
  · rintro ⟨s6, a6⟩ ⟨ea6, σR, Q1, H6, hR, hkR, F6⟩
    obtain rfl : a6 = a := ea6
    exact fin s6 σR Q1 H6 hR hkR F6

end

end

end Fl4ProofsA64.P3.Sched
