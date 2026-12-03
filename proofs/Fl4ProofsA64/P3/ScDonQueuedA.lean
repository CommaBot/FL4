/-
P3 (AArch64, delete hooks W3 Reply (a)): **`sched_context_donate` of an SC bound to a holder that may be queued**.
FL4's `donate` dequeues and release-removes the holder first; `P3/ScDonFromA`'s `sc_donate_fromA` assumes it is in no
queue. Here the two removals are run through `dequeue_refines_localA` / `release_remove_refines_localA`.

* **`donate_fromQSpecA`**: the spec side at the removals' outcomes.
* `SchedSRN.rebuild2N` (`rebuild2` from `SchedSRN`), **`SchedSRB.unbindTB`** (`unbindTA` when the release removal has
  left `rd` open at the holder: unbound, it needs none).
* **`sc_donate_fromQA`**.

No named premise (hypotheses as `sc_donate_fromA`'s, without `hnqs` / `hnr`). New module.
-/
import Fl4ProofsA64.P3.ScDonFromA
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScRelRmA
import Fl4ProofsA64.P3.CnodeCapsA
import Fl4ProofsA64.P3.ScConsumeMsgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4SpecA64

/-- **`sched_context_donate` of an SC bound to `f`, queued or not**: the removals take `σ` to `releaseRemoveStA σq f`,
then as `donate_fromSpecA`. -/
theorem donate_fromQSpecA {σ σq σR : State Unit} {p d f : ObjRef} {y : SchedContext} {n : Nat} {xf xd : Tcb}
    (hkp : σ.kheap p = some (.schedContext y n)) (hyf : y.scTcb = some f) (hkf : σ.kheap f = some (.tcb xf))
    (hdom : xf.tcbDomain = 0)
    (hdq : tcbSchedAction (Z := Unit) tcbSchedDequeue f σ = ({((), σq)}, False)) (hkq : σq.kheap = σ.kheap)
    (hnr : f ∉ (releaseRemoveStA σq f).releaseQueue)
    (hR : testReschedule (Z := Unit) f (unbTStA (releaseRemoveStA σq f) f xf) = ({((), σR)}, False))
    (hkR : σR.kheap = (unbTStA (releaseRemoveStA σq f) f xf).kheap) (hkd : σ.kheap d = some (.tcb xd))
    (hfd : f ≠ d) :
    schedContextDonate (Z := Unit) p d σ = ({((), donStA σR p d y n xd)}, False) := by
  have hkr : (releaseRemoveStA σq f).kheap = σ.kheap := hkq
  generalize hσr : releaseRemoveStA σq f = σr at hnr hR hkR hkr
  have hpf : p ≠ f := fun e => by rw [e, hkf] at hkp; cases hkp
  have hpd : p ≠ d := fun e => by rw [e, hkd] at hkp; cases hkp
  have hg : getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(y.scTcb, σ)}, False) := by
    unfold getScObjRef; rw [nd_bind_oneSc (getSchedContext_eqA hkp)]; rfl
  have hkfr : σr.kheap f = some (.tcb xf) := by rw [hkr]; exact hkf
  have hkp1 : σR.kheap p = some (.schedContext y n) := by
    rw [hkR, unbTStA_kheap, if_neg hpf, hkr]; exact hkp
  have hkd1 : (updKSc σR p (.schedContext { y with scTcb := some d } n)).kheap d = some (.tcb xd) := by
    rw [updKSc_kheap, Function.update_of_ne (Ne.symm hpd), hkR, unbTStA_kheap, if_neg (Ne.symm hfd), hkr]
    exact hkd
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
    rw [nd_bind_oneSc hdq]
    rw [nd_bind_oneSc (show tcbReleaseRemove (Z := Unit) f σq = ({((), σr)}, False) by
      rw [← hσr]; exact tcbReleaseRemove_eqA σq f)]
    show (threadSet _ f >>= _) σr = _
    rw [nd_bind_oneSc (threadSet_eqSc _ hkfr)]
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

theorem SchedSRN.rebuild2N {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ2 : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t)) (hfix : SFixA σ σ2)
    (hact : σ2.schedulerAction = σ.schedulerAction) (hrq : σ2.readyQueues = σ.readyQueues)
    (hrel : σ2.releaseQueue = σ.releaseQueue)
    (hS2 : ScStateRelA st Z.C m s' σ2) (hP2 : ScPlacedA Z.th (L.ksb s) Z.C m σ2)
    (hTk : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ2.kheap u = some (.tcb x') ∧
      x'.tcbState = x.tcbState ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ u ∈ Z.T, ∃ x, σ2.kheap (specPtr u) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA u)))
    (hscMem : ∀ u ∈ Z.T, L.mem s' (scA u) ≠ 0#u64 → L.mem s' (scA u) ∈ Z.C) (hinv : ScInvA m σ2) :
    SchedSRN st Z m κ s' σ2 := by
  obtain ⟨nK, gK, tK, sK⟩ := H.donW hsc ht hw
  obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hsc
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hcc : ∀ c ∈ Z.C, (scCoreA c).val ≠ (scTcbA sc).val := by
    intro c hc e
    have e' : scCoreA c = scTcbA sc := UScalar.eq_of_val_eq e
    obtain ⟨y, k, hy, hyr⟩ := H.scr.sc c hc
    have h16 := hyr.hdr (K := 16#u64) (by simp) (by simp)
    have hcE : scCoreA c = scWA c 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    by_cases ec : c = sc
    · rw [ec] at e'
      obtain ⟨-, -, hfit⟩ := hx.bounds
      have v1 := scWA_val (sc := sc) (K := 16#u64) (by simp; omega)
      have v2 := scWA_val (sc := sc) (K := 24#u64) (by simp; omega)
      have := congrArg UScalar.val e'
      rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl, scTcbA_eqSc, v1, v2] at this
      simp at this
    · refine H.scp.disj c hc sc hsc ec y k xs ns hy hks (scCoreA c) (by rw [hcE]; exact hyr.in_obj h16.2) ?_
      rw [e', scTcbA_eqSc]; exact hx.in_obj h24.2
  exact H.rebuildG (Q' := Z.Q) (R' := Z.R) (s' := s') (σ' := σ2) hw.1 hw.2.1
    (fun c hc o h1 h2 _ _ => nK c hc o (by omega) h2)
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun y hy K hK => tK y hy K (by rcases hK with rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl <;> simp) (fun _ => by rcases hK with rfl | rfl | rfl <;> simp))
    hS2 hP2
    (fun u hu x hx => by obtain ⟨x', h1, -, h2, h3⟩ := hTk _ x hx; exact ⟨x', h1, h2, h3⟩)
    htcbSc hscMem
    ⟨hfix.curThread, hfix.curSc, hfix.idleThread, hfix.curTime, hfix.consumedTime, rfl, hfix.curDomain,
      hfix.domainTime⟩
    (by
      rw [hfix.reprogramTimer, nK _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM])]
      exact H.rest.repr)
    (by
      rw [hact, nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    (fun u h => H.actOn u (by rw [← hact]; exact h)) hinv
    (H.core.agree hw.1
      (fun u hu => ⟨tK u hu 3480#u64 (by simp) (by simp) (fun _ => by simp),
        tK u hu 3488#u64 (by simp) (by simp) (fun _ => by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun u hu => tK u hu 3592#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3520#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3448#u64 (by simp) (by simp) (fun _ => by simp)))
    (by rw [hrq]; exact H.rest.rq) (by rw [hrq]; exact H.rest.rqDom) (by rw [hrel]; exact H.rest.rel)
    ⟨fun d p u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.1 d p u (by rw [← hrq]; exact hu)
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩,
      fun u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.2 u (by rw [← hrel]; exact hu)
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩⟩
    (fun c hc => sK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2 (hcc c hc))

/-- `unbindTA` from `SchedSRB` at the unbound thread (module docstring). -/
theorem SchedSRB.unbindTB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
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
  obtain ⟨-, -, tK, -⟩ := H.toSchedSRN.donW hsc ht hw2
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
  have N2 := H.toSchedSRN.rebuild2N (σ2 := σ2) hsc ht hw2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hS2 hP2 hTk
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
  exact H.rdEx u x e1 hx hc x' scp y k h1 h2 h3 h4 h5

/-- The state words are kept by a scheduler frame. -/
theorem donQStEqA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ) (F : MFrA (st := st) Z m s s' σ σ') :
    StEqA Z.T (L.mem s') σ' := by
  intro u hu y hy
  obtain ⟨x, hx, -⟩ := H.sch.tcb u hu
  obtain ⟨x', hx', o, he⟩ := F.keep.tcb _ _ hx
  rw [hy] at hx'
  cases hx'
  have hT := H.core.tcbs u hu
  have hK := tcbLowOffA (K := 3328#u64) H.toSchedSRN hu (by simp)
  simp only [← stA_eq] at hK
  have hal : Aligned (stA u) := by rw [stA_eq]; exact field_aligned hT (by simp) (by simp)
  have hoff : ¬ MWrA (st := st) Z m σ s (stA u) := by
    refine not_mwrA (fun h => hK.2 (Or.inr (Or.inr (Or.inr (Or.inr h))))) ?_ hK.1
    intro v hv
    have ht := H.core.tcbs v hv
    rw [stA_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact field_ne hT ht (K2 := 3464#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3480#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3488#u64) (by simp) (by simp) (fun _ => by simp)
    · exact field_ne hT ht (K2 := 3592#u64) (by simp) (by simp) (fun _ => by simp)
  rw [F.wr.mem_eq hal hoff, he]
  exact hs u hu x hx

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`schedcontext::donate` of a bound SC, the holder queued or not** (module docstring). -/
theorem sc_donate_fromQA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc f d : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hf : f ∈ Z.T) (hfs : L.mem s (scA f) = sc)
    (hd : d ∈ Z.T) (hds0 : L.mem s (scA d) = 0#u64) (hfd : f ≠ d) (hfon : L.mem s (affA f) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a f = ok (s, a))
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hni : NotIdleScA m (scNameA m sc)) :
    schedcontext.donate st ar s a sc d ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
      Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) ∧
      SchedSRB st { Z with Q := Q', R := R' } m κ r.1 σ' (specPtr d) ∧ MFrA (st := st) Z m s r.1 σ σ' ∧
        (∀ q y k, σ.kheap q = some (Fl4SpecA64.KernelObject.schedContext y k) → ∃ y', σ'.kheap q = some (Fl4SpecA64.KernelObject.schedContext y' k) ∧ y'.scReplies = y.scReplies) ⦄ := by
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
  -- the dequeue and release removal of `f`
  have hdeq := dequeue_refines_localA (st := st) H hf hfon
  obtain ⟨sq, hsq, σq, hdq, hkq, hrq, hscq, Hq, W1⟩ := spec_existsA hdeq
  set Zq : XSetsA := { Z with Q := deqQA (st := st) s f Z.Q } with hZq
  have honq : L.mem sq (affA f) = L.cpu sq := by
    rw [W1.wr.2.1, ← hfon]
    exact UScalar.eq_of_val_eq (Option.some.inj ((Hq.sch.aff f hf).symm.trans (H.sch.aff f hf)))
  obtain ⟨sr, hsr, R', hscr, Hr, W2⟩ := spec_existsA (release_remove_refines_localA (st := st) Hq hf honq)
  set Zr : XSetsA := { Zq with R := R' } with hZr
  set σr := releaseRemoveStA σq (specPtr f) with hσr
  have hkr : σr.kheap = σ.kheap := by rw [hσr]; exact hkq
  have hfsr : L.mem sr (scA f) = sc := by rw [hscr f hf, hscq f hf]; exact hfs
  have hnr : specPtr f ∉ σr.releaseQueue := releaseRemoveStA_notMem σq _
  have hkfr : σr.kheap (specPtr f) = some (.tcb xf) := by rw [hkr]; exact hkf
  have Wr : MFrA (st := st) Z m s sr σ σr := W1.trans W2 rfl rfl
  have hstr : StEqA Z.T (L.mem sr) σr := donQStEqA H hst Wr
  -- the unbinding of `f`
  set s1 := L.wr sr (scA f) 0#u64 with hs1
  set σ1 := unbTStA σr (specPtr f) xf with hσ1
  obtain ⟨hwU, H1⟩ := Hr.unbindTB hsc hf hsc0 hfsr hnr hkfr
  have F1 : MFrA (st := st) Zr m sr s1 σr σ1 := Hr.toSchedSRN.unbT_mfr hf hwU hkfr
  have hst1 : StEqA Z.T (L.mem s1) σ1 := by
    obtain ⟨-, -, tK, -⟩ := Hr.toSchedSRN.donW hsc hf (hwU.mono fun _ h => Or.inr h)
    refine hstr.keep (fun u hu => by rw [stA_eq, tK u hu 3328#u64 (by simp) (by simp) (fun _ => by simp)])
      (fun u x hx => ?_)
    rw [hσ1, unbTStA_kheap] at hx
    by_cases e : u = specPtr f
    · rw [if_pos e] at hx; cases hx; exact ⟨xf, by rw [e]; exact hkfr, rfl⟩
    · rw [if_neg e] at hx; exact ⟨x, hx, rfl⟩
  -- the end of the `from` branch
  have fin : ∀ (s6 : S) (σR : Fl4SpecA64.State Unit) (Q1 : U64 → U64 → List U64),
      SchedSRA st { Zr with Q := Q1 } m κ s6 σR →
      Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) → σR.kheap = σ1.kheap →
      MFrA (st := st) Zr m s1 s6 σ1 σR →
      (do
        let s2 ← obj.Sc.set_tcb st sc s6 d
        let s3 ← obj.Tcb.set_sc st d s2 sc
        let i1 ← obj.Sc.cpu st sc s3
        smp.migrate_tcb st ar s3 a d i1) ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
          Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) ∧
          SchedSRB st { Z with Q := Q', R := R' } m κ r.1 σ' (specPtr d) ∧ MFrA (st := st) Z m s r.1 σ σ' ∧
        (∀ q y k, σ.kheap q = some (Fl4SpecA64.KernelObject.schedContext y k) → ∃ y', σ'.kheap q = some (Fl4SpecA64.KernelObject.schedContext y' k) ∧ y'.scReplies = y.scReplies) ⦄ := by
    intro s6 σR Q1 H6 hR hkR F6
    have hNf : scNameA m sc ≠ specPtr f := fun e => by rw [e, hkf] at hks; cases hks
    have hks6 : σR.kheap (scNameA m sc) = some (.schedContext xs ns) := by
      rw [hkR, hσ1, unbTStA_kheap, if_neg hNf, hkr]; exact hks
    have hkd6 : σR.kheap (specPtr d) = some (.tcb xd) := by
      rw [hkR, hσ1, unbTStA_kheap, if_neg (Ne.symm hfd'), hkr]; exact hkd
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
      · rw [if_neg e, hkr] at hu
        obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x _ hu hp
        rw [hks] at hy; cases hy; rw [hyf] at hyu; cases hyu; exact e rfl
    have N7 := H6.donateG hsc hd hsc0 hfree hds6 hni hks6 hkd6
    obtain ⟨hA1, hA2, -⟩ := H6.toSchedSRN.donAddr hsc hd
    have hw7 : WritesIn st s6 (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) (fun b => b = scTcbA sc ∨ b = scA d) :=
      (writesIn_wr hA1).trans (writesIn_wr hA2)
    have hNd : scNameA m sc ≠ specPtr d := fun e => by rw [e, hkd] at hks; cases hks
    have hK7 := SKeepA.two (ys := { xs with scTcb := some (specPtr d) }) (o := some (scNameA m sc))
      (fun p => donStA_kheap hNd p) hks6 hkd6
    have F7 : MFrA (st := st) { Zr with Q := Q1 } m s6 (L.wr (L.wr s6 (scTcbA sc) d) (scA d) sc) σR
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
    have hnqr : ∀ q, specPtr f ∉ σr.readyQueues 0 q := fun q => by
      have := H.toSchedSRN.ready_after_dequeueA hf Hq.toSchedSRN 0 q
      rw [hσr]; exact this
    refine ⟨by trivial, _, Q1, R', donate_fromQSpecA hks hyf hkf hdom (by rw [hdq]) hkq hnr hR hkR hkd hfd', N7, ?_, ?_⟩
    · exact ((Wr.trans F1 rfl rfl).trans F6 rfl rfl).trans F7 rfl rfl
    intro q y k hq
    have qd : q ≠ specPtr d := fun e => by rw [e, hkd] at hq; cases hq
    have qf : q ≠ specPtr f := fun e => by rw [e, hkf] at hq; cases hq
    rw [donStA_kheap hNd q, if_neg qd]
    by_cases e : q = scNameA m sc
    · rw [if_pos e]
      rw [e, hks] at hq
      cases hq
      exact ⟨_, rfl, rfl⟩
    · rw [if_neg e, hkR, hσ1, unbTStA_kheap, if_neg qf, hkr]
      exact ⟨y, hq, rfl⟩
  -- the program
  unfold schedcontext.donate
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [hwf]
  refine WP.spec_bind (obj.Tcb.is_null.spec _) ?_
  rintro b rfl
  rw [decide_eq_false hf0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (Pₘ := fun r => r.2 = a ∧ ∃ σR Q1, SchedSRA st { Zr with Q := Q1 } m κ r.1 σR ∧
      Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
      MFrA (st := st) Zr m s1 r.1 σ1 σR) ?_ ?_
  · refine WP.spec_bind (Pₘ := fun r => r = (s, a)) (by rw [hstall]; exact (WP.spec_ok _).2 rfl) ?_
    rintro ⟨s2, a2⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst s2 a2
    refine WP.spec_bind (Pₘ := fun x => x = sq) (by rw [hsq]; exact (WP.spec_ok _).2 rfl) ?_
    intro x hx
    subst x
    refine WP.spec_bind (Pₘ := fun x => x = sr) (by rw [hsr]; exact (WP.spec_ok _).2 rfl) ?_
    intro x hx
    subst x
    refine WP.spec_bind (set_sc_specSc sr f 0#u64) ?_
    rintro s5 rfl
    refine WP.spec_bind (sched.cur_thread.spec _) ?_
    rintro ct rfl
    refine WP.spec_bind (Pₘ := fun b1 => b1 = decide (f = L.curW s1))
      (by unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; exact (WP.spec_ok _).2 rfl) ?_
    rintro b1 rfl
    have hct : σ1.curThread = specPtr (L.curW s1) := H1.sch.curThread
    have resch : ∀ (_hpos : specPtr f = σ1.curThread ∨ σ1.schedulerAction = .switchThread (specPtr f)),
        sched.reschedule_required st s1 ⦃ s6 => ∃ σR Q1, SchedSRA st { Zr with Q := Q1 } m κ s6 σR ∧
            Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
            MFrA (st := st) Zr m s1 s6 σ1 σR ⦄ := fun hpos =>
      WP.spec_mono (reschedule_required_refinesA H1 hst1) fun _ ⟨σR, Q1, h1, hk1, _, hw1, H6⟩ =>
        ⟨σR, Q1, H6, (testReschedule_posA hpos).trans h1, hk1, MFrA.of_sw hk1 hw1⟩
    by_cases ec : f = L.curW s1
    · rw [decide_eq_true ec]
      simp only [↓reduceIte]
      exact WP.spec_bind (resch (Or.inl (by rw [hct, ← ec]))) fun _ h => (WP.spec_ok _).2 ⟨rfl, h⟩
    · rw [decide_eq_false ec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (Pₘ := fun t1 => ∃ σR Q1, SchedSRA st { Zr with Q := Q1 } m κ t1 σR ∧
          Fl4SpecA64.testReschedule (Z := Unit) (specPtr f) σ1 = ({((), σR)}, False) ∧ σR.kheap = σ1.kheap ∧
          MFrA (st := st) Zr m s1 t1 σ1 σR) ?_ fun _ h => (WP.spec_ok _).2 ⟨rfl, h⟩
      refine WP.spec_bind (sched.action.spec _) ?_
      rintro i1 rfl
      by_cases ea : f = L.actionW s1
      · rw [if_pos ea]
        refine resch (Or.inr ?_)
        rw [H1.sch.act, ← ea]; unfold actOfA; rw [if_neg hf0, if_neg hf1]
      · rw [if_neg ea]
        exact (WP.spec_ok _).2 ⟨σ1, Zr.Q, H1, testReschedule_negA (fun e => ec (specPtr_inj (e.trans hct)))
          (fun e => ea (specPtr_inj (actOfA_switchA (H1.sch.act.symm.trans e)).2.2)), rfl, MFrA.refl Zr m s1 σ1⟩
  · rintro ⟨s6, a6⟩ ⟨ea6, σR, Q1, H6, hR, hkR, F6⟩
    obtain rfl : a6 = a := ea6
    exact fin s6 σR Q1 H6 hR hkR F6

end

end

end Fl4ProofsA64.P3.Sched
