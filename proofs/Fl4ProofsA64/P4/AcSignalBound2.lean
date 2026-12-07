/-
P4 (DESIGN.md §9), S1b, AArch64: **the scheduling-context donation of a signal to a receive-blocked bound thread**
(`maybeDonateSc`, part (b)). Like S3a's `SendK.maybeDonate`, but for a thread `p` of another label: the context's side is the
rule `scNtfnDonate` (the subject notifies `n`, `n` has `schedBind` to the context), the thread's link is deferred.
The context's `schedBind` edge to `p` is `PolicyWf.donate` (`p` receives on `n`).
-/
import Fl4ProofsA64.P4.AcSignalBound1
import Fl4ProofsA64.P4.AcIpcSignal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- **Donation of a context nobody holds to the deferred thread `p`** by a signal on `n` (`scNtfnDonate`). -/
theorem SendK.donateWake (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {n sc : ObjRef} {s : SchedContext}
    {m : Nat} (hsc : σ.kheap sc = some (.schedContext s m)) (hfree : s.scTcb = none)
    (hnot : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hrecv : (aag.objAbs p, .receive, aag.objAbs n) ∈ aag.policy)
    (hlink : (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy)
    (hbp : (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap p = some (.tcb tp))
    {x : Unit × State Z} (h : x ∈ ((schedContextDonate sc p : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { tp with tcbSchedContext := some sc }) ∧
      (∀ q, q ≠ p → q ≠ sc → x.2.kheap q = σ.kheap q) ∧ ∃ s2, x.2.kheap sc = some (.schedContext s2 m) := by
  unfold schedContextDonate at h
  obtain ⟨⟨fo, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨s', n', hk', e⟩ := getScObjRef_mem h1
  have e1 : fo = s'.scTcb := (Prod.mk.inj e).1
  have e2 : s0 = σ := (Prod.mk.inj e).2
  rw [e2] at h2
  rw [hsc] at hk'
  cases hk'
  rw [hfree] at e1
  obtain ⟨⟨u, s1⟩, h3, h4⟩ := bind_mem h2
  have es1 : s1 = σ := by
    rcases when_memS h3 with ⟨c, _⟩ | ⟨_, h3⟩
    · exact absurd e1 c
    · exact (Prod.mk.inj h3).2
  rw [es1] at h4
  obtain ⟨⟨u5, s7⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨s3, n3, hk3, k7, e7⟩ := k.sc hm h5
    (fun _ _ _ t ht => by
      have : p = t := Option.some.inj ht
      exact Or.inr (this ▸ hbp))
    (fun _ _ _ r hr => Or.inl hr)
    (fun y m' hy => IntegrityAtomic.scNtfnDonate y m' (some p) n aag.subject rfl hnot hlink
      (by rw [hsc] at hy; cases hy; exact hfree) ⟨p, rfl, hrecv⟩)
  have hsp : p ≠ sc := by
    intro e'
    rw [e', hsc] at htp
    cases htp
  have htp7 : s7.kheap p = some (.tcb tp) := by
    rw [show s7 = _ from e7, updHeap_ne hsp]
    exact htp
  obtain ⟨tq, htq, k8, e8⟩ := k7.setSc hm h6 (fun c e => by cases e; exact hbp) (fun hq => absurd rfl hq)
  have htq' : s7.kheap p = some (.tcb tq) := htq
  rw [htp7] at htq'
  cases htq'
  have e7' : s7 = updHeap σ sc (.schedContext (scTcbUpdate (fun _ => some p) s3) n3) := e7
  have hsm := KernelObject.schedContext.inj (Option.some.inj (hk3.symm.trans hsc))
  refine ⟨k8, by rw [e8, updHeap_eq], fun q a b => ?_, ?_⟩
  · rw [e8, updHeap_ne a, e7', updHeap_ne b]
  · obtain ⟨rfl, rfl⟩ := hsm
    rw [e8, updHeap_ne (Ne.symm hsp), e7', updHeap_eq]
    exact ⟨_, rfl⟩

/-- **`maybeDonateSc p n`** to the deferred thread `p` that receives on `n` (the subject notifies `n`). -/
theorem SendK.maybeDonateWake (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {n : ObjRef}
    (hrecv : (aag.objAbs p, .receive, aag.objAbs n) ∈ aag.policy)
    (hnot : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap p = some (.tcb tp))
    {x : Unit × State Z} (h : x ∈ ((maybeDonateSc p n : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc, x.2.kheap p = some (.tcb { tp with tcbSchedContext := osc }) ∧
      (osc = tp.tcbSchedContext ∨ (tp.tcbSchedContext = none ∧ ∃ sc, osc = some sc ∧ (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy)) ∧
      ∃ sc0, (∀ q, q ≠ p → q ≠ sc0 → NE (σ.kheap q) (x.2.kheap q)) ∧
        KK (σ.kheap sc0) (x.2.kheap sc0) := by
  unfold maybeDonateSc at h
  obtain ⟨⟨scOpt, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t1, ht1, e1⟩ := getTcbObjRef_mem h1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  have eo1 : scOpt = t1.tcbSchedContext := (Prod.mk.inj e1).1
  rw [htp] at ht1
  cases ht1
  rw [es1] at h2
  have same : ∀ y : Unit × State Z, y = ((), σ) →
      SendK aag σ0 p B y.2 ∧ ∃ osc, y.2.kheap p = some (.tcb { tp with tcbSchedContext := osc }) ∧
        (osc = tp.tcbSchedContext ∨ (tp.tcbSchedContext = none ∧ ∃ sc, osc = some sc ∧ (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy)) ∧
        ∃ sc0, (∀ q, q ≠ p → q ≠ sc0 → NE (σ.kheap q) (y.2.kheap q)) ∧
          KK (σ.kheap sc0) (y.2.kheap sc0) := by
    intro y e
    rw [e]
    exact ⟨k, tp.tcbSchedContext, htp, Or.inl rfl, p, fun q _ _ => NE.refl _, Or.inl rfl⟩
  rcases when_memS h2 with ⟨hnone, h2⟩ | ⟨_, h2⟩
  swap
  · exact same x h2
  obtain ⟨⟨nsc, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨nt, hnt, e3⟩ := getNtfnObjRef_mem h3
  have ensc : nsc = nt.ntfnSc := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2] at h4
  cases hs : nsc with
  | none =>
    rw [hs] at h4
    exact same x h4
  | some sc =>
    rw [hs] at h4
    change x ∈ ((getScObjRef SchedContext.scTcb sc >>= fun scTcb =>
      NonDet.when (scTcb = none) (schedContextDonate sc p >>= fun _ => schedContextResume sc) : SMonad Z Unit) σ).1 at h4
    obtain ⟨⟨st, s3⟩, a1, a2⟩ := bind_mem h4
    obtain ⟨s, m, hsc, e5⟩ := getScObjRef_mem a1
    have est : st = s.scTcb := (Prod.mk.inj e5).1
    have es3 : s3 = σ := (Prod.mk.inj e5).2
    rw [es3] at a2
    rcases when_memS a2 with ⟨hfree, a2⟩ | ⟨_, a2⟩
    swap
    · exact same x a2
    obtain ⟨⟨u, s4⟩, b1, b2⟩ := bind_mem a2
    have hlink : (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy :=
      k.pas.objs _ _ _ (.ntfnSc n sc ⟨nt, hnt, ensc.symm.trans hs⟩)
    have hbp : (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy := PolicyWf.donate k.pas.wf hrecv hlink
    obtain ⟨k4, hp4, hq4, hsc4⟩ := k.donateWake hm hsc (est.symm.trans hfree) hnot hrecv hlink hbp htp b1
    have f := (inferInstance : IsFC (schedContextResume (Z := Z) sc)).fc _ _ b2
    refine ⟨k4.fc hm f, some sc, f.keep_obj hp4 (fun _ _ e => by cases e), Or.inr ⟨?_, sc, rfl, hlink⟩, sc, fun q a b => ?_, ?_⟩
    · rw [← eo1]; exact hnone
    · have h := f.kheap q
      exact NE.trans (Or.inl (hq4 q a b)) h
    · obtain ⟨s2, h2⟩ := hsc4
      obtain ⟨s3, h3, _⟩ := f.keep_sc h2
      exact Or.inr ⟨s, m, s3, m, hsc, h3⟩

end

end Fl4ProofsA64.P4
