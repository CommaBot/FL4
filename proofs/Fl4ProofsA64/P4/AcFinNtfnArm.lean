/-
P4 (DESIGN.md §9), S2f, AArch64: **the final notification-cap arm** of `fl4FinaliseCap`: `schedContextMaybeUnbindNtfn`,
`unbindMaybeNotification`, `cancelAllSignals` of a notification the subject may `reset`. The context-side write of the first
is S0 delta 2's `scUnbindNtfn` (row 2), the notification side the existing `ntfn` rule; the arm reads `Links` (`P4/AcFinLinks`)
for the context's back link. Premises: none beyond `aag.mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcFinIpc
import Fl4ProofsA64.P4.AcFinNtfn
import Fl4ProofsA64.P4.AcFinLinksFin

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- A step keeps `n`'s waiting queue and bound TCB and every thread's state and binding. -/
structure NtfnKeep (σ σ' : State Unit) (n : ObjRef) : Prop where
  ntfn : ∀ y, σ'.kheap n = some (.notification y) →
    ∃ z, σ.kheap n = some (.notification z) ∧ y.ntfnObj = z.ntfnObj ∧ y.ntfnBoundTcb = z.ntfnBoundTcb
  tcb : ∀ t x, σ.kheap t = some (.tcb x) →
    ∃ x', σ'.kheap t = some (.tcb x') ∧ x'.tcbState = x.tcbState ∧ x'.tcbBoundNotification = x.tcbBoundNotification

/-- A step keeps `n`'s waiting queue and every thread's state. -/
structure NtfnQKeep (σ σ' : State Unit) (n : ObjRef) : Prop where
  ntfn : ∀ y, σ'.kheap n = some (.notification y) → ∃ z, σ.kheap n = some (.notification z) ∧ y.ntfnObj = z.ntfnObj
  tcb : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧ x'.tcbState = x.tcbState

theorem NtfnKeep.refl (σ : State Unit) (n : ObjRef) : NtfnKeep σ σ n :=
  ⟨fun y h => ⟨y, h, rfl, rfl⟩, fun t x h => ⟨x, h, rfl, rfl⟩⟩

theorem NtfnKeep.toQ {σ σ' : State Unit} {n : ObjRef} (h : NtfnKeep σ σ' n) : NtfnQKeep σ σ' n :=
  ⟨fun y hy => let ⟨z, hz, e, _⟩ := h.ntfn y hy; ⟨z, hz, e⟩,
   fun t x hx => let ⟨x', hx', e, _⟩ := h.tcb t x hx; ⟨x', hx', e⟩⟩

theorem tcbStates_fwd {σ σ' : State Unit} {u : ObjRef} {st : ThreadState} (hst : tcbStates σ u = some st)
    (k : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧ x'.tcbState = x.tcbState) :
    tcbStates σ' u = some st := by
  unfold tcbStates at hst ⊢
  cases hx : tcbOf σ u with
  | none => rw [hx] at hst; cases hst
  | some x =>
    rw [hx] at hst
    obtain ⟨x', hx', es⟩ := k u x (kheap_of_tcbOf hx)
    have : tcbOf σ' u = some x' := by simp [tcbOf, hx']
    rw [this]
    simp only [Option.map_some] at hst ⊢
    rw [es]
    exact hst

theorem NtfnQKeep.queueOk {σ σ' : State Unit} {n : ObjRef} (k : NtfnQKeep σ σ' n) (h : NtfnQueueOk σ n) :
    NtfnQueueOk σ' n := by
  intro y q hy hq u hu
  obtain ⟨z, hz, e⟩ := k.ntfn y hy
  exact tcbStates_fwd (h z q hz (e ▸ hq) u hu) k.tcb

theorem NtfnKeep.boundOk {σ σ' : State Unit} {n : ObjRef} (k : NtfnKeep σ σ' n) (h : NtfnBoundOk σ n) :
    NtfnBoundOk σ' n := by
  intro y t hy ht
  obtain ⟨z, hz, -, eb⟩ := k.ntfn y hy
  obtain ⟨x, hx, hb⟩ := h z t hz (eb ▸ ht)
  obtain ⟨x', hx', -, eb'⟩ := k.tcb t x hx
  exact ⟨x', hx', eb'.trans hb⟩

/-- **`schedContextMaybeUnbindNtfn`** of a notification the subject may `reset`. -/
theorem scMaybeUnbindNtfn_fin {σ : State Unit} {n : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (ha : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hP2 : ∀ nt sc y k, σ.kheap n = some (.notification nt) → nt.ntfnSc = some sc →
      σ.kheap sc = some (.schedContext y k) → y.scNtfn = some n)
    (h : x ∈ ((schedContextMaybeUnbindNtfn n : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NtfnKeep σ x.2 n := by
  unfold Fl4SpecA64.schedContextMaybeUnbindNtfn getNtfnObjRef getSkObjRef at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es hy'
  subst es
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hsc : nt.ntfnSc with
  | none =>
    rw [hsc] at h1
    have e : x = ((), s0) := h1
    subst e
    exact ⟨Integrity.refl _ _, hp, NtfnKeep.refl _ _⟩
  | some sc =>
    rw [hsc] at h1
    unfold Fl4SpecA64.doUnbindNtfnSc setNtfnObjRef updateSkObjRef setScObjRef at h1
    obtain ⟨⟨u1, s1⟩, h2, h3⟩ := bind_mem h1
    obtain ⟨⟨nt', s0'⟩, hg', g'⟩ := bind_mem h2
    obtain ⟨hk', es'⟩ := getNotification_mem hg'
    dsimp only at hk' es' g'
    subst es'
    have hnn : nt' = nt := by
      rw [hk] at hk'
      exact (KernelObject.notification.inj (Option.some.inj hk')).symm
    subst hnn
    obtain ⟨old, hk'', e1⟩ := setNotification_mem g'
    have hoo : old = nt' := by
      rw [hk] at hk''
      exact (KernelObject.notification.inj (Option.some.inj hk'')).symm
    subst hoo
    cases e1
    unfold Fl4SpecA64.updateSchedContext at h3
    obtain ⟨y2, hy2, g2⟩ := bind_mem h3
    obtain ⟨ko, hko, e2⟩ := getObject_memC hy2
    subst e2
    cases ko with
    | schedContext sc' k =>
      dsimp only at g2
      unfold setSchedContext at g2
      obtain ⟨_, _, e3⟩ := setObject_memC g2
      subst e3
      have hsn : sc ≠ n := by
        rintro rfl
        rw [upd_eq] at hko
        cases hko
      have hsk : s0'.kheap sc = some (.schedContext sc' k) := by
        rw [upd_ne hsn] at hko
        exact hko
      obtain ⟨IA, PA⟩ := ntfnWrite_fin (new := ntfnScUpdate (fun _ => none) old) hp hk (Or.inr rfl) ha
      have hscn : sc'.scNtfn = some n := hP2 old sc sc' k hk hsc hsk
      refine ⟨Integrity.trans IA ?_, ?_, ?_, ?_⟩
      · exact Integrity.of_finObj hko (by simp) (by simp) (fun _ => rfl)
          (Relation.ReflTransGen.single (.scUnbindNtfn sc' k n aag.subject hscn rfl ha))
      · exact PA.of_shrink hko (new := .schedContext (scNtfnUpdate (fun _ => none) sc') k) ⟨Or.inl rfl, fun _ h => h, Or.inl rfl⟩
      · intro y' hy'
        have hsn' : n ≠ sc := fun e => hsn e.symm
        rw [upd_ne hsn', upd_eq] at hy'
        have := KernelObject.notification.inj (Option.some.inj hy')
        subst this
        exact ⟨old, hk, rfl, rfl⟩
      · intro t xt ht
        have htn : t ≠ n := by rintro rfl; rw [hk] at ht; cases ht
        have hts : t ≠ sc := by rintro rfl; rw [hsk] at ht; cases ht
        exact ⟨xt, by rw [upd_ne hts, upd_ne htn]; exact ht, rfl, rfl⟩
    | _ => simp [NonDet.fail] at g2

/-- `unbindMaybeNotification` keeps the waiting queue and every thread's state. -/
theorem unbindMaybeNotification_qkeep {σ : State Unit} {n : ObjRef} {x : Unit × State Unit}
    (h : x ∈ ((unbindMaybeNotification n : SMonad Unit Unit) σ).1) : NtfnQKeep σ x.2 n := by
  unfold unbindMaybeNotification getNtfnObjRef getSkObjRef at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es hy'
  subst es
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hbt : nt.ntfnBoundTcb with
  | none =>
    rw [hbt] at h1
    have e : x = ((), s0) := h1
    subst e
    exact (NtfnKeep.refl _ _).toQ
  | some t =>
    rw [hbt] at h1
    unfold Fl4SpecA64.doUnbindNotification setNtfnObjRef updateSkObjRef setTcbObjRef at h1
    obtain ⟨⟨u1, s1⟩, h2, h3⟩ := bind_mem h1
    obtain ⟨⟨nt', s0'⟩, hg', g'⟩ := bind_mem h2
    obtain ⟨hk', es'⟩ := getNotification_mem hg'
    dsimp only at hk' es' g'
    subst es'
    have hnn : nt' = nt := by
      rw [hk] at hk'
      exact (KernelObject.notification.inj (Option.some.inj hk')).symm
    subst hnn
    obtain ⟨old, hk'', e1⟩ := setNotification_mem g'
    have hoo : old = nt' := by
      rw [hk] at hk''
      exact (KernelObject.notification.inj (Option.some.inj hk'')).symm
    subst hoo
    cases e1
    obtain ⟨tc, htc, e2⟩ := threadSet_memF h3
    subst e2
    have htn : t ≠ n := by rintro rfl; rw [upd_eq] at htc; cases htc
    refine ⟨fun y' hy' => ?_, fun t' x' ht' => ?_⟩
    · by_cases ht : n = t
      · exact absurd ht.symm htn
      · rw [upd_ne ht, upd_eq] at hy'
        have := KernelObject.notification.inj (Option.some.inj hy')
        subst this
        exact ⟨old, hk, rfl⟩
    · by_cases ht : t' = t
      · subst ht
        have htc' := htc
        rw [upd_ne htn] at htc'
        have := KernelObject.tcb.inj (Option.some.inj (htc'.symm.trans ht'))
        subst this
        exact ⟨_, upd_eq, rfl⟩
      · have htn' : t' ≠ n := by rintro rfl; rw [hk] at ht'; cases ht'
        exact ⟨x', by rw [upd_ne ht, upd_ne htn']; exact ht', rfl⟩

/-- **The final notification-cap arm** of `fl4FinaliseCap`. `hQ`: the loop invariant gives the queue, binding and
back-link facts of the notification a slot's cap names; `hK`: the arm keeps the loop invariant. -/
theorem notificationArm_fin {K : State Unit → Prop} (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge)
    (r : CapRights)
    (hQ : ∀ (σ : State Unit) (slot : CslotPtr), K σ → HolderOkA σ slot.1 →
      capsOfState σ slot = some (.notificationCap p b r) → NtfnQueueOk σ p ∧ NtfnBoundOk σ p ∧
        ∀ nt sc y k, σ.kheap p = some (.notification nt) → nt.ntfnSc = some sc →
          σ.kheap sc = some (.schedContext y k) → y.scNtfn = some p)
    (hK : ∀ (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 →
      capsOfState σ slot = some (.notificationCap p b r) →
      ∀ x ∈ (fl4FinaliseCap (.notificationCap p b r) true σ).1, K x.2) :
    FinalArm aag K (.notificationCap p b r) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := hK σ slot hp hk hh hc x hx
  obtain ⟨hq, hb, hP2⟩ := hQ σ slot hk hh hc
  have ha : (aag.subject, Auth.reset, aag.objAbs p) ∈ aag.policy := by
    have := hp.objs _ _ _ (.caps slot _ p .reset hc (by simp [objRefsAc, objRefs]) (Or.inl rfl))
    rwa [ho] at this
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem (show x ∈ ((NonDet.when (true = true) (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p : SMonad Unit Unit) >>= fun _ =>
      Pure.pure (Cap.nullCap, Cap.nullCap)) σ).1 from hx)
  have e := pure_mem g
  subst e
  unfold NonDet.when at h1
  rw [if_pos rfl] at h1
  obtain ⟨⟨u1, s1⟩, w1, w2⟩ := bind_mem h1
  obtain ⟨⟨u2, s2⟩, w3, w4⟩ := bind_mem w2
  obtain ⟨I1, P1, k1⟩ := scMaybeUnbindNtfn_fin hp ha hP2 w1
  obtain ⟨I2, P2⟩ := unbindMaybeNotification_fin P1 ha (k1.boundOk hb) w3
  have k2 := unbindMaybeNotification_qkeep w3
  obtain ⟨I3, P3⟩ := cancelAllSignals_fin (finSched_of_mayEdit hm) P2 ha (k2.queueOk (k1.toQ.queueOk hq)) w4
  exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩

end

end Fl4ProofsA64.P4
