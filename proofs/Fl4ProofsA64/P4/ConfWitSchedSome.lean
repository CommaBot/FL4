/-
P4 (DESIGN.md §9), confidentiality **concrete inhabitation of `perf_tcb_sched_some`**, `fh = some (.nullCap, srcSlot)`, `mcp = prio = sc = none`.

On the `ConfWitTcbPerf` pair the slot `(1, tcbCnodeIndex 3)` is empty, so `cap_delete` of it is the identity (`rec_del` is read off its fixed-point equation); `unless (newCap = nullCap)` skips the insert.
Exercised: the `some` fault-handler arm with a null new cap (`installTcbCap` = `capDelete` of an empty slot). Not exercised: a non-null `newCap` (outside `RdK`), `mcp/prio/sc = some`.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitTcbPerf
import Fl4ProofsA64.P4.ConfInvTcbSchedTop
import Fl4ProofsA64.P4.AcVfhBridgeA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

theorem getCap_tcb_null {s : State DetExt} {o : ObjRef} {t : Tcb} {c : CnodeIndex} (hk : s.kheap o = some (.tcb t))
    (hc : tcbCnodeMap t c = some .nullCap) : getCap (Z := DetExt) (o, c) s = ({(.nullCap, s)}, False) := by
  unfold getCap getObject NonDet.getsThe readObject
  simp [hk, hc, NonDet.assertOpt, NonDet.pure, bind, NonDet.bind]

theorem emptySlot_null {sl : CslotPtr} {cl : Cap} {s : State DetExt} (hg : getCap (Z := DetExt) sl s = ({(.nullCap, s)}, False)) :
    ∀ y, y ∈ ((emptySlot (Z := DetExt) sl cl) s).1 ↔ y = ((), s) := by
  intro y
  unfold emptySlot
  constructor
  · intro h
    obtain ⟨⟨a, s'⟩, h1, h2⟩ := bind_mem h
    rw [hg] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [if_pos rfl] at h2
    exact h2
  · rintro rfl
    refine ⟨(.nullCap, s), by rw [hg]; rfl, ?_⟩
    beta_reduce
    rw [if_pos rfl]; rfl

theorem inj_ok {α : Type} {a b : α} {s1 s2 : State DetExt} (h : ((Except.ok a : Except Unit α), s1) = ((Except.ok b : Except Unit α), s2)) : a = b ∧ s1 = s2 := by
  simpa using h

theorem bm_mem {α β : Type} {s s0 : State DetExt} {m : PMonad DetExt α} {g : α → PMonad DetExt β} {a : α} {y : Except Unit β × State DetExt}
    (h : (Except.ok a, s0) ∈ (m s).1) (h2 : y ∈ ((g a) s0).1) : y ∈ ((m >>= g : PMonad DetExt β) s).1 :=
  ⟨(Except.ok a, s0), h, h2⟩

theorem recDel_fin_null {sl : CslotPtr} {e : Bool} {s : State DetExt} (hg : getCap (Z := DetExt) sl s = ({(.nullCap, s)}, False)) :
    ∀ y, y ∈ ((recDel (.finaliseSlotCall sl e)) s).1 ↔ y = (Except.ok (true, .nullCap), s) := by
  intro y
  constructor
  · intro h
    have h' := (lfp_unfold_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.finaliseSlotCall sl e) s).1 h
    simp only [recDelF, withoutPreemption] at h'
    rcases bindE_mem h' with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, rfl⟩
    · obtain ⟨c, s2, hc, e1⟩ := liftE_mem h1
      simp only [Prod.mk.injEq, Except.ok.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      rw [hg] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      rw [if_pos rfl] at h2
      exact returnOkE_mem h2
    · obtain ⟨c, s2, hc, e1⟩ := liftE_mem h1
      cases e1
  · rintro rfl
    refine (lfp_prefixed_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.finaliseSlotCall sl e) s).1 ?_
    simp only [recDelF, withoutPreemption]
    refine bm_mem (a := Cap.nullCap) (s0 := s) ⟨(.nullCap, s), by rw [hg]; rfl, rfl⟩ ?_
    beta_reduce
    rw [if_pos rfl]; rfl

theorem recDel_cte_null {sl : CslotPtr} {s : State DetExt} (hg : getCap (Z := DetExt) sl s = ({(.nullCap, s)}, False)) :
    ∀ y, y ∈ ((recDel (.cTEDeleteCall sl true)) s).1 ↔ y = (Except.ok undefined, s) := by
  intro y
  constructor
  · intro h
    have h' := (lfp_unfold_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.cTEDeleteCall sl true) s).1 h
    simp only [recDelF] at h'
    rcases bindE_mem h' with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, rfl⟩
    · obtain ⟨rfl, rfl⟩ := inj_ok ((recDel_fin_null hg _).1 h1)
      rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e2, s2, h3, rfl⟩
      · obtain ⟨u, s3, h5, e5⟩ := liftE_mem h3
        obtain ⟨-, rfl⟩ := inj_ok e5
        have h6 : (u, s2) ∈ ((emptySlot (Z := DetExt) sl (Cap.nullCap)) s').1 := by
          simpa [NonDet.when] using h5
        have := (emptySlot_null (cl := Cap.nullCap) hg _).1 h6
        obtain ⟨-, rfl⟩ := Prod.mk.inj this
        exact returnOkE_mem h4
      · obtain ⟨u, s3, h5, e5⟩ := liftE_mem h3
        cases e5
    · have := (recDel_fin_null hg _).1 h1
      cases this
  · rintro rfl
    refine (lfp_prefixed_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.cTEDeleteCall sl true) s).1 ?_
    simp only [recDelF]
    refine bm_mem (a := ((true, Cap.nullCap) : Bool × Cap)) (s0 := s) ((recDel_fin_null hg _).2 rfl) ?_
    refine bm_mem (a := ()) (s0 := s) ⟨((), s), ?_, rfl⟩ rfl
    simpa [NonDet.when] using (emptySlot_null (cl := Cap.nullCap) hg ((), s)).2 rfl

theorem capDelete_null {sl : CslotPtr} {s : State DetExt} (hg : getCap (Z := DetExt) sl s = ({(.nullCap, s)}, False)) :
    ∀ y, y ∈ ((capDelete (Z := DetExt) sl) s).1 ↔ y = (Except.ok (), s) := by
  intro y
  unfold capDelete
  constructor
  · intro h
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, rfl⟩
    · obtain ⟨-, rfl⟩ := inj_ok ((recDel_cte_null hg _).1 h1)
      exact returnOkE_mem h2
    · cases (recDel_cte_null hg _).1 h1
  · rintro rfl
    exact bm_mem ((recDel_cte_null hg _).2 rfl) rfl

theorem getCap_qS_null (o : Notification) : getCap (Z := DetExt) (1, tcbCnodeIndex 3) (emb (qS o)) = ({(.nullCap, emb (qS o))}, False) := by
  have : ∃ x, (emb (qS o)).kheap 1 = some (.tcb x) ∧ x.tcbFaultHandler = .nullCap := by simp [emb, qS, qB, updK, defaultTcb]
  obtain ⟨x, hx, hf⟩ := this
  exact getCap_tcb_null hx (by rw [tcbCnodeMap_fh, hf])

theorem installTcbCap_null {slot src : CslotPtr} {s : State DetExt} (hg : getCap (Z := DetExt) (1, tcbCnodeIndex 3) s = ({(.nullCap, s)}, False)) :
    ∀ y, y ∈ ((installTcbCap (Z := DetExt) 1 slot 3 (some (.nullCap, src)) : PMonad DetExt Unit) s).1 ↔ y = (Except.ok (), s) := by
  intro y
  simp only [installTcbCap]
  constructor
  · intro h
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, rfl⟩
    · obtain ⟨-, rfl⟩ := inj_ok ((capDelete_null hg _).1 h1)
      unfold NonDetE.unlessE at h2
      rw [if_pos rfl] at h2
      exact returnOkE_mem h2
    · cases (capDelete_null hg _).1 h1
  · rintro rfl
    refine bm_mem ((capDelete_null hg _).2 rfl) ?_
    unfold NonDetE.unlessE
    rw [if_pos rfl]; rfl

theorem sched_some_run (block call canDonate : Bool) (slot src : CslotPtr) (s : State DetExt) (hg : getCap (Z := DetExt) (1, tcbCnodeIndex 3) s = ({(.nullCap, s)}, False)) :
    ∃ r, (Except.ok r, s) ∈ ((performInvocation block call canDonate
      (.invokeTCB (.threadControlSched 1 slot (some (.nullCap, src)) none none none)) : PMonad DetExt (List Data)) s).1 := by
  show ∃ r, (Except.ok r, s) ∈ ((invokeTcb (.threadControlSched 1 slot (some (.nullCap, src)) none none none) : PMonad DetExt (List Data)) s).1
  exact ⟨_, bm_mem ((installTcbCap_null hg _).2 rfl) (lb_mem (lb_mem (lb_mem rfl)))⟩

theorem fhPre_qS {o : Notification} (h : o = nIdle ∨ o = nAct) (slot src : CslotPtr) :
    FhPre (wAag gD ExL.lo) (fun σ => RdK (wAag gD ExL.lo) (trunc σ)) 1 slot .nullCap src none none (emb (qS o)) where
  ps := pasRefined_emb.2 (qS_refined h)
  ks := by rw [trunc_emb]; exact qS_rdK h
  cdt := fun s' hm => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((capDelete_null (getCap_qS_null o) _).1 hm)
    exact ⟨fun p hp => by simp [emb, qS, qB, updK] at hp, fun p hp => by simp [emb, qS, qB, updK] at hp⟩
  after := fun s' hm => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((installTcbCap_null (slot := slot) (src := src) (getCap_qS_null o) _).1 hm)
    exact schedPre_qS

/-- **`perf_tcb_sched_some` on the same pair** (`fh = some (.nullCap, src)`, `mcp = prio = sc = none`; `installTcbCap` is `capDelete` of an empty slot). -/
theorem perf_tcb_sched_some_wit (block call canDonate : Bool) (slot src : CslotPtr) (hs : src.1 ≠ 0) (hsl : slot.1 ≠ 0) :
    ∃ s t : State DetExt, s ≠ t ∧ ReadsEquiv (wAag gD ExL.lo) s t ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s t ∧
      PasRefined (wAag gD ExL.lo) s ∧ PasRefined (wAag gD ExL.lo) t ∧
      ∃ x ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlSched 1 slot (some (.nullCap, src)) none none none)) : PMonad DetExt (List Data)) s).1,
      ∃ y ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlSched 1 slot (some (.nullCap, src)) none none none)) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧
        PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, hne⟩ := qS_pair
  obtain ⟨r1, m1⟩ := sched_some_run block call canDonate slot src (emb (qS nIdle)) (getCap_qS_null _)
  obtain ⟨r2, m2⟩ := sched_some_run block call canDonate slot src (emb (qS nAct)) (getCap_qS_null _)
  have key := perf_tcb_sched_some (wAag gD ExL.lo) ExL.lo (rdCtx_rdK ExL.lo) block call canDonate (target := 1) (slot := slot) (newCap := .nullCap)
    (srcSlot := src) (mcp := none) (prio := none) (sc := none) (by simp [wAag]) (gD_canRead (by decide)) (gD_canRead hs) (gD_canRead hsl)
    (by simp [wAag]; first | exact hs | simpa using hs) (emb (qS nIdle)) (emb (qS nAct)) hR.emb hA.emb (fhPre_qS (Or.inl rfl) slot src) (fhPre_qS (Or.inr rfl) slot src) _ m1 _ m2
  have ps := pasRefined_emb.2 (qS_refined (Or.inl rfl) : PasRefined (wAag gD ExL.lo) (qS nIdle))
  have pt := pasRefined_emb.2 (qS_refined (Or.inr rfl) : PasRefined (wAag gD ExL.lo) (qS nAct))
  exact ⟨emb (qS nIdle), emb (qS nAct), fun h => hne (emb_injective h), hR.emb, hA.emb, ps, pt, _, m1, _, m2, key.1, key.2.1, key.2.2, ps, pt,
    fun h => hne (emb_injective h)⟩

end

end Fl4ProofsA64.P4
