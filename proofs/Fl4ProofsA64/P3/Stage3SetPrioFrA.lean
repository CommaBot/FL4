/-
P3 (aarch64, A64-P3 labels merge): **the current thread's deletion clauses across `set_priority`** of another thread:
`CKeepA` (so `DelStepA.off` / `ctSc`) for `setPriority t` when `t` is not the current thread. New module.
-/
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3DelBodyA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3ScYieldRqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

theorem tcbSchedDequeue_neA (t : ObjRef) : PresR (CNeA t) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) := by
  intro σ r hr
  obtain ⟨⟨e, m⟩, ha⟩ := tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) t hr
  rw [ha] at e
  have b : CBaseA σ r.2 := by
    rw [e]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => h⟩
  refine ⟨b, fun n => ⟨b, fun h => ⟨fun d p hm => ?_, fun u hu => h.2 u (ha ▸ hu)⟩,
    CtScKA.ofEq (by rw [e])⟩⟩
  rcases m d p _ hm with c | c
  · exact h.1 d p c
  · exact n c.symm

theorem tcbAppend_ckA (t : ObjRef) (qs : List ObjRef) : CPresA (tcbAppend (Z := Unit) t qs) := by
  intro σ r hr
  unfold tcbAppend at hr
  rw [(orderedInsert_spec t qs _ _ hr).1]
  exact PreO.refl (R := CKeepA) σ

theorem reorderEp_ckA (e t : ObjRef) : CPresA (reorderEp (Z := Unit) e t) := by
  unfold reorderEp
  refine PresR.bind (getEndpoint_ckA _) (fun _ => ?_)
  repeat' (first
    | exact tcbAppend_ckA _ _
    | exact setEndpoint_ckA _ _
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only)

theorem reorderNtfn_ckA (n t : ObjRef) : CPresA (reorderNtfn (Z := Unit) n t) := by
  unfold reorderNtfn
  refine PresR.bind (getNotification_ckA _) (fun _ => ?_)
  repeat' (first
    | exact tcbAppend_ckA _ _
    | exact setNotification_ckA _ _
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only)

/-- **`set_priority`** keeps the current thread's clauses when its target is another thread. -/
theorem setPriority_neA (t : ObjRef) (p : Priority) : PresR (CNeA t) (setPriority (Z := Unit) t p) := by
  have hp : PresR (CNeA t) (threadSetPriority (Z := Unit) t p) := by
    unfold threadSetPriority
    exact cne_of (by apply threadSet_ckA; intro _; rfl)
  unfold setPriority
  refine PresR.bind (cne_of (getThreadState_ckA t)) (fun ts => ?_)
  refine PresR.ite' ?_ ?_
  · refine PresR.bind (cne_of (threadGet_ckA _ _)) (fun d => ?_)
    refine PresR.bind (cne_of (threadGet_ckA _ _)) (fun q => ?_)
    refine PresR.bind (cne_of (by unfold getTcbQueue; ckres)) (fun queue => ?_)
    refine PresR.bind (cne_of (PresR.gets _)) (fun cur => ?_)
    refine PresR.ite' ?_ hp
    refine PresR.bind (tcbSchedDequeue_neA t) (fun _ => ?_)
    refine PresR.bind hp (fun _ => ?_)
    exact PresR.bind (tcbSchedEnqueue_neA t) (fun _ => cne_of rescheduleRequired_ckA)
  · refine PresR.bind hp (fun _ => ?_)
    refine PresR.bind ?_ (fun _ => ?_)
    · cases epBlocked ts
      · exact PresR.pure _
      · exact cne_of (reorderEp_ckA _ _)
    · cases ntfnBlocked ts
      · exact PresR.pure _
      · exact cne_of (reorderNtfn_ckA _ _)

/-- `setPriority_neA` at a computed `set_priority` of a non-current thread. -/
theorem setPriority_ckA {σ σ' : State Unit} {t : ObjRef} {p : Priority}
    (h : setPriority (Z := Unit) t p σ = ({((), σ')}, False)) (ht : t ≠ σ.curThread) : CKeepA σ σ' :=
  (setPriority_neA t p σ ((), σ') (by rw [h]; exact Set.mem_singleton _)).2 ht

end Fl4ProofsA64.P3.Sched
