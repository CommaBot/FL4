/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for `schedContextBindTcb` / `schedContextUnbindTcb`** (`ConfInvTcbBind`) at `DetExt`, one-label policy `wAag gF ExL.lo`.

States: `wsT o` (the subject's thread `1` current, `NoSwitch`, hidden notification `0` differing between the runs) embedded by `emb`, with the scheduling context `7` of the subject's label:
* **bind** (`wbS o`): `7` is `scBw` (`scW 1` bound to nobody: not sporadic, one ready and sufficient refill); the thread `1` holds no context. Every premise of `ScbPre 7 1` holds in both runs at once
  ([S] `NoSwitch`, non-sporadic, `RefillOk`; [P] the thread has no context, the refill list is non-empty, the facts of the objects), and `canRead 1`, `canRead 7`.
* **unbind** (`wuS o`): `7` is `scW 1` bound to the thread `1`, which holds it; `ScuPre aag 7` holds in both runs.
In each case the monad has its outcome in both runs (`schedContextBindTcb_eq` / `schedContextUnbindTcb_eq`), the outcomes are `ReadsEquiv` / `AffectsEquiv` (`*_rr`) and **differ** (hidden notification `0`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitTcbTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The context `7` for the bind: `scW 1` bound to nobody. -/
def scBw : SchedContext := { scW 1 with scTcb := none }

theorem scBw_refill (t : Time) : refillReady t (refillHd scBw) = true ∧ refillSufficient 0 (refillHd scBw) = true := refill_scW 1 t

theorem scBw_ne : scBw.scRefills ≠ [] := by simp [scBw, scW]

def wbS (o : Notification) : State Unit := updK (wsT o) 7 (.schedContext scBw 0)

def wuS (o : Notification) : State Unit :=
  updK (updK (wsT o) 7 (.schedContext (scW 1) 0)) 1 (.tcb { tcbF .running none with tcbSchedContext := some 7 })

theorem sc7_obj : WitObj 7 (.schedContext scBw 0) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scBw, 0, rfl, by decide, (fun t h => by simp [scBw] at h), (fun r hr => by simp [scBw, scW] at hr), rfl⟩)))))

theorem sc7W_obj : WitObj 7 (.schedContext (scW 1) 0) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scW 1, 0, rfl, by decide, (fun t h => by simp [scW] at h; subst h; decide), (fun r hr => by simp [scW] at hr), rfl⟩)))))

theorem wbS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (wbS o) := (wS_witSt o ho).upd 7 sc7_obj

theorem wuS_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (wuS o) :=
  ((wS_witSt o ho).upd 7 sc7W_obj).upd 1
    (Or.inr (Or.inl ⟨_, rfl, by decide, witTcb_sc (wt_run (fun _ h => nomatch h) : WitTcb (tcbF .running none)) (by decide)⟩))

theorem wsT_pairU :
    ReadsEquiv (wAag gF ExL.lo) (wsT nIdle) (wsT nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (wsT nIdle) (wsT nAct) := by
  obtain ⟨hR, hA, -⟩ := jS_pair (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  exact ⟨(hR.curUpd_same 1).schedUpd_same .resumeCurThread, (hA.curUpd_same 1).schedUpd_any .resumeCurThread .resumeCurThread⟩

theorem wbS_equiv :
    ReadsEquiv (wAag gF ExL.lo) (emb (wbS nIdle)) (emb (wbS nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wbS nIdle)) (emb (wbS nAct)) := by
  have P := wsT_pairU
  have w := write2_equiv P.1 P.2 7 (NonArch.schedContext scBw 0) (NonArch.schedContext scBw 0) fun _ => rfl
  exact ⟨ReadsEquiv.emb w.1, AffectsEquiv.emb w.2⟩

theorem wuS_equiv :
    ReadsEquiv (wAag gF ExL.lo) (emb (wuS nIdle)) (emb (wuS nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wuS nIdle)) (emb (wuS nAct)) := by
  have P := wsT_pairU
  have w1 := write2_equiv P.1 P.2 7 (NonArch.schedContext (scW 1) 0) (NonArch.schedContext (scW 1) 0) fun _ => rfl
  have w2 := write2_equiv w1.1 w1.2 1 (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 })
    (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 }) fun _ => rfl
  exact ⟨ReadsEquiv.emb w2.1, AffectsEquiv.emb w2.2⟩

section
variable (o : Notification)

theorem wbS_k7 : (emb (wbS o)).kheap 7 = some (.schedContext scBw 0) := by
  show (updK (wsT o) 7 _).kheap 7 = _
  simp [updK_kheap]

theorem wbS_k1 : (emb (wbS o)).kheap 1 = some (.tcb (tcbF .running none)) := by
  show (updK (wsT o) 7 _).kheap 1 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact wsT_k1 o

theorem wbS_k0 : (emb (wbS o)).kheap 0 = some (.notification o) := by
  show (updK (wsT o) 7 _).kheap 0 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact emb_wsT_k0 o

theorem wuS_k7 : (emb (wuS o)).kheap 7 = some (.schedContext (scW 1) 0) := by
  show (updK (updK (wsT o) 7 _) 1 _).kheap 7 = _
  rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap]; simp

theorem wuS_k1 : (emb (wuS o)).kheap 1 = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := by
  show (updK (updK (wsT o) 7 _) 1 _).kheap 1 = _
  rw [updK_kheap, Function.update_self]

theorem wuS_k0 : (emb (wuS o)).kheap 0 = some (.notification o) := by
  show (updK (updK (wsT o) 7 _) 1 _).kheap 0 = _
  rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]; exact emb_wsT_k0 o

theorem wbS_ns : NoSwitch (emb (wbS o)) := fun p h => wsT_ns o p h
theorem wuS_ns : NoSwitch (emb (wuS o)) := fun p h => wsT_ns o p h

end

theorem scbStep_k0 (σ : State DetExt) {scp t : ObjRef} (c : SchedContext) (n : Nat) (x : Tcb) (hp : scp ≠ 0) (ht : t ≠ 0) :
    (scbStep σ scp t c n x).kheap 0 = σ.kheap 0 := by
  have hm : (scbMid σ scp t c n x).kheap 0 = σ.kheap 0 := by
    unfold scbMid
    rw [updK_kheap, Function.update_of_ne hp.symm, updK_kheap, Function.update_of_ne ht.symm]
  unfold scbStep
  split_ifs
  · exact hm
  · exact hm

theorem bind_witness :
    PasRefined (wAag gF ExL.lo) (emb (wbS nIdle)) ∧ PasRefined (wAag gF ExL.lo) (emb (wbS nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (wbS nIdle)) (emb (wbS nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wbS nIdle)) (emb (wbS nAct)) ∧
    emb (wbS nIdle) ≠ emb (wbS nAct) ∧
    ScbPre 7 1 (emb (wbS nIdle)) ∧ ScbPre 7 1 (emb (wbS nAct)) ∧
    ∃ x y, x ∈ ((schedContextBindTcb 7 1 : SMonad DetExt Unit) (emb (wbS nIdle))).1 ∧ y ∈ ((schedContextBindTcb 7 1 : SMonad DetExt Unit) (emb (wbS nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wbS_equiv
  have pre : ∀ o, ScbPre 7 1 (emb (wbS o)) := fun o =>
    ⟨_, scBw, 0, wbS_k1 o, wbS_k7 o, rfl, rfl, scBw_ne, (scBw_refill (emb (wbS o)).curTime).1, (scBw_refill (emb (wbS o)).curTime).2, wbS_ns o⟩
  have out : ∀ o, schedContextBindTcb (Z := DetExt) 7 1 (emb (wbS o)) =
      ({((), scbStep (emb (wbS o)) 7 1 scBw 0 (tcbF .running none))}, False) := fun o =>
    schedContextBindTcb_eq (wbS_k1 o) (wbS_k7 o) rfl rfl scBw_ne (scBw_refill (emb (wbS o)).curTime).1 (scBw_refill (emb (wbS o)).curTime).2 (wbS_ns o)
  have mem : ∀ o, ((), scbStep (emb (wbS o)) 7 1 scBw 0 (tcbF .running none)) ∈ ((schedContextBindTcb 7 1 : SMonad DetExt Unit) (emb (wbS o))).1 :=
    fun o => by rw [out o]; exact Set.mem_singleton _
  have rr := schedContextBindTcb_rr (wAag gF ExL.lo) ExL.lo R A (scp := 7) (tt := 1) (lo_read (by decide)) (lo_read (by decide))
    (pre nIdle) (pre nAct) (mem nIdle) (mem nAct)
  have k0 : ∀ o, (scbStep (emb (wbS o)) 7 1 scBw 0 (tcbF .running none)).kheap 0 = some (.notification o) := fun o => by
    rw [scbStep_k0 _ _ _ _ (by decide) (by decide), wbS_k0]
  have ne : emb (wbS nIdle) ≠ emb (wbS nAct) := fun h => by
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [wbS_k0] at this
    exact pair_ne (by simpa using this)
  refine ⟨pasRefined_emb.2 (wit_refined (wbS_witSt _ (Or.inl rfl))), pasRefined_emb.2 (wit_refined (wbS_witSt _ (Or.inr rfl))),
    R, A, ne, pre nIdle, pre nAct, _, _, mem nIdle, mem nAct, rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k0] at this
  exact pair_ne (by simpa using this)

theorem unbind_witness :
    PasRefined (wAag gF ExL.lo) (emb (wuS nIdle)) ∧ PasRefined (wAag gF ExL.lo) (emb (wuS nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (wuS nIdle)) (emb (wuS nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wuS nIdle)) (emb (wuS nAct)) ∧
    emb (wuS nIdle) ≠ emb (wuS nAct) ∧
    ScuPre (wAag gF ExL.lo) 7 (emb (wuS nIdle)) ∧ ScuPre (wAag gF ExL.lo) 7 (emb (wuS nAct)) ∧
    ∃ x y, x ∈ ((schedContextUnbindTcb 7 : SMonad DetExt Unit) (emb (wuS nIdle))).1 ∧ y ∈ ((schedContextUnbindTcb 7 : SMonad DetExt Unit) (emb (wuS nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨R, A⟩ := wuS_equiv
  have pre : ∀ o, ScuPre (wAag gF ExL.lo) 7 (emb (wuS o)) := fun o =>
    ⟨scW 1, 0, 1, _, wuS_k7 o, rfl, wuS_k1 o, lo_read (by decide), wuS_ns o⟩
  have out : ∀ o, schedContextUnbindTcb (Z := DetExt) 7 (emb (wuS o)) =
      ({((), scuStep (emb (wuS o)) 7 1 (scW 1) 0 { tcbF .running none with tcbSchedContext := some 7 })}, False) := fun o =>
    schedContextUnbindTcb_eq (wuS_k7 o) rfl (wuS_k1 o) (wuS_ns o)
  have mem : ∀ o, ((), scuStep (emb (wuS o)) 7 1 (scW 1) 0 { tcbF .running none with tcbSchedContext := some 7 }) ∈
      ((schedContextUnbindTcb 7 : SMonad DetExt Unit) (emb (wuS o))).1 := fun o => by rw [out o]; exact Set.mem_singleton _
  have rr := schedContextUnbindTcb_rr (wAag gF ExL.lo) ExL.lo R A (scp := 7) (lo_read (by decide)) (pre nIdle) (pre nAct) (mem nIdle) (mem nAct)
  have k0 : ∀ o, (scuStep (emb (wuS o)) 7 1 (scW 1) 0 { tcbF .running none with tcbSchedContext := some 7 }).kheap 0 = some (.notification o) := fun o => by
    unfold scuStep
    rw [updK_kheap, Function.update_of_ne (by decide), donMid_kheap, Function.update_of_ne (by decide), wuS_k0]
  have ne : emb (wuS nIdle) ≠ emb (wuS nAct) := fun h => by
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [wuS_k0] at this
    exact pair_ne (by simpa using this)
  refine ⟨pasRefined_emb.2 (wit_refined (wuS_witSt _ (Or.inl rfl))), pasRefined_emb.2 (wit_refined (wuS_witSt _ (Or.inr rfl))),
    R, A, ne, pre nIdle, pre nAct, _, _, mem nIdle, mem nAct, rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
