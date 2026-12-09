/-
P4 (DESIGN.md §9), confidentiality **C6 witness: receiving an active notification, non-vacuous** (`receiveSignal_act_reads_respects`).

World `wAag3` (`ConfWitWait`): `lo` reads `hi`'s notification `0`, which is active (badge 5) with no scheduling context; `lo`'s thread `2` has none either. The states `aS` and `aT` differ in `hx`'s object `5`, which no
equivalence reads; both are `PasRefined`, `ReadsEquiv`/`AffectsEquiv`, `ActPre`. The receive writes badge 5 into thread `2`'s badge register and makes `0` idle in both runs; the results are `ReadsEquiv`/`AffectsEquiv` and
still differ in `5`. (The post-states' `PasRefined` is not shown: the written TCB is outside `SimpleSt`'s shape.) No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitWait
import Fl4ProofsA64.P4.ConfRecvAct

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- `0` active (badge 5), `2` `lo`'s running thread, `5` `hx`'s idle notification. -/
def aS : State Unit := updK (zS .running [] .idleNtfn) 0 (.notification ⟨.activeNtfn 5, none, none⟩)
def aT : State Unit := updK aS 5 (.notification ⟨.activeNtfn 3, none, none⟩)

theorem aS_k0 : aS.kheap 0 = some (.notification ⟨.activeNtfn 5, none, none⟩) := by unfold aS; rw [updK_kheap, Function.update_self]
theorem aS_k2 : aS.kheap 2 = some (.tcb { defaultTcb 0 with tcbState := .running }) := by
  unfold aS; rw [updK_kheap, Function.update_of_ne (by decide)]; exact zS_k2 _ _ _
theorem aS_k5 : aS.kheap 5 = some (.notification ⟨.idleNtfn, none, none⟩) := by
  unfold aS; rw [updK_kheap, Function.update_of_ne (by decide)]; exact zS_k5 _ _ _
theorem aT_k5 : aT.kheap 5 = some (.notification ⟨.activeNtfn 3, none, none⟩) := by unfold aT; rw [updK_kheap, Function.update_self]
theorem aT_eq {x : ObjRef} (h : x ≠ 5) : aS.kheap x = aT.kheap x := by unfold aT; rw [updK_kheap, Function.update_of_ne h]

theorem aS_simple : SimpleSt aS := (zS_simple .running [] _ (Or.inl rfl)).upd 0 (Or.inl ⟨_, rfl⟩)
theorem aT_simple : SimpleSt aT := aS_simple.upd 5 (Or.inl ⟨_, rfl⟩)

theorem a_reads : ReadsEquiv wAag3 aS aT :=
  ReadsEquiv.of_kheap wAag3 aS aT.kheap (fun x hx => aT_eq (wAag3_canRead_ne hx)) (fun _ => rfl)
theorem a_affects : AffectsEquiv wAag3 Lw.lo aS aT :=
  AffectsEquiv.of_kheap wAag3 Lw.lo aS aT.kheap (fun x hx => aT_eq (wAag3_canRead_ne hx.2)) (fun _ => rfl)

theorem actS : ActPre 2 0 aS := ⟨⟨_, aS_k2, rfl⟩, _, 5, aS_k0, rfl, rfl⟩
theorem actT : ActPre 2 0 aT :=
  ⟨⟨_, by rw [← aT_eq (by decide)]; exact aS_k2, rfl⟩, _, 5, by rw [← aT_eq (by decide)]; exact aS_k0, rfl, rfl⟩

theorem cs_k5 (σ : State Unit) (b : Badge) (nt : Notification) (x : Tcb) : (csStep σ 0 2 b nt x).kheap 5 = σ.kheap 5 := by
  unfold csStep; rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]

/-- **Active-notification receive witness** (see the header). -/
theorem act_ntfn_nonvacuous :
    ∃ s t s' t' : State Unit, PasRefined wAag3 s ∧ PasRefined wAag3 t ∧ ReadsEquiv wAag3 s t ∧ AffectsEquiv wAag3 Lw.lo s t ∧
      wAag3.canRead 0 ∧ ActPre 2 0 s ∧ ActPre 2 0 t ∧ s.kheap 5 ≠ t.kheap 5 ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true s).1 = {((), s')} ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true t).1 = {((), t')} ∧
      ReadsEquiv wAag3 s' t' ∧ AffectsEquiv wAag3 Lw.lo s' t' ∧ s'.kheap 5 ≠ t'.kheap 5 ∧ s'.kheap 0 ≠ s.kheap 0 := by
  obtain ⟨x, nt, b, hx, hn, hact, e⟩ := receiveSignal_act_out (σ := aS) (th := 2) (n := 0) 0 (∅ : CapRights) true actS
  obtain ⟨x', nt', b', hx', hn', hact', e'⟩ := receiveSignal_act_out (σ := aT) (th := 2) (n := 0) 0 (∅ : CapRights) true actT
  have R := receiveSignal_act_reads_respects wAag3 Lw.lo 2 0 wAag3_canRead_zero 0 (∅ : CapRights) true aS aT a_reads a_affects actS actT
    _ (by rw [e]; rfl) _ (by rw [e']; rfl)
  refine ⟨aS, aT, csStep aS 0 2 b nt x, csStep aT 0 2 b' nt' x', refined_post aS_simple ⟨_, aS_k5⟩, refined_post aT_simple ⟨_, aT_k5⟩,
    a_reads, a_affects, wAag3_canRead_zero, actS, actT, ?_, by rw [e], by rw [e'], R.2.1, R.2.2, ?_, ?_⟩
  · rw [aS_k5, aT_k5]; intro h; simpa using congrArg Notification.ntfnObj (KernelObject.notification.inj (Option.some.inj h))
  · rw [cs_k5, cs_k5, aS_k5, aT_k5]; intro h; simpa using congrArg Notification.ntfnObj (KernelObject.notification.inj (Option.some.inj h))
  · rw [aS_k0]; unfold csStep; rw [updK_kheap, Function.update_self]
    intro h; simpa [ntfnObjUpdate] using congrArg Notification.ntfnObj (KernelObject.notification.inj (Option.some.inj h))

end

end Fl4ProofsA64.P4
