/-
P4 (DESIGN.md §9), confidentiality **scheduling-context witnesses** (donation round 2): the family `jS` of `ConfWitFam` with a
scheduling context `7` owned by one thread, `donM p σ`; the scheduler action is `resumeCurThread` and the current thread is `1` (so
`NoSwitch` holds concretely) and the context's Reply stack is empty (`FreshStack` holds concretely), its `scSporadic` is `false`.
The four heads of the donating branches hold in members of the family, and the states are `PasRefined` (`WitSt` with a context,
`wit_refined`); the donating Send has a full outcome witness: pre-state `PasRefined`, `AcInvQcapA`, `EpCapPre`, both runs have an
outcome, `ReadsEquiv`, post-states `PasRefined`. No premises.
-/
import Fl4ProofsA64.P4.ConfWitOut
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfRecvDonTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The scheduling context `7` of the thread `p`: not sporadic, empty Reply stack. -/
def scW (p : ObjRef) : SchedContext :=
  { (Classical.ofNonempty : SchedContext) with scTcb := some p, scReplies := [], scSporadic := false, scYieldFrom := none }

/-- The state with the context `7` owned by the thread `p`, the current thread `1`, scheduler action `resumeCurThread`. -/
def donM (p : ObjRef) (σ : State Unit) : State Unit :=
  { updK (updK σ 7 (.schedContext (scW p) 0)) p (.tcb { tcbAt σ p with tcbSchedContext := some 7 }) with
    schedulerAction := .resumeCurThread, curThread := 1 }

theorem donM_kn {p x : ObjRef} {σ : State Unit} (hp : x ≠ p) (h7 : x ≠ 7) : (donM p σ).kheap x = σ.kheap x := by
  show (updK (updK σ 7 _) p _).kheap x = _
  rw [updK_kheap, Function.update_of_ne hp, updK_kheap, Function.update_of_ne h7]

theorem donM_kp {p : ObjRef} {σ : State Unit} (hp : p ≠ 7) :
    (donM p σ).kheap p = some (.tcb { tcbAt σ p with tcbSchedContext := some 7 }) := by
  show (updK (updK σ 7 _) p _).kheap p = _
  rw [updK_kheap, Function.update_self]

theorem donM_k7 {p : ObjRef} {σ : State Unit} (hp : p ≠ 7) : (donM p σ).kheap 7 = some (.schedContext (scW p) 0) := by
  show (updK (updK σ 7 _) p _).kheap 7 = _
  rw [updK_kheap, Function.update_of_ne hp.symm, updK_kheap, Function.update_self]

theorem donM_witSt {σ : State Unit} (S : WitSt σ) {p : ObjRef} {x : Tcb} (hp : σ.kheap p = some (.tcb x)) (h7 : p ≠ 7) :
    WitSt (donM p σ) := by
  obtain ⟨hp0, w⟩ := S.tcb _ _ hp
  have e : tcbAt σ p = x := by simp only [tcbAt, hp]
  have S1 := S.upd 7 (ko := .schedContext (scW p) 0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scW p, 0, rfl, by decide, fun t h => by
      simp only [scW, Option.some.injEq] at h; subst h; exact hp0, fun r hr => by simp [scW] at hr, rfl⟩))))))
  have S2 := S1.upd p (ko := .tcb { tcbAt σ p with tcbSchedContext := some 7 })
    (Or.inr (Or.inl ⟨_, rfl, hp0, by rw [e]; exact { w with sc := fun s h => by cases h; decide }⟩))
  exact S2.of_eq rfl rfl rfl rfl

end

end Fl4ProofsA64.P4
