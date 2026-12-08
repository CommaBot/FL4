/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: bind notification** (`invokeTcb (notificationControl tcb (some n))`, l4v `bind_notification_reads_respects`).

`bindNotification tcb n` writes two objects, the notification `n` (its bound-thread field) and the TCB `tcb` (its bound-notification field), each a function of
the object it replaces. The TCB is the subject's (`hs`: owned, so equal in both runs); the notification is written with `ntfnBoundTcb := some tcb` whatever else it
holds, so the written objects agree when the notification is observed (`write2_equiv`) and need nothing when it is not.

No premises beyond `hs`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcTcbNtfn
import Fl4ProofsA64.P4.ConfIpcWait
import Fl4ProofsA64.P4.ConfResolve

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem bindNotification_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {tcb n : ObjRef} (hs : aag.objAbs tcb = aag.subject) {x y : Unit × State Unit}
    (hx : x ∈ ((bindNotification tcb n : SMonad Unit Unit) s).1) (hy : y ∈ ((bindNotification tcb n : SMonad Unit Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold bindNotification at hx hy
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem hx
  obtain ⟨ntf, hk, e1⟩ := setNtfnBound_mem hy1
  have hs1 : s1 = updHeap s n (.notification { ntf with ntfnBoundTcb := some tcb }) := (Prod.mk.inj e1).2
  subst hs1
  obtain ⟨⟨u2, t1⟩, hy2, h2⟩ := bind_mem hy
  obtain ⟨ntf', hk', e2⟩ := setNtfnBound_mem hy2
  have ht1 : t1 = updHeap t n (.notification { ntf' with ntfnBoundTcb := some tcb }) := (Prod.mk.inj e2).2
  subst ht1
  unfold setTcbObjRef at h1 h2
  obtain ⟨x0, hkx, rfl⟩ := threadSet_memT h1
  obtain ⟨y0, hky, rfl⟩ := threadSet_memT h2
  have W1 := write2_equiv hI hA n (NonArch.notification { ntf with ntfnBoundTcb := some tcb })
    (NonArch.notification { ntf' with ntfnBoundTcb := some tcb }) fun h => by
      have e := kheap_eq_of_obs hI hA h
      rw [hk, hk'] at e
      simp only [Option.some.injEq, KernelObject.notification.injEq] at e
      rw [e]
  have hne : tcb ≠ n := fun e => by
    subst e
    simp [updHeap, Function.update_self] at hkx
  have hx0 : s.kheap tcb = some (.tcb x0) := by
    simpa [updHeap, Function.update_of_ne hne] using hkx
  have hy0 : t.kheap tcb = some (.tcb y0) := by
    simpa [updHeap, Function.update_of_ne hne] using hky
  have e := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hs) : aag.canRead tcb ∨ aag.canAffect l tcb)
  rw [hx0, hy0] at e
  obtain rfl : x0 = y0 := by simpa using e
  exact write2_equiv W1.1 W1.2 tcb (NonArch.tcb _) (NonArch.tcb _) (fun _ => rfl)

end

end Fl4ProofsA64.P4
