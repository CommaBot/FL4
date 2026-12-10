/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 TCB core, bind notification** (`invokeTcb (notificationControl tcb (some n))`, l4v
`bind_notification_reads_respects`). `unbindNotification` is not here (another line's).

`bindNotification tcb n` writes the notification (its bound thread) and the TCB (its bound notification), each a function of the object it
replaces. The TCB is readable, so equal in both runs; the notification is written with the same field whatever else it holds, so the
written objects agree when it is observed and nothing is asked when it is not (`xcv_rr`). Only premise: the thread is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbRegsX
import Fl4Proofs.P4.AcTcbNtfn
import Fl4Proofs.P4.AcFinObj

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What binding writes to the notification and to the thread. -/
theorem xtn_ntfn_mem {σ : State DetExt} {n tcb : ObjRef} {x : Unit × State DetExt}
    (h : x ∈ ((setNtfnObjRef ntfnBoundTcbUpdate n (some tcb) : SMonad DetExt Unit) σ).1) :
    ∃ nt, σ.kheap n = some (.notification nt) ∧
      x.2 = updHeap σ n (.notification (ntfnBoundTcbUpdate (fun _ => some tcb) nt)) := by
  unfold setNtfnObjRef updateSkObjRef at h
  obtain ⟨⟨nt, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getNotification_mem (show (nt, s1) ∈ ((getNotification n : SMonad DetExt Notification) σ).1 from h1)
  simp only at hk es
  unfold setSimpleKo at h2
  obtain ⟨⟨ko2, s2⟩, k1, k2⟩ := bind_mem h2
  obtain ⟨hk2, es2⟩ := getsThe_mem' k1
  simp only at hk2 es2
  obtain ⟨⟨u3, s3⟩, k3, k4⟩ := bind_mem k2
  have es3 : s3 = s2 := (Prod.mk.inj k3.2).2
  obtain ⟨⟨u4, s4⟩, k5, k6⟩ := bind_mem k4
  have es4 : s4 = s3 := (Prod.mk.inj k5.2).2
  obtain ⟨old, -, ex⟩ := setObject_memC k6
  refine ⟨_, hk, ?_⟩
  rw [(Prod.mk.inj ex).2, es4, es3, es2, es]

theorem bindNotification_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tcb : ObjRef} (ht : aag.canRead tcb) (n : ObjRef) : ERun aag l (bindNotification tcb n : SMonad DetExt Unit) s t := by
  unfold bindNotification
  have w1 : ERun aag l (setNtfnObjRef ntfnBoundTcbUpdate n (some tcb) : SMonad DetExt Unit) s t := fun x hx y hy => by
    obtain ⟨nx, hk, ex⟩ := xtn_ntfn_mem hx
    obtain ⟨ny, hk', ey⟩ := xtn_ntfn_mem hy
    refine ⟨rfl, ?_⟩
    rw [ex, ey]
    exact xcv_rr hI hA hk hk' (fun _ h => by cases h) (fun _ h => by cases h) (fun e => by cases e; rfl)
  refine rr_bind w1 (fun _ s1 t1 _ _ I1 A1 => ?_)
  intro x hx y hy
  unfold setTcbObjRef at hx hy
  obtain ⟨xa, hka, ex⟩ := threadSet_memT hx
  obtain ⟨xb, hkb, ey⟩ := threadSet_memT hy
  have hk : s1.kheap tcb = t1.kheap tcb := xcl_kheap I1 A1 (Or.inl ht)
  rw [hka, hkb] at hk
  obtain rfl : xa = xb := by cases hk; rfl
  rw [ex, ey]
  exact ⟨rfl, xca_reads_write I1 tcb _, xca_affects_write A1 tcb _⟩

/-- **The bind arm of `invokeTcb`**. -/
theorem invokeTcb_bindNtfn_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tcb : ObjRef} (ht : aag.canRead tcb) (n : ObjRef) :
    ERun aag l (invokeTcb (.notificationControl tcb (some n)) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  exact rr_bind (bindNotification_rr hI hA ht n) (fun _ _ _ _ _ I1 A1 => pureRR I1 A1 _)

end

end Fl4Proofs.P4
