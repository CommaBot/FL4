/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the notification unbinds of `fast_finalise`** (l4v
`unbind_maybe_notification_reads_respects`, `sched_context_maybe_unbind_ntfn_reads_respects`).

The notification is readable, so both runs see the same bound object. Each write is the same field update; where the written object is
observed it was equal before, so it is equal after. Premise: the notification is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfSchedScX
import Fl4Proofs.P4.AcFinObj
import Fl4Proofs.P4.AcWake4
import Fl4Proofs.P4.ConfHoareX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xfx_ntfnSet {σ : State DetExt} {n : ObjRef} {g : (Option ObjRef → Option ObjRef) → Notification → Notification}
    {v : Option ObjRef} {y : Unit × State DetExt} (h : y ∈ ((setNtfnObjRef g n v : SMonad DetExt Unit) σ).1) :
    ∃ q, σ.kheap n = some (.notification q) ∧ y.2 = updK σ n (.notification (g (fun _ => v) q)) := by
  have h' : y ∈ ((getNotification n >>= fun q => setNotification n (g (fun _ => v) q) : SMonad DetExt Unit) σ).1 := h
  obtain ⟨a, ha, h1⟩ := bind_mem h'
  obtain ⟨hk, e⟩ := getNotification_mem ha
  rw [e, setNotification_eq _ hk] at h1
  exact ⟨a.1, hk, by rw [Set.mem_singleton_iff.mp h1]⟩

theorem xfx_scSet {σ : State DetExt} {p : ObjRef} {f : SchedContext → SchedContext} {y : Unit × State DetExt}
    (h : y ∈ ((updateSchedContext p f : SMonad DetExt Unit) σ).1) :
    ∃ c n, σ.kheap p = some (.schedContext c n) ∧ y.2 = updK σ p (.schedContext (f c) n) := by
  have hex : ∃ c n, σ.kheap p = some (.schedContext c n) := by
    unfold updateSchedContext at h
    obtain ⟨a, ha, h1⟩ := bind_mem h
    obtain ⟨ko, hk, e⟩ := getObject_memC ha
    rw [e] at h1
    cases ko with
    | schedContext c n => exact ⟨c, n, hk⟩
    | _ => exact absurd h1 (Set.notMem_empty y)
  obtain ⟨c, n, hk⟩ := hex
  rw [xsc_updSc f hk] at h
  exact ⟨c, n, hk, by rw [Set.mem_singleton_iff.mp h]⟩

/-- Both runs apply the same update to the TCB at `p`. -/
theorem xfx_tcb_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : Tcb → Tcb} {p : ObjRef} {x y : Unit × State DetExt} (hx : x ∈ ((threadSet f p : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((threadSet f p : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨a, ka, ex⟩ := threadSet_memF hx
  obtain ⟨b, kb, ey⟩ := threadSet_memF hy
  rw [ex, ey]
  exact xbl_write2 hI hA p (a := .tcb (f a)) (b := .tcb (f b)) trivial trivial fun ho => by
    have e := xix_kheap_eq hI hA ho
    rw [ka, kb] at e
    rw [KernelObject.tcb.inj (Option.some.inj e)]

/-- Both runs apply the same update to the scheduling context at `p`. -/
theorem xfx_sc_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : SchedContext → SchedContext} {p : ObjRef} {x y : Unit × State DetExt}
    (hx : x ∈ ((updateSchedContext p f : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((updateSchedContext p f : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨a, m, ka, ex⟩ := xfx_scSet hx
  obtain ⟨b, k, kb, ey⟩ := xfx_scSet hy
  rw [ex, ey]
  exact xbl_write2 hI hA p (a := .schedContext (f a) m) (b := .schedContext (f b) k) trivial trivial fun ho => by
    have e := xix_kheap_eq hI hA ho
    rw [ka, kb] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    rw [e.1, e.2]

/-- **`unbind_maybe_notification_reads_respects`**. -/
theorem unbindMaybeNotification_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {n : ObjRef} (hn : aag.canRead n) :
    ERun aag l (unbindMaybeNotification n : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  unfold unbindMaybeNotification at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨qa, ka, ea⟩ := getNtfnObjRef_mem ha
  obtain ⟨qb, kb, eb⟩ := getNtfnObjRef_mem hb
  have hq : qa = qb := by
    have e := xix_kheap_eq hI hA (Or.inl hn : aag.canRead n ∨ aag.canAffect l n)
    rw [ka, kb] at e
    exact KernelObject.notification.inj (Option.some.inj e)
  rw [ea] at hx1
  rw [eb, ← hq] at hy1
  cases ht : qa.ntfnBoundTcb with
  | none =>
    rw [ht] at hx1 hy1
    have ex : x = ((), s) := hx1
    have ey : y = ((), t) := hy1
    rw [ex, ey]; exact ⟨hI, hA⟩
  | some p =>
    rw [ht] at hx1 hy1
    simp only [NonDet.maybeM] at hx1 hy1
    obtain ⟨c, hc, hx2⟩ := bind_mem hx1
    obtain ⟨d, hd, hy2⟩ := bind_mem hy1
    obtain ⟨q1, k1, e1⟩ := xfx_ntfnSet hc
    obtain ⟨q2, k2, e2⟩ := xfx_ntfnSet hd
    have w : ReadsEquivX aag c.2 d.2 ∧ AffectsEquivX aag l c.2 d.2 := by
      rw [e1, e2]
      exact xbl_write2 hI hA n (a := .notification (ntfnBoundTcbUpdate (fun _ => none) q1))
        (b := .notification (ntfnBoundTcbUpdate (fun _ => none) q2)) trivial trivial fun ho => by
          have e := xix_kheap_eq hI hA ho
          rw [k1, k2] at e
          rw [KernelObject.notification.inj (Option.some.inj e)]
    exact xfx_tcb_rr w.1 w.2 hx2 hy2

/-- **`sched_context_maybe_unbind_ntfn_reads_respects`**. -/
theorem schedContextMaybeUnbindNtfn_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {n : ObjRef} (hn : aag.canRead n) :
    ERun aag l (schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  unfold schedContextMaybeUnbindNtfn at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨qa, ka, ea⟩ := getNtfnObjRef_mem ha
  obtain ⟨qb, kb, eb⟩ := getNtfnObjRef_mem hb
  have hq : qa = qb := by
    have e := xix_kheap_eq hI hA (Or.inl hn : aag.canRead n ∨ aag.canAffect l n)
    rw [ka, kb] at e
    exact KernelObject.notification.inj (Option.some.inj e)
  rw [ea] at hx1
  rw [eb, ← hq] at hy1
  cases ht : qa.ntfnSc with
  | none =>
    rw [ht] at hx1 hy1
    have ex : x = ((), s) := hx1
    have ey : y = ((), t) := hy1
    rw [ex, ey]; exact ⟨hI, hA⟩
  | some p =>
    rw [ht] at hx1 hy1
    simp only [NonDet.maybeM] at hx1 hy1
    obtain ⟨c, hc, hx2⟩ := bind_mem hx1
    obtain ⟨d, hd, hy2⟩ := bind_mem hy1
    obtain ⟨q1, k1, e1⟩ := xfx_ntfnSet hc
    obtain ⟨q2, k2, e2⟩ := xfx_ntfnSet hd
    have w : ReadsEquivX aag c.2 d.2 ∧ AffectsEquivX aag l c.2 d.2 := by
      rw [e1, e2]
      exact xbl_write2 hI hA n (a := .notification (ntfnScUpdate (fun _ => none) q1))
        (b := .notification (ntfnScUpdate (fun _ => none) q2)) trivial trivial fun ho => by
          have e := xix_kheap_eq hI hA ho
          rw [k1, k2] at e
          rw [KernelObject.notification.inj (Option.some.inj e)]
    exact xfx_sc_rr w.1 w.2 hx2 hy2

end

end Fl4Proofs.P4
