/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `cancelBadgedSends`** (l4v `cancel_badged_sends_reads_respects`; the A64
`ConfInvCancelBadged`). On a queued sender, `removeAndRestartBadgedThread` is `removeAndRestartEpQueuedThread` or nothing, by the badge of
its (equal) TCB, so the step reuses `cancelAllIpc`'s. Premises (`XcbsInv`, per run): **[S]** the queue's threads are readable, queued
on `e` and not duplicated; `SwOkX`, `ScRdX`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCancelKeepBX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The loop invariant: every thread left is readable and queued on `e` without a Reply object. -/
def XcbsInv (aag : PASX L) (e : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOkX aag σ ∧ ScRdX aag σ ∧ us.Nodup ∧ ∀ u ∈ us, aag.canRead u ∧ CxEpPre u e σ

theorem XcbsInv.toCa {aag : PASX L} {e : ObjRef} {σ : State DetExt} {us : List ObjRef} (h : XcbsInv aag e σ us) :
    CaInvX aag e σ us :=
  ⟨h.1, h.2.1, h.2.2.1, fun u hu => ⟨(h.2.2.2 u hu).1, Or.inl (h.2.2.2 u hu).2⟩⟩

/-- One run of the step: the endpoint-queue removal when the badge matches, else nothing. -/
theorem xcbs_run {σ : State DetExt} {t e : ObjRef} {b : Badge} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    removeAndRestartBadgedThread (Z := DetExt) t e b σ =
      if blockingIpcBadge x.tcbState = b then removeAndRestartEpQueuedThread (Z := DetExt) t e σ else ({((), σ)}, False) := by
  unfold removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq hk)]
  unfold NonDet.when
  split_ifs
  · rw [nd_bind_one (cx_epDeq_run hke hq), xcn_ep_prefix hk hs hke hq]
  · rfl

/-- **One iteration, two runs.** -/
theorem xcbs_step {aag : PASX L} {l : L} {e u : ObjRef} {b : Badge} {rest : List ObjRef} {s s' : State DetExt}
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (h1 : XcbsInv aag e s (u :: rest))
    (h2 : XcbsInv aag e s' (u :: rest)) {x y : Unit × State DetExt}
    (hx : x ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨hp, hpre⟩ := h1.2.2.2 u (List.mem_cons_self ..)
  have hpre' := (h2.2.2.2 u (List.mem_cons_self ..)).2
  have P := hpre
  have P' := hpre'
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := P
  obtain ⟨xs', z', hk', hst', hke', hq'⟩ := P'
  obtain rfl := cx_tcb_same hI hA hp hk hk'
  rw [xcbs_run hk hst hke hq] at hx
  rw [xcbs_run hk' hst' hke' hq'] at hy
  split_ifs at hx hy
  · have r := xcn_ep_rr hI hA h1.1 h1.2.1 hp hpre hpre' hx hy
    exact ⟨r.1, r.2.1⟩
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact ⟨hI, hA⟩

/-- **One step keeps the loop invariant.** -/
theorem xcbs_pres {aag : PASX L} {e u : ObjRef} {b : Badge} {rest : List ObjRef} {σ : State DetExt}
    (h : XcbsInv aag e σ (u :: rest)) {y : Unit × State DetExt}
    (hy : y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) σ).1) : XcbsInv aag e y.2 rest := by
  obtain ⟨hsw, hrd, hnd, hall⟩ := h
  have hnd' := List.nodup_cons.mp hnd
  obtain ⟨hp, hpre⟩ := hall u (List.mem_cons_self ..)
  have P := hpre
  obtain ⟨x, z, hk, hs, hke, hq⟩ := P
  rw [xcbs_run hk hs hke hq] at hy
  split_ifs at hy
  swap
  · rw [Set.mem_singleton_iff.mp hy]
    exact ⟨hsw, hrd, hnd'.2, fun v hv => hall v (List.mem_cons_of_mem _ hv)⟩
  have ca : CaInvX aag e σ (u :: rest) := XcbsInv.toCa ⟨hsw, hrd, hnd, hall⟩
  have K := xck_ca_pres ca hy
  rw [xcn_ep_prefix hk hs hke hq] at hy
  have hue : u ≠ e := fun c => by rw [c, hke] at hk; cases hk
  have ku : (updK σ e (.endpoint (cx_epDeq z u))).kheap u = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hue]; exact hk
  have f := xck_restart ku hy
  refine ⟨K.1, K.2.1, K.2.2.1, fun v hv => ?_⟩
  have hvu : v ≠ u := fun c => hnd'.1 (c ▸ hv)
  obtain ⟨hpv, xv, zv, kv, sv, kev, mv⟩ := hall v (List.mem_cons_of_mem _ hv)
  have hve : v ≠ e := fun c => by rw [c, hke] at kv; cases kv
  have ez : z = zv := by rw [hke] at kev; exact KernelObject.endpoint.inj (Option.some.inj kev)
  refine ⟨hpv, xv, cx_epDeq z u, (f.1 v _ hvu (fun _ _ h => by cases h)).mpr
      (by rw [updK_kheap, Function.update_of_ne hve]; exact kv), sv,
    (f.1 e _ hue.symm (fun _ _ h => by cases h)).mpr (by rw [updK_kheap, Function.update_self]),
    xck_epDeq_mem (ez ▸ mv) hvu⟩

/-- **`cancelBadgedSends` of an endpoint whose queued senders satisfy `XcbsInv`.** -/
theorem cancelBadgedSends_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {e : ObjRef} {b : Badge} {z : Endpoint} (hke : s.kheap e = some (.endpoint z))
    (hke' : s'.kheap e = some (.endpoint z)) (h1 : XcbsInv aag e s z.epQueue) (h2 : XcbsInv aag e s' z.epQueue)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelBadgedSends e b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((cancelBadgedSends e b : SMonad DetExt Unit) s').1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold cancelBadgedSends at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨c, hc, hy1⟩ := bind_mem hy
  rw [getEndpoint_eq hke] at ha
  rw [getEndpoint_eq hke'] at hc
  rw [Set.mem_singleton_iff.mp ha] at hx1
  rw [Set.mem_singleton_iff.mp hc] at hy1
  cases z with
  | idleEP =>
    rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  | recvEP q =>
    rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  | sendEP q =>
    exact xcn_tail (f := fun u => removeAndRestartBadgedThread u e b) (Inv := XcbsInv aag e) (fun _ _ h => ⟨h.1, h.2.1⟩)
      (fun _ _ _ _ I A k1 k2 _ hx _ hy => xcbs_step I A k1 k2 hx hy) (fun _ _ _ h _ hz => xcbs_pres h hz) hI hA h1 h2 hx1 hy1

end

end Fl4Proofs.P4
