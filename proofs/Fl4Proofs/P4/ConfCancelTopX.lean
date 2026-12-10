/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the two cancel-all tops**: the loop over the queue (`xcn_loop`, `ConfCancelAllX`) and
`rescheduleRequired`. `hpres` (one step keeps the loop invariant) is proved in `ConfCancelKeepX`. Premises: the loop invariants
(`[S] SwOkX`, `ScRdX`, readable queued threads and Reply objects). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCancelAllX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The loop over the queue and `rescheduleRequired`. -/
theorem xcn_tail {aag : PASX L} {l : L} {f : ObjRef → SMonad DetExt Unit} {Inv : State DetExt → List ObjRef → Prop}
    (hsw : ∀ σ us, Inv σ us → SwOkX aag σ ∧ ScRdX aag σ)
    (step : ∀ u rest (s s' : State DetExt), ReadsEquivX aag s s' → AffectsEquivX aag l s s' → Inv s (u :: rest) →
      Inv s' (u :: rest) → ∀ x ∈ (f u s).1, ∀ y ∈ (f u s').1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    (hpres : ∀ u rest (σ : State DetExt), Inv σ (u :: rest) → ∀ y ∈ (f u σ).1, Inv y.2 rest)
    {q : List ObjRef} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (h1 : Inv s q)
    (h2 : Inv s' q) {x y : Unit × State DetExt}
    (hx : x ∈ ((NonDet.mapMx f q >>= fun _ => rescheduleRequired : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((NonDet.mapMx f q >>= fun _ => rescheduleRequired : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨m, hm, hx1⟩ := bind_mem hx
  obtain ⟨m', hm', hy1⟩ := bind_mem hy
  obtain ⟨r1, r2, r3, -⟩ := xcn_loop (aag := aag) (l := l) Inv (fun u rest a b hI hA k1 k2 x hx y hy => by
    obtain ⟨e1, e2⟩ := step u rest a b hI hA k1 k2 x hx y hy
    exact ⟨e1, e2, hpres u rest a k1 x hx, hpres u rest b k2 y hy⟩) q s s' hI hA h1 h2 m hm m' hm'
  obtain ⟨sw, rd⟩ := hsw _ _ r3
  obtain ⟨q1, q2, -⟩ := rescheduleRequired_rrX aag l r1 r2 sw (fun p z sc ha hk e => rd p z sc hk e (sw p ha)) hx1 hy1
  exact ⟨q1, q2⟩

/-- **`cancelAllIpc`**, with the loop premise `hpres` (proved in `ConfCancelKeepX`). -/
theorem cancelAllIpc_rr_pres {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {e : ObjRef} {z : Endpoint} (hke : s.kheap e = some (.endpoint z))
    (hke' : s'.kheap e = some (.endpoint z)) (h1 : CaInvX aag e s z.epQueue) (h2 : CaInvX aag e s' z.epQueue)
    (hpres : ∀ u rest (σ : State DetExt), CaInvX aag e σ (u :: rest) →
      ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1, CaInvX aag e y.2 rest)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelAllIpc e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((cancelAllIpc e : SMonad DetExt Unit) s').1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold cancelAllIpc at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [getEndpoint_eq hke] at ha
  rw [getEndpoint_eq hke'] at hb
  rw [Set.mem_singleton_iff.mp ha] at hx1
  rw [Set.mem_singleton_iff.mp hb] at hy1
  cases z with
  | idleEP =>
    rw [pure_mem hx1, pure_mem hy1]
    exact ⟨hI, hA⟩
  | sendEP q | recvEP q =>
    obtain ⟨c, hc, hx2⟩ := bind_mem hx1
    obtain ⟨d, hd, hy2⟩ := bind_mem hy1
    rw [pure_mem hc] at hx2
    rw [pure_mem hd] at hy2
    exact xcn_tail (Inv := CaInvX aag e) (fun _ _ h => ⟨h.1, h.2.1⟩)
      (fun _ _ _ _ hI hA k1 k2 _ hx _ hy => xcn_step hI hA k1 k2 hx hy) hpres hI hA h1 h2 hx2 hy2

/-- **`cancelAllSignals`**, with the loop premise `hpres` (proved in `ConfCancelKeepX`). -/
theorem cancelAllSignals_rr_pres {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {n : ObjRef} {z : Notification} (hke : s.kheap n = some (.notification z))
    (hke' : s'.kheap n = some (.notification z)) (h1 : CsInvX aag n s (ntfnQueueOf z)) (h2 : CsInvX aag n s' (ntfnQueueOf z))
    (hpres : ∀ u rest (σ : State DetExt), CsInvX aag n σ (u :: rest) →
      ∀ y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1, CsInvX aag n y.2 rest)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelAllSignals n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((cancelAllSignals n : SMonad DetExt Unit) s').1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold cancelAllSignals at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [getNotification_eq hke] at ha
  rw [getNotification_eq hke'] at hb
  rw [Set.mem_singleton_iff.mp ha] at hx1
  rw [Set.mem_singleton_iff.mp hb] at hy1
  dsimp only at hx1 hy1
  rcases hobj : z.ntfnObj with _ | q | c
  all_goals simp only [hobj] at hx1 hy1
  · rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  · have hq : ntfnQueueOf z = q := by simp [ntfnQueueOf, hobj, Ntfn.ntfnQueue]
    rw [hq] at h1 h2
    refine xcn_tail (Inv := CsInvX aag n) (fun _ _ h => ⟨h.1, h.2.1⟩) (fun u rest a b hI hA k1 k2 x hx y hy => ?_)
      hpres hI hA h1 h2 hx1 hy1
    obtain ⟨hp, xa, qa, ka, -, na, ma⟩ := k1.2.2.2 u (List.mem_cons_self ..)
    obtain ⟨-, xb, qb, kb, -, nb, mb⟩ := k2.2.2.2 u (List.mem_cons_self ..)
    have e : xa = xb := by
      have e1 := xix_kheap_eq hI hA (Or.inl hp : aag.canRead u ∨ aag.canAffect l u)
      rw [ka, kb] at e1
      exact KernelObject.tcb.inj (Option.some.inj e1)
    subst e
    have r := removeAndRestartNtfn_rr hI hA k1.1 k1.2.1 hp ka kb na nb ma mb hx hy
    exact ⟨r.1, r.2.1⟩
  · rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩

end

end Fl4Proofs.P4
