/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, `fast_finalise` of a final cap** (l4v `fast_finalise_reads_respects`): the `FfArm` hook of `ConfInvTop`.

* Endpoint: `cancelAllIpc_rr`.
* Notification: `schedContextMaybeUnbindNtfn`, `unbindMaybeNotification` (each two point updates, the pointer read from the readable notification), then `cancelAllSignals_rr`.
* Reply: no caller linked; a caller not blocked on a reply (`cancelIpc_reads_respects`); a caller blocked on a reply whose Reply object is on **no** scheduling context's stack (the unlink).

Premises (`FfCtx`, all unary, carried by `K`): **[P]** an observed slot's endpoint / notification / reply cap names a readable object; the loop invariants `CaInv` / `CsInv` of the queue, and their
preservation by one iteration. **[S]** (`ReplyFinPre`) the caller's Reply object is on no reply stack: the removal from a stack (`reply_remove` with the donation back) is not covered. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfCancelIpc
import Fl4ProofsA64.P4.ConfInvFinCap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- **`sched_context_maybe_unbind_ntfn`** of a readable notification. -/
theorem maybeUnbindSc_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {n : ObjRef}
    (hn : aag.canRead n) {z : Notification} (hs : s.kheap n = some (.notification z)) (ht : t.kheap n = some (.notification z))
    {x y : Unit × State DetExt} (hx : x ∈ ((schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold schedContextMaybeUnbindNtfn at hx hy
  rw [nd_bind_one (getNtfnSc_eqAD hs)] at hx
  rw [nd_bind_one (getNtfnSc_eqAD ht)] at hy
  cases hsc : z.ntfnSc with
  | none =>
    rw [hsc] at hx hy
    have ex : x = ((), s) := hx
    have ey : y = ((), t) := hy
    rw [ex, ey]
    exact ⟨hI, hA⟩
  | some sc =>
    rw [hsc] at hx hy
    obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨⟨v1, t1⟩, g1, g2⟩ := bind_mem hy
    obtain ⟨a, ha, e1⟩ := setNtfnSc_mem h1
    obtain ⟨b, hb, e1'⟩ := setNtfnSc_mem g1
    have es1 : s1 = updHeap s n (.notification { a with ntfnSc := none }) := (Prod.mk.inj e1).2
    have et1 : t1 = updHeap t n (.notification { b with ntfnSc := none }) := (Prod.mk.inj e1').2
    subst es1 et1
    have W1 := write2_equiv hI hA n (NonArch.notification { a with ntfnSc := none }) (NonArch.notification { b with ntfnSc := none }) fun h => by
      have e := kheap_eq_of_obs hI hA h
      rw [ha, hb] at e
      simp only [Option.some.injEq, KernelObject.notification.injEq] at e
      rw [e]
    unfold setScObjRef at h2 g2
    obtain ⟨c, k, hc, e2⟩ := updateSchedContext_mem h2
    obtain ⟨c', k', hc', e2'⟩ := updateSchedContext_mem g2
    rw [e2, e2']
    exact write2_equiv W1.1 W1.2 sc (NonArch.schedContext _ _) (NonArch.schedContext _ _) fun h => by
      have e := kheap_eq_of_obs W1.1 W1.2 h
      change (updHeap s n _).kheap sc = (updHeap t n _).kheap sc at e
      rw [hc, hc'] at e
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
      rw [e.1, e.2]

/-- **`unbind_maybe_notification`** of a readable notification. -/
theorem unbindMaybe_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {n : ObjRef}
    (hn : aag.canRead n) {x y : Unit × State DetExt} (hx : x ∈ ((unbindMaybeNotification n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((unbindMaybeNotification n : SMonad DetExt Unit) t).1) {z : Notification} (hs : s.kheap n = some (.notification z))
    (ht : t.kheap n = some (.notification z)) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold unbindMaybeNotification at hx hy
  rw [nd_bind_one (getNtfnObjRef_eqAD hs _)] at hx
  rw [nd_bind_one (getNtfnObjRef_eqAD ht _)] at hy
  cases hb : z.ntfnBoundTcb with
  | none =>
    rw [hb] at hx hy
    have ex : x = ((), s) := hx
    have ey : y = ((), t) := hy
    rw [ex, ey]
    exact ⟨hI, hA⟩
  | some u =>
    rw [hb] at hx hy
    obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨⟨v1, t1⟩, g1, g2⟩ := bind_mem hy
    obtain ⟨a, ha, e1⟩ := setNtfnBound_mem h1
    obtain ⟨b, hb', e1'⟩ := setNtfnBound_mem g1
    have es1 : s1 = updHeap s n (.notification { a with ntfnBoundTcb := none }) := (Prod.mk.inj e1).2
    have et1 : t1 = updHeap t n (.notification { b with ntfnBoundTcb := none }) := (Prod.mk.inj e1').2
    subst es1 et1
    have W1 := write2_equiv hI hA n (NonArch.notification { a with ntfnBoundTcb := none }) (NonArch.notification { b with ntfnBoundTcb := none }) fun h => by
      have e := kheap_eq_of_obs hI hA h
      rw [ha, hb'] at e
      simp only [Option.some.injEq, KernelObject.notification.injEq] at e
      rw [e]
    unfold setTcbObjRef at h2 g2
    obtain ⟨c, hc, e2⟩ := threadSet_memT h2
    obtain ⟨c', hc', e2'⟩ := threadSet_memT g2
    rw [e2, e2']
    exact write2_equiv W1.1 W1.2 u (NonArch.tcb _) (NonArch.tcb _) fun h => by
      have e := kheap_eq_of_obs W1.1 W1.2 h
      change (updHeap s n _).kheap u = (updHeap t n _).kheap u at e
      rw [hc, hc'] at e
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
      rw [e]

/-- The final Reply cap: its Reply object is readable and either unlinked, or linked to a readable caller that is not blocked on a reply (and `cancelIpc` is covered), or blocked on a Reply object that is on
no reply stack ([S]). -/
def ReplyFinPre (aag : PASA L) (r : ObjRef) (σ : State DetExt) : Prop :=
  aag.canRead r ∧ ∃ y, σ.kheap r = some (.reply y) ∧ (y.replyTcb = none ∨ ∃ tp x, y.replyTcb = some tp ∧ aag.canRead tp ∧ σ.kheap tp = some (.tcb x) ∧
    ((∀ r', x.tcbState ≠ .blockedOnReply r') → CancelPre aag tp σ) ∧
    ∀ r', x.tcbState = .blockedOnReply r' → ∃ y', σ.kheap r' = some (.reply y') ∧ y'.replyTcb = some tp ∧
      ∀ q c k, σ.kheap q = some (.schedContext c k) → r' ∉ c.scReplies)

theorem replyRemove_unbound_eq {σ : State DetExt} {d r : ObjRef} {y : Reply} {x : Tcb} (hy : σ.kheap r = some (.reply y)) (hb : y.replyTcb = some d)
    (hx : σ.kheap d = some (.tcb x)) (hst : x.tcbState = .blockedOnReply r) (hu : ∀ q c k, σ.kheap q = some (.schedContext c k) → r ∉ c.scReplies) :
    replyRemove (Z := DetExt) d r σ = ({((), unlinkStep σ d r)}, False) := by
  unfold replyRemove
  rw [nd_bind_one (getReply_eq hy), nd_bind_one (assert_true hb σ),
    nd_bind_one (show NonDet.gets (scWithReply r) σ = ({(none, σ)}, False) by rw [← scWithReply_none' hu]; rfl)]
  dsimp only
  show replyUnlinkTcb (Z := DetExt) d r σ = _
  rw [replyUnlinkTcb_reply_eq hy hb hx hst, stsAct_unsched (ts := .inactive) (Or.inl rfl), unlinkStep_facts hy hx]

/-- **The final Reply arm of `fast_finalise`.** -/
theorem ffReply_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {r : ObjRef} {rs : CapRights}
    (ps : ReplyFinPre aag r s) (pt : ReplyFinPre aag r t) {x y : Unit × State DetExt} (hx : x ∈ ((fastFinalise (.replyCap r rs) true : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fastFinalise (.replyCap r rs) true : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hr, ys, hys, cs⟩ := ps
  obtain ⟨-, yt, hyt, ct⟩ := pt
  have e := kheap_eq_of_obs hI hA (Or.inl hr : aag.canRead r ∨ aag.canAffect l r)
  rw [hys, hyt] at e
  obtain rfl : ys = yt := KernelObject.reply.inj (Option.some.inj e)
  unfold fastFinalise at hx hy
  have hx1 : x ∈ ((getReplyTcb r >>= fun tptr => (match tptr with
      | none => pure ()
      | some tp => getThreadState tp >>= fun st => match st with
        | .blockedOnReply r' => replyRemove tp r'
        | _ => cancelIpc tp) : SMonad DetExt Unit) s).1 := by
    rcases when_memS hx with ⟨_, h⟩ | ⟨hc, _⟩
    · exact h
    · exact absurd rfl hc
  have hy1 : y ∈ ((getReplyTcb r >>= fun tptr => (match tptr with
      | none => pure ()
      | some tp => getThreadState tp >>= fun st => match st with
        | .blockedOnReply r' => replyRemove tp r'
        | _ => cancelIpc tp) : SMonad DetExt Unit) t).1 := by
    rcases when_memS hy with ⟨_, h⟩ | ⟨hc, _⟩
    · exact h
    · exact absurd rfl hc
  rw [nd_bind_one (getReplyTcb_eq hys)] at hx1
  rw [nd_bind_one (getReplyTcb_eq hyt)] at hy1
  rcases cs with hnone | ⟨tp, xs, htp, htr, hxs, cps, bs⟩
  · rw [hnone] at hx1 hy1
    have ex : x = ((), s) := hx1
    have ey : y = ((), t) := hy1
    rw [ex, ey]
    exact ⟨hI, hA⟩
  rcases ct with hnone | ⟨tp', xt, htp', -, hxt, cpt, bt⟩
  · rw [htp] at hnone; cases hnone
  obtain rfl : tp = tp' := Option.some.inj (htp.symm.trans htp')
  have et := kheap_eq_of_obs hI hA (Or.inl htr : aag.canRead tp ∨ aag.canAffect l tp)
  rw [hxs, hxt] at et
  obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj et)
  rw [htp] at hx1 hy1
  simp only at hx1 hy1
  rw [nd_bind_one (getThreadState_eq hxs)] at hx1
  rw [nd_bind_one (getThreadState_eq hxt)] at hy1
  by_cases hbl : ∃ r', xs.tcbState = .blockedOnReply r'
  · obtain ⟨r', hst⟩ := hbl
    obtain ⟨ya, hya, hba, hua⟩ := bs r' hst
    obtain ⟨yb, hyb, hbb, hub⟩ := bt r' hst
    rw [hst] at hx1 hy1
    simp only at hx1 hy1
    rw [replyRemove_unbound_eq hya hba hxs hst hua] at hx1
    rw [replyRemove_unbound_eq hyb hbb hxt hst hub] at hy1
    obtain rfl := Set.mem_singleton_iff.mp hx1
    obtain rfl := Set.mem_singleton_iff.mp hy1
    exact unlinkStep_equiv hI hA hya hyb hxs hxt
  · have hne : ∀ r', xs.tcbState ≠ .blockedOnReply r' := fun r' h => hbl ⟨r', h⟩
    have hx2 : x ∈ ((cancelIpc tp : SMonad DetExt Unit) s).1 := by
      revert hx1; cases h : xs.tcbState <;> first | exact id | exact absurd h (hne _)
    have hy2 : y ∈ ((cancelIpc tp : SMonad DetExt Unit) t).1 := by
      revert hy1; cases h : xs.tcbState <;> first | exact id | exact absurd h (hne _)
    exact (cancelIpc_reads_respects aag l tp htr s t hI hA (cps hne) (cpt hne) x hx2 y hy2).2

/-- **The unary premises of `FfArm`**, carried by `K` ([P]; the reply clause includes the [S] of `ReplyFinPre`). -/
structure FfCtx (aag : PASA L) (K : State DetExt → Prop) : Prop where
  ep : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.canRead q.1 →
    aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CaInv aag r σ z.epQueue
  epStep : ∀ e u rest (σ : State DetExt), CaInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1, CaInv aag e y.2 rest
  ntfn : ∀ σ, K σ → ∀ q n b rs, capsOfState σ q = some (.notificationCap n b rs) → aag.canRead q.1 →
    aag.canRead n ∧ ∃ z, σ.kheap n = some (.notification z) ∧
      (∀ a ∈ ((schedContextMaybeUnbindNtfn n : SMonad DetExt Unit) σ).1, ∃ z1, a.2.kheap n = some (.notification z1) ∧
        ∀ b ∈ ((unbindMaybeNotification n : SMonad DetExt Unit) a.2).1, ∃ z2, b.2.kheap n = some (.notification z2) ∧ CsInv aag n b.2 (ntfnQueueOf z2))
  ntfnStep : ∀ n u rest (σ : State DetExt), CsInv aag n σ (u :: rest) → ∀ y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1, CsInv aag n y.2 rest
  reply : ∀ σ, K σ → ∀ q r rs, capsOfState σ q = some (.replyCap r rs) → aag.canRead q.1 → ReplyFinPre aag r σ

/-- **`FfArm` is a theorem** under `FfCtx`. -/
theorem ffArm_of {aag : PASA L} {l : L} {K : State DetExt → Prop} (c : FfCtx aag K) : FfArm aag l K := by
  intro s t cap q hI hA _ _ ks kt hq hcap _ x hx y hy
  have hcapt : capsOfState t q = some cap := by
    have e0 := kheap_eq_of_obs hI hA (Or.inl hq : aag.canRead q.1 ∨ aag.canAffect l q.1)
    have e1 : capsOfState t q = capsOfState s q := by unfold capsOfState; rw [e0]
    rw [e1]; exact hcap
  cases cap with
  | nullCap =>
    have ex : x = ((), s) := hx
    have ey : y = ((), t) := hy
    rw [ex, ey]
    exact ⟨hI, hA⟩
  | replyCap r rs => exact ffReply_rr aag l hI hA (c.reply s ks q r rs hcap hq) (c.reply t kt q r rs hcapt hq) hx hy
  | endpointCap r b g =>
    obtain ⟨hr, z, hz, hinv⟩ := c.ep s ks q r b g hcap hq
    obtain ⟨-, z', hz', hinv'⟩ := c.ep t kt q r b g hcapt hq
    have e2 := kheap_eq_of_obs hI hA (Or.inl hr : aag.canRead r ∨ aag.canAffect l r)
    rw [hz, hz'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    have hx1 : x ∈ ((cancelAllIpc r : SMonad DetExt Unit) s).1 := by
      rcases when_memS hx with ⟨_, h⟩ | ⟨hc, _⟩
      · exact h
      · exact absurd rfl hc
    have hy1 : y ∈ ((cancelAllIpc r : SMonad DetExt Unit) t).1 := by
      rcases when_memS hy with ⟨_, h⟩ | ⟨hc, _⟩
      · exact h
      · exact absurd rfl hc
    have key := cancelAllIpc_rr aag l hI hA hr hz hz' hinv hinv' (c.epStep r) hx1 hy1
    exact ⟨key.1, key.2.1⟩
  | notificationCap n b rs =>
    obtain ⟨hn, z, hz, hinv⟩ := c.ntfn s ks q n b rs hcap hq
    obtain ⟨-, z', hz', hinv'⟩ := c.ntfn t kt q n b rs hcapt hq
    have same : ∀ {s t : State DetExt} {a a' : Notification}, ReadsEquiv aag s t → AffectsEquiv aag l s t → s.kheap n = some (.notification a) →
        t.kheap n = some (.notification a') → a = a' := fun hI hA h h' => by
      have e := kheap_eq_of_obs hI hA (Or.inl hn : aag.canRead n ∨ aag.canAffect l n)
      rw [h, h'] at e
      exact KernelObject.notification.inj (Option.some.inj e)
    obtain rfl := same hI hA hz hz'
    have hx1 : x ∈ ((schedContextMaybeUnbindNtfn n >>= fun _ => unbindMaybeNotification n >>= fun _ => cancelAllSignals n : SMonad DetExt Unit) s).1 := by
      rcases when_memS hx with ⟨_, h⟩ | ⟨hc, _⟩
      · exact h
      · exact absurd rfl hc
    have hy1 : y ∈ ((schedContextMaybeUnbindNtfn n >>= fun _ => unbindMaybeNotification n >>= fun _ => cancelAllSignals n : SMonad DetExt Unit) t).1 := by
      rcases when_memS hy with ⟨_, h⟩ | ⟨hc, _⟩
      · exact h
      · exact absurd rfl hc
    obtain ⟨a, ha, hx2⟩ := bind_mem hx1
    obtain ⟨a', ha', hy2⟩ := bind_mem hy1
    obtain ⟨I1, A1⟩ := maybeUnbindSc_rr aag l hI hA hn hz hz' ha ha'
    obtain ⟨z1, h1, k1⟩ := hinv a ha
    obtain ⟨z1', h1', k1'⟩ := hinv' a' ha'
    obtain rfl := same I1 A1 h1 h1'
    obtain ⟨b1, hb1, hx3⟩ := bind_mem hx2
    obtain ⟨b1', hb1', hy3⟩ := bind_mem hy2
    obtain ⟨I2, A2⟩ := unbindMaybe_rr aag l I1 A1 hn hb1 hb1' h1 h1'
    obtain ⟨z2, h2, k2⟩ := k1 b1 hb1
    obtain ⟨z2', h2', k2'⟩ := k1' b1' hb1'
    obtain rfl := same I2 A2 h2 h2'
    have key := cancelAllSignals_rr aag l I2 A2 h2 h2' k2 k2' (c.ntfnStep n) hx3 hy3
    exact ⟨key.1, key.2.1⟩
  | _ => exact (show False from by unfold fastFinalise at hx; exact hx).elim

end

end Fl4ProofsA64.P4
