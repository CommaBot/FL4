/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 1b, `cancelBadgedSends`** (l4v `cancel_badged_sends_reads_respects`).

For a readable endpoint `e` and every thread `u` of its queue (readable, `CancelEpPre u e σ`), `removeAndRestartBadgedThread u e b` reads the thread's state (equal in both runs: `tcb_same`) and either
does nothing (another badge) or dequeues the thread (`tcbEpDequeue`) and runs `restartThreadIfNoFault` (the same pattern as `rae_ep_rr`). The loop is `mapMx_rr` with `CaInv` (the `CancelEpPre` disjunct), then `rescheduleRequired_rr`.
-/
import Fl4ProofsA64.P4.ConfInvCancelAll

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **One `removeAndRestartBadgedThread` step**, without `NoSwitch`: the badge test reads the (equal) TCB, the matching branch is `rae_ep_rr`'s dequeue and restart. -/
theorem rab_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t e : ObjRef} {b : Badge} (hp : aag.canRead t) (hpre : CancelEpPre t e s) (hpre' : CancelEpPre t e s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartBadgedThread t e b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartBadgedThread t e b : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := hpre
  obtain ⟨xs', z', hk', hst', hke', hq'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  unfold removeAndRestartBadgedThread at hx hy
  rw [nd_bind_one (getThreadState_eq hk)] at hx
  rw [nd_bind_one (getThreadState_eq hk')] at hy
  unfold NonDet.when at hx hy
  by_cases hb : blockingIpcBadge xs.tcbState = b
  · rw [if_pos hb] at hx hy
    rw [nd_bind_one (tcbEpDequeue_eq hke hq)] at hx
    rw [nd_bind_one (tcbEpDequeue_eq hke' hq')] at hy
    have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
    have w := write2_equiv hI hA e (NonArch.endpoint (epDeq z t)) (NonArch.endpoint (epDeq z' t)) (fun hobs => by
      have e2 := kheap_eq_of_obs hI hA hobs
      rw [hke, hke'] at e2
      obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
      rfl)
    have k1 : (updK s e (.endpoint (epDeq z t))).kheap t = some (.tcb xs) := by
      rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
    have k1' : (updK s' e (.endpoint (epDeq z' t))).kheap t = some (.tcb xs) := by
      rw [updK_kheap, Function.update_of_ne het.symm]; exact hk'
    exact restartThreadIfNoFault_rr aag l w.1 w.2 (fun q hq => hs q hq)
      (hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)) hp k1 k1' hx hy
  · rw [if_neg hb] at hx hy
    have ex : x = ((), s) := pure_mem hx
    have ey : y = ((), s') := pure_mem hy
    rw [ex, ey]
    exact ⟨hI, hA, hs, fun q hq => hs q (hI.schedulerAction.trans hq)⟩

/-- **The loop invariant of `cancelBadgedSends`** ([S] `SwOk`, [P] `TcbOk`), and for every thread still in the list: readable and queued on `e` as `CancelEpPre` says. -/
def CbInv (aag : PASA L) (e : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOk aag σ ∧ TcbOk aag σ ∧ us.Nodup ∧ ∀ u ∈ us, aag.canRead u ∧ CancelEpPre u e σ

theorem cancelBadged_step (aag : PASA L) (l : L) (e : ObjRef) (b : Badge)
    (hpres : ∀ u rest (σ : State DetExt), CbInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) σ).1, CbInv aag e y.2 rest) :
    ∀ u rest (s s' : State DetExt), ReadsEquiv aag s s' → AffectsEquiv aag l s s' → CbInv aag e s (u :: rest) → CbInv aag e s' (u :: rest) →
      ∀ x ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) s).1, ∀ y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) s').1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CbInv aag e x.2 rest ∧ CbInv aag e y.2 rest := by
  intro u rest s s' hI hA h1 h2 x hx y hy
  have key := rab_rr aag l hI hA h1.1 h1.2.1 (h1.2.2.2 u (List.mem_cons_self ..)).1 (h1.2.2.2 u (List.mem_cons_self ..)).2
    (h2.2.2.2 u (List.mem_cons_self ..)).2 hx hy
  exact ⟨key.1, key.2.1, hpres u rest s h1 x hx, hpres u rest s' h2 y hy⟩

/-- **`cancelBadgedSends` of a readable endpoint, without `NoSwitch`**: for a send queue the loop (`mapMx_rr` with `CbInv`) and then `rescheduleRequired_rr`; any other endpoint state does nothing. `hpres` [P] (unary, E1's invariant bucket): one iteration keeps `CbInv` for the rest of the queue. -/
theorem cancelBadgedSends_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {e : ObjRef} {b : Badge}
    {z : Endpoint} (hke : s.kheap e = some (.endpoint z)) (hke' : s'.kheap e = some (.endpoint z))
    (h1 : SwOk aag s ∧ TcbOk aag s) (h2 : SwOk aag s' ∧ TcbOk aag s')
    (hq1 : CbInv aag e s z.epQueue) (hq2 : CbInv aag e s' z.epQueue)
    (hpres : ∀ u rest (σ : State DetExt), CbInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartBadgedThread u e b : SMonad DetExt Unit) σ).1, CbInv aag e y.2 rest)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelBadgedSends e b : SMonad DetExt Unit) s).1) (hy : y ∈ ((cancelBadgedSends e b : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 ∧ TcbOk aag x.2 ∧ TcbOk aag y.2 := by
  unfold cancelBadgedSends at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨c, hc, hy1⟩ := bind_mem hy
  rw [getEndpoint_eq hke] at ha
  rw [getEndpoint_eq hke'] at hc
  have ea := Set.mem_singleton_iff.mp ha
  have eb := Set.mem_singleton_iff.mp hc
  rw [ea] at hx1
  rw [eb] at hy1
  cases z with
  | idleEP | recvEP q =>
    all_goals
      have ex : x = ((), s) := pure_mem hx1
      have ey : y = ((), s') := pure_mem hy1
      rw [ex, ey]
      exact ⟨hI, hA, h1.1, h2.1, h1.2, h2.2⟩
  | sendEP q =>
    obtain ⟨m, hm, hx3⟩ := bind_mem hx1
    obtain ⟨m', hm', hy3⟩ := bind_mem hy1
    obtain ⟨r1, r2, r3, r4⟩ := mapMx_rr aag l (f := fun t => removeAndRestartBadgedThread t e b) (CbInv aag e)
      (cancelBadged_step aag l e b hpres) q s s' hI hA hq1 hq2 m hm m' hm'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := rescheduleRequired_rr aag l r1 r2 r3.1
      (fun p xx sc hsa hk hsc => (r3.2.1 p xx sc hk hsc).1 (r3.1 p hsa)) hx3 hy3
    have sx : SwOk aag x.2 := fun p hp => by rw [q5] at hp; cases hp
    have sy : SwOk aag y.2 := fun p hp => by rw [q6] at hp; cases hp
    exact ⟨q1, q2, sx, sy, r3.2.1.of_kheap q3, r4.2.1.of_kheap q4⟩

end

end Fl4ProofsA64.P4
