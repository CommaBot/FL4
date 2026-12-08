/-
P4 (DESIGN.md §9), confidentiality **C4, `removeAndRestartEpQueuedThread`** (the per-thread step of `cancelAllIpc`, l4v `cancel_all_ipc_reads_respects`).

For a readable thread `t` queued on the endpoint `e` (the endpoint's queue lists it and its state names `e`), `removeAndRestartEpQueuedThread t e` dequeues it (`tcbEpDequeue`), when it is
receiving with a Reply object unlinks that object (`replyUnlinkTcb`: the object's `replyTcb := none`, the thread `Inactive`) and runs `restartThreadIfNoFault t` (`restartThreadIfNoFault_rr`).
The writes are the endpoint (equal when observed), the Reply object (readable by `recvReplyLabel`, equal) and the thread's TCB (equal): the same pattern as `cancelIpc_ep_reads_respects` /
`cancelIpc_rcv_reads_respects` with the tail `restartThreadIfNoFault_rr`, which needs `SwOk` and `TcbOk` and not `NoSwitch`.
-/
import Fl4ProofsA64.P4.ConfInvRestart
import Fl4ProofsA64.P4.ConfCancelReply
import Fl4ProofsA64.P4.ConfCancelIpc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem rae_ep_prefix {σ : State DetExt} {t e : ObjRef} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (updK σ e (.endpoint (epDeq z t))) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hk1 : (updK σ e (.endpoint (epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (tcbEpDequeue_eq hke hq), nd_bind_one (getThreadState_eq hk1)]
  have hro : (if isBlockedOnReceive x.tcbState then replyObject x.tcbState else none) = none := by
    rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩
    · rw [if_neg]
      rintro ⟨a, b, c, h⟩
      rw [hs] at h; cases h
    · rw [hs]; simp [replyObject]
  first | rw [hro] | simp only [hro]
  rw [nd_pure_bind']
  simp only [NonDet.maybeM]
  erw [nd_pure_bind']

theorem rae_rcv_prefix {σ : State DetExt} {t e r : ObjRef} {x : Tcb} {z : Endpoint} {xr : Reply} {d : ReceiverPayload}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReceive e (some r) d) (hke : σ.kheap e = some (.endpoint z))
    (hq : t ∈ z.epQueue) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (stsAct (updK (updK (updK σ e (.endpoint (epDeq z t))) r
      (.reply { xr with replyTcb := none })) t (.tcb { x with tcbState := .inactive })) t) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have hk1 : (updK σ e (.endpoint (epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  have hkr1 : (updK σ e (.endpoint (epDeq z t))).kheap r = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre]; exact hkr
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (tcbEpDequeue_eq hke hq), nd_bind_one (getThreadState_eq hk1)]
  have hro : (if isBlockedOnReceive x.tcbState then replyObject x.tcbState else none) = some r := by
    rw [if_pos ⟨e, some r, d, hs⟩, hs]; rfl
  first | rw [hro] | simp only [hro]
  rw [nd_pure_bind']
  simp only [NonDet.maybeM]
  rw [nd_bind_one (replyUnlinkTcb_eqD hkr1 hback hk1 hs)]

/-- **`removeAndRestartEpQueuedThread` of a thread queued on an endpoint without a Reply object**, without `NoSwitch`. -/
theorem rae_ep_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t e : ObjRef} (hp : aag.canRead t) (hpre : CancelEpPre t e s) (hpre' : CancelEpPre t e s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := hpre
  obtain ⟨xs', z', hk', hst', hke', hq'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  rw [rae_ep_prefix hk hst hke hq] at hx
  rw [rae_ep_prefix hk' hst' hke' hq'] at hy
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have het' : e ≠ t := het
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

/-- **`removeAndRestartEpQueuedThread` of a thread queued on an endpoint, receiving with a Reply object**, without `NoSwitch`. -/
theorem rae_rcv_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t e r : ObjRef} (hp : aag.canRead t) (hpre : PasRefined aag s ∧ CancelRcvPre t e r s)
    (hpre' : PasRefined aag s' ∧ CancelRcvPre t e r s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨hPR, xs, z, xr, d, hk, hst, hke, hq, hkr, hb⟩ := hpre
  obtain ⟨-, xs', z', xr', d', hk', hst', hke', hq', hkr', hb'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  rw [rae_rcv_prefix hk hst hke hq hkr hb] at hx
  rw [rae_rcv_prefix hk' hst' hke' hq' hkr' hb'] at hy
  have hrr : aag.canRead r := by
    have := hPR.recvReplyLabel t xs e r d hk hst
    show SubjectReads aag.policy aag.subject (aag.objAbs r)
    rw [← this]; exact hp
  have e3 := kheap_eq_of_obs hI hA (Or.inl hrr : aag.canRead r ∨ aag.canAffect l r)
  rw [hkr, hkr'] at e3
  obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj e3)
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ t := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have w1 := write2_equiv hI hA e (NonArch.endpoint (epDeq z t)) (NonArch.endpoint (epDeq z' t)) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)
  have w2 := write2_equiv w1.1 w1.2 r (NonArch.reply { xr with replyTcb := none }) (NonArch.reply { xr with replyTcb := none }) (fun _ => rfl)
  have w3 := write2_equiv w2.1 w2.2 t (NonArch.tcb { xs with tcbState := .inactive }) (NonArch.tcb { xs with tcbState := .inactive }) (fun _ => rfl)
  have hns : ∀ σ' : State DetExt, ¬ schedulable t (updK σ' t (.tcb { xs with tcbState := .inactive })) = true := fun σ' h => by
    have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 { xs with tcbState := .inactive } (by rw [updK_kheap, Function.update_self])
    cases this
  have w4 := And.intro (ReadsEquiv.stsAct_equiv w3.1 (hns _) (hns _)) (AffectsEquiv.stsAct_equiv w3.1 w3.2 (hns _) (hns _))
  have kS : ∀ σ' : State DetExt, (stsAct (updK σ' t (.tcb { xs with tcbState := .inactive })) t).kheap t =
      some (.tcb { xs with tcbState := .inactive }) := fun _ => by rw [stsAct_kheapD, updK_kheap, Function.update_self]
  have hsw : ∀ σ' : State DetExt, SwOk aag σ' → SwOk aag (stsAct (updK σ' t (.tcb { xs with tcbState := .inactive })) t) :=
    fun σ' h => stsAct_swOk (σ := updK σ' t _) (fun q hq => h q hq) t
  have hP3 : TcbOk aag (updK (updK (updK s e (.endpoint (epDeq z t))) r (.reply { xr with replyTcb := none })) t (.tcb { xs with tcbState := .inactive })) := by
    have h1 : TcbOk aag (updK s e (.endpoint (epDeq z t))) := hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)
    have h2 : TcbOk aag (updK (updK s e (.endpoint (epDeq z t))) r (.reply { xr with replyTcb := none })) :=
      h1.upd_other (fun c n h => by
        rw [updK_kheap, Function.update_of_ne hre, hkr] at h; cases h) (fun x h => by cases h)
    exact h2.upd_tcb (x := xs) (by rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne het.symm]; exact hk) rfl
  exact restartThreadIfNoFault_rr aag l w4.1 w4.2 (hsw _ (fun q hq => hs q hq))
    (hP3.of_kheap (stsAct_kheapD t)) hp (kS _) (kS _) hx hy

/-! ### The ntfn step -/

theorem rae_ntfn_prefix {σ : State DetExt} {t n : ObjRef} {y : Notification} (hkn : σ.kheap n = some (.notification y))
    (hq : t ∈ ntfnQueueOf y) :
    removeAndRestartNtfnQueuedThread (Z := DetExt) t n σ = restartCore t (updK σ n (.notification (deqN t y))) := by
  unfold removeAndRestartNtfnQueuedThread
  rw [nd_bind_one (tcbNtfnDequeue_eq hkn hq)]
  rfl

/-- **`removeAndRestartNtfnQueuedThread` of a thread queued on a notification**, without `NoSwitch`. -/
theorem rae_ntfn_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : SwOk aag s) (hP : TcbOk aag s) {t n : ObjRef} (hp : aag.canRead t) (hpre : CancelNtfnPre t n s) (hpre' : CancelNtfnPre t n s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartNtfnQueuedThread t n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartNtfnQueuedThread t n : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  obtain ⟨xs, z, hk, hst, hkn, hq⟩ := hpre
  obtain ⟨xs', z', hk', hst', hkn', hq'⟩ := hpre'
  obtain rfl : xs = xs' := tcb_same hI hA hp hk hk'
  rw [rae_ntfn_prefix hkn hq] at hx
  rw [rae_ntfn_prefix hkn' hq'] at hy
  have hnt : n ≠ t := fun c => by subst c; rw [hk] at hkn; cases hkn
  have w := write2_equiv hI hA n (NonArch.notification (deqN t z)) (NonArch.notification (deqN t z')) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hkn, hkn'] at e2
    obtain rfl : z = z' := KernelObject.notification.inj (Option.some.inj e2)
    rfl)
  have k1 : (updK s n (.notification (deqN t z))).kheap t = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hk
  have k1' : (updK s' n (.notification (deqN t z'))).kheap t = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hk'
  exact restartCore_rr aag l w.1 w.2 (fun q hq => hs q hq)
    (hP.upd_other (fun c m h => by rw [hkn] at h; cases h) (fun x h => by cases h)) hp k1 k1' hx hy

/-! ### The loop -/

/-- **A relational loop**: if one step of `f` keeps the relation and the loop invariant `Inv` (for the rest of the list), so does `mapMx f`. -/
theorem mapMx_rr {α : Type} (aag : PASA L) (l : L) {f : α → SMonad DetExt Unit} (Inv : State DetExt → List α → Prop)
    (step : ∀ u rest (s s' : State DetExt), ReadsEquiv aag s s' → AffectsEquiv aag l s s' → Inv s (u :: rest) → Inv s' (u :: rest) →
      ∀ x ∈ (f u s).1, ∀ y ∈ (f u s').1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ Inv x.2 rest ∧ Inv y.2 rest) :
    ∀ (us : List α) (s s' : State DetExt), ReadsEquiv aag s s' → AffectsEquiv aag l s s' → Inv s us → Inv s' us →
      ∀ x ∈ ((NonDet.mapMx f us : SMonad DetExt Unit) s).1, ∀ y ∈ ((NonDet.mapMx f us : SMonad DetExt Unit) s').1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ Inv x.2 [] ∧ Inv y.2 [] := by
  intro us
  induction us with
  | nil =>
    intro s s' hI hA h1 h2 x hx y hy
    have ex : x = ((), s) := pure_mem (show x ∈ ((Pure.pure () : SMonad DetExt Unit) s).1 from hx)
    have ey : y = ((), s') := pure_mem (show y ∈ ((Pure.pure () : SMonad DetExt Unit) s').1 from hy)
    rw [ex, ey]
    exact ⟨hI, hA, h1, h2⟩
  | cons u rest ih =>
    intro s s' hI hA h1 h2 x hx y hy
    obtain ⟨a, ha, hx2⟩ := bind_mem (show x ∈ ((f u >>= fun _ => (NonDet.mapMx f rest : SMonad DetExt Unit)) s).1 from hx)
    obtain ⟨b, hb, hy2⟩ := bind_mem (show y ∈ ((f u >>= fun _ => (NonDet.mapMx f rest : SMonad DetExt Unit)) s').1 from hy)
    obtain ⟨r1, r2, r3, r4⟩ := step u rest s s' hI hA h1 h2 a ha b hb
    exact ih a.2 b.2 r1 r2 r3 r4 x hx2 y hy2

/-- **The loop invariant of `cancelAllIpc`** ([S] `SwOk`, [P] `TcbOk`), and for every thread still in the list: it is readable and queued on `e` as `CancelEpPre`/`CancelRcvPre` say. -/
def CaInv (aag : PASA L) (e : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOk aag σ ∧ TcbOk aag σ ∧ ∀ u ∈ us, aag.canRead u ∧ (CancelEpPre u e σ ∨ ∃ r, PasRefined aag σ ∧ CancelRcvPre u e r σ)

/-- **One iteration of `cancelAllIpc`**: the two runs stay related, the invariant holds for the rest of the list. `hpres` [P] (unary, E1's invariant bucket): one iteration keeps `CaInv` for the rest of the list. -/
theorem cancelAll_step (aag : PASA L) (l : L) (e : ObjRef)
    (hpres : ∀ u rest (σ : State DetExt), CaInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1, CaInv aag e y.2 rest) :
    ∀ u rest (s s' : State DetExt), ReadsEquiv aag s s' → AffectsEquiv aag l s s' → CaInv aag e s (u :: rest) → CaInv aag e s' (u :: rest) →
      ∀ x ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) s).1, ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) s').1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CaInv aag e x.2 rest ∧ CaInv aag e y.2 rest := by
  intro u rest s s' hI hA h1 h2 x hx y hy
  have hp : aag.canRead u := (h1.2.2 u (List.mem_cons_self ..)).1
  have hpre := (h1.2.2 u (List.mem_cons_self ..)).2
  have hpre' := (h2.2.2 u (List.mem_cons_self ..)).2
  have key : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
    rcases hpre with hp1 | ⟨r, hP1, hp1⟩ <;> rcases hpre' with hp2 | ⟨r', hP2, hp2⟩
    · exact rae_ep_rr aag l hI hA h1.1 h1.2.1 hp hp1 hp2 hx hy
    · obtain ⟨x1, z1, hk1, hs1, -⟩ := id hp1
      obtain ⟨x2, z2, xr2, d2, hk2, hs2, -⟩ := id hp2
      obtain rfl : x1 = x2 := tcb_same hI hA hp hk1 hk2
      rw [hs2] at hs1
      rcases hs1 with ⟨q, hq⟩ | ⟨d, hq⟩ <;> cases hq
    · obtain ⟨x1, z1, xr1, d1, hk1, hs1, -⟩ := id hp1
      obtain ⟨x2, z2, hk2, hs2, -⟩ := id hp2
      obtain rfl : x1 = x2 := tcb_same hI hA hp hk1 hk2
      rw [hs1] at hs2
      rcases hs2 with ⟨q, hq⟩ | ⟨d, hq⟩ <;> cases hq
    · obtain ⟨x1, z1, xr1, d1, hk1, hs1, hke1, -⟩ := id hp1
      obtain ⟨x2, z2, xr2, d2, hk2, hs2, hke2, -⟩ := id hp2
      obtain rfl : x1 = x2 := tcb_same hI hA hp hk1 hk2
      rw [hs1] at hs2
      obtain rfl : r = r' := by
        have := congrArg replyObject hs2
        simpa [replyObject] using this
      exact rae_rcv_rr aag l hI hA h1.1 h1.2.1 hp ⟨hP1, hp1⟩ ⟨hP2, hp2⟩ hx hy
  exact ⟨key.1, key.2.1, hpres u rest s h1 x hx, hpres u rest s' h2 y hy⟩

/-- **`cancelAllIpc` of a readable endpoint, without `NoSwitch`**: the loop (`mapMx_rr` with `CaInv`) and then `rescheduleRequired_rr`. `hpres` [P]: one iteration keeps `CaInv` for the rest of the queue (unary; E1's invariant bucket). -/
theorem cancelAllIpc_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {e : ObjRef}
    (he : aag.canRead e) {z : Endpoint} (hke : s.kheap e = some (.endpoint z)) (hke' : s'.kheap e = some (.endpoint z))
    (h1 : CaInv aag e s z.epQueue) (h2 : CaInv aag e s' z.epQueue)
    (hpres : ∀ u rest (σ : State DetExt), CaInv aag e σ (u :: rest) → ∀ y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1, CaInv aag e y.2 rest)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelAllIpc e : SMonad DetExt Unit) s).1) (hy : y ∈ ((cancelAllIpc e : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 ∧ TcbOk aag x.2 ∧ TcbOk aag y.2 := by
  unfold cancelAllIpc at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [getEndpoint_eq hke] at ha
  rw [getEndpoint_eq hke'] at hb
  have ea := Set.mem_singleton_iff.mp ha
  have eb := Set.mem_singleton_iff.mp hb
  rw [ea] at hx1
  rw [eb] at hy1
  cases z with
  | idleEP =>
    have ex : x = ((), s) := pure_mem hx1
    have ey : y = ((), s') := pure_mem hy1
    rw [ex, ey]
    exact ⟨hI, hA, h1.1, h2.1, h1.2.1, h2.2.1⟩
  | sendEP q | recvEP q =>
    obtain ⟨c, hc, hx2⟩ := bind_mem hx1
    obtain ⟨d, hd, hy2⟩ := bind_mem hy1
    have ec : c = (q, s) := pure_mem hc
    have fd : d = (q, s') := pure_mem hd
    rw [ec] at hx2
    rw [fd] at hy2
    obtain ⟨m, hm, hx3⟩ := bind_mem hx2
    obtain ⟨m', hm', hy3⟩ := bind_mem hy2
    obtain ⟨r1, r2, r3, r4⟩ := mapMx_rr aag l (f := fun t => removeAndRestartEpQueuedThread t e) (CaInv aag e)
      (cancelAll_step aag l e hpres) q s s' hI hA h1 h2 m hm m' hm'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := rescheduleRequired_rr aag l r1 r2 r3.1
      (fun p xx sc hsa hk hsc => (r3.2.1 p xx sc hk hsc).1 (r3.1 p hsa)) hx3 hy3
    have sx : SwOk aag x.2 := fun p hp => by rw [q5] at hp; cases hp
    have sy : SwOk aag y.2 := fun p hp => by rw [q6] at hp; cases hp
    exact ⟨q1, q2, sx, sy, r3.2.1.of_kheap q3, r4.2.1.of_kheap q4⟩

/-- **The loop invariant of `cancelAllSignals`**. -/
def CsInv (aag : PASA L) (n : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOk aag σ ∧ TcbOk aag σ ∧ ∀ u ∈ us, aag.canRead u ∧ CancelNtfnPre u n σ

theorem cancelAllSig_step (aag : PASA L) (l : L) (n : ObjRef)
    (hpres : ∀ u rest (σ : State DetExt), CsInv aag n σ (u :: rest) → ∀ y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1, CsInv aag n y.2 rest) :
    ∀ u rest (s s' : State DetExt), ReadsEquiv aag s s' → AffectsEquiv aag l s s' → CsInv aag n s (u :: rest) → CsInv aag n s' (u :: rest) →
      ∀ x ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) s).1, ∀ y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) s').1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CsInv aag n x.2 rest ∧ CsInv aag n y.2 rest := by
  intro u rest s s' hI hA h1 h2 x hx y hy
  have key := rae_ntfn_rr aag l hI hA h1.1 h1.2.1 (h1.2.2 u (List.mem_cons_self ..)).1 (h1.2.2 u (List.mem_cons_self ..)).2
    (h2.2.2 u (List.mem_cons_self ..)).2 hx hy
  exact ⟨key.1, key.2.1, hpres u rest s h1 x hx, hpres u rest s' h2 y hy⟩

/-- **`cancelAllSignals` of a notification, without `NoSwitch`**. `hpres` [P] as in `cancelAllIpc_rr`. -/
theorem cancelAllSignals_rr (aag : PASA L) (l : L) {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {n : ObjRef}
    {z : Notification} (hke : s.kheap n = some (.notification z)) (hke' : s'.kheap n = some (.notification z))
    (h1 : CsInv aag n s (ntfnQueueOf z)) (h2 : CsInv aag n s' (ntfnQueueOf z))
    (hpres : ∀ u rest (σ : State DetExt), CsInv aag n σ (u :: rest) → ∀ y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1, CsInv aag n y.2 rest)
    {x y : Unit × State DetExt} (hx : x ∈ ((cancelAllSignals n : SMonad DetExt Unit) s).1) (hy : y ∈ ((cancelAllSignals n : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 ∧ TcbOk aag x.2 ∧ TcbOk aag y.2 := by
  unfold cancelAllSignals at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [getNotification_eq hke] at ha
  rw [getNotification_eq hke'] at hb
  have ea := Set.mem_singleton_iff.mp ha
  have eb := Set.mem_singleton_iff.mp hb
  rw [ea] at hx1
  rw [eb] at hy1
  dsimp only at hx1 hy1
  rcases hobj : z.ntfnObj with _ | q | b
  · simp only [hobj] at hx1 hy1
    have ex : x = ((), s) := pure_mem hx1
    have ey : y = ((), s') := pure_mem hy1
    rw [ex, ey]
    exact ⟨hI, hA, h1.1, h2.1, h1.2.1, h2.2.1⟩
  · simp only [hobj] at hx1 hy1
    have hq : ntfnQueueOf z = q := by simp [ntfnQueueOf, hobj, Ntfn.ntfnQueue]
    rw [hq] at h1 h2
    obtain ⟨m, hm, hx3⟩ := bind_mem hx1
    obtain ⟨m', hm', hy3⟩ := bind_mem hy1
    obtain ⟨r1, r2, r3, r4⟩ := mapMx_rr aag l (f := fun t => removeAndRestartNtfnQueuedThread t n) (CsInv aag n)
      (cancelAllSig_step aag l n hpres) q s s' hI hA h1 h2 m hm m' hm'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := rescheduleRequired_rr aag l r1 r2 r3.1
      (fun p xx sc hsa hk hsc => (r3.2.1 p xx sc hk hsc).1 (r3.1 p hsa)) hx3 hy3
    have sx : SwOk aag x.2 := fun p hp => by rw [q5] at hp; cases hp
    have sy : SwOk aag y.2 := fun p hp => by rw [q6] at hp; cases hp
    exact ⟨q1, q2, sx, sy, r3.2.1.of_kheap q3, r4.2.1.of_kheap q4⟩
  · simp only [hobj] at hx1 hy1
    have ex : x = ((), s) := pure_mem hx1
    have ey : y = ((), s') := pure_mem hy1
    rw [ex, ey]
    exact ⟨hI, hA, h1.1, h2.1, h1.2.1, h2.2.1⟩

end

end Fl4ProofsA64.P4
