/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `cancelAllIpc` and `cancelAllSignals`** (l4v `cancel_all_ipc_reads_respects`,
`cancel_all_signals_reads_respects`; port of the A64 `ConfInvCancelAll`).

Each step dequeues a readable thread (and unlinks its Reply object when it receives with one) and restarts it (`ConfRestartX`); the loop is
`xcn_loop`, then `rescheduleRequired`. The loop premise `hpres` (one step keeps the loop invariant for the rest of the queue) is proved in
`ConfCancelKeepX`. Premises: `[S] SwOkX`, `ScRdX`, readable queued threads and Reply objects. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRestartX
import Fl4Proofs.P4.ConfIpcCancelX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xcn_ep_prefix {σ : State DetExt} {t e : ObjRef} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (updK σ e (.endpoint (cx_epDeq z t))) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hk1 : (updK σ e (.endpoint (cx_epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (cx_epDeq_run hke hq), nd_bind_one (getThreadState_eq hk1)]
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

/-- The state a receiver with a Reply object is restarted from. -/
def xcnRcv (σ : State DetExt) (t e r : ObjRef) (x : Tcb) (z : Endpoint) (xr : Reply) : State DetExt :=
  xbl_blockStep (updK (updK σ e (.endpoint (cx_epDeq z t))) r (.reply { xr with replyTcb := none })) t x .inactive

theorem xcn_rcv_prefix {σ : State DetExt} {t e r : ObjRef} {x : Tcb} {z : Endpoint} {xr : Reply} {d : ReceiverPayload}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbState = .blockedOnReceive e (some r) d) (hke : σ.kheap e = some (.endpoint z))
    (hq : t ∈ z.epQueue) (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) :
    removeAndRestartEpQueuedThread (Z := DetExt) t e σ = restartThreadIfNoFault t (xcnRcv σ t e r x z xr) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have hk1 : (updK σ e (.endpoint (cx_epDeq z t))).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  have hkr1 : (updK σ e (.endpoint (cx_epDeq z t))).kheap r = some (.reply xr) := by
    rw [updK_kheap, Function.update_of_ne hre]; exact hkr
  unfold removeAndRestartEpQueuedThread
  rw [nd_bind_one (cx_epDeq_run hke hq), nd_bind_one (getThreadState_eq hk1)]
  have hro : (if isBlockedOnReceive x.tcbState then replyObject x.tcbState else none) = some r := by
    rw [if_pos ⟨e, some r, d, hs⟩, hs]; rfl
  first | rw [hro] | simp only [hro]
  rw [nd_pure_bind']
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_replyUnlinkTcb hkr1 hback hk1 (Or.inr ⟨e, d, hs⟩))]
  rfl

/-- **The step of a queued thread without a Reply object**. -/
theorem xcn_ep_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hs : SwOkX aag s) (hP : ScRdX aag s) {t e : ObjRef} (hp : aag.canRead t) (hpre : CxEpPre t e s) (hpre' : CxEpPre t e s')
    {x y : Unit × State DetExt} (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := hpre
  obtain ⟨xs', z', hk', hst', hke', hq'⟩ := hpre'
  have ex : xs = xs' := by
    have e1 := xix_kheap_eq hI hA (Or.inl hp : aag.canRead t ∨ aag.canAffect l t)
    rw [hk, hk'] at e1
    exact KernelObject.tcb.inj (Option.some.inj e1)
  subst ex
  rw [xcn_ep_prefix hk hst hke hq] at hx
  rw [xcn_ep_prefix hk' hst' hke' hq'] at hy
  have het : t ≠ e := fun c => by rw [c, hke] at hk; cases hk
  have w := xbl_write2 hI hA e (a := .endpoint (cx_epDeq z t)) (b := .endpoint (cx_epDeq z' t)) trivial trivial (fun ho => by
    have e2 := xix_kheap_eq hI hA ho
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)
  have k : ∀ (σ : State DetExt) (o : KernelObject), σ.kheap t = some (.tcb xs) → (updK σ e o).kheap t = some (.tcb xs) :=
    fun σ o h => by rw [updK_kheap, Function.update_of_ne het]; exact h
  have rd : ScRdX aag (updK s e (.endpoint (cx_epDeq z t))) := hP.of_tcbs fun p y h => by
    rw [updK_kheap] at h
    by_cases hpe : p = e
    · rw [hpe, Function.update_self] at h; cases h
    · rw [Function.update_of_ne hpe] at h; exact ⟨y, h, rfl⟩
  exact restartThreadIfNoFault_rr w.1 w.2 (fun q hq => hs q hq) rd hp (k s _ hk) (k s' _ hk') hx hy

/-- **The step of a queued receiver with a Reply object**. -/
theorem xcn_rcv_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (hs : SwOkX aag s) (hP : ScRdX aag s) {t e r : ObjRef} (hp : aag.canRead t) (hrr : aag.canRead r) (hpre : CxRcvPre t e r s)
    (hpre' : CxRcvPre t e r s') {x y : Unit × State DetExt}
    (hx : x ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread t e : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  obtain ⟨xs, z, xr, d, hk, hst, hke, hq, hkr, hb⟩ := hpre
  obtain ⟨xs', z', xr', d', hk', hst', hke', hq', hkr', hb'⟩ := hpre'
  have ex : xs = xs' := by
    have e1 := xix_kheap_eq hI hA (Or.inl hp : aag.canRead t ∨ aag.canAffect l t)
    rw [hk, hk'] at e1
    exact KernelObject.tcb.inj (Option.some.inj e1)
  have er : xr = xr' := by
    have e1 := xix_kheap_eq hI hA (Or.inl hrr : aag.canRead r ∨ aag.canAffect l r)
    rw [hkr, hkr'] at e1
    exact KernelObject.reply.inj (Option.some.inj e1)
  subst ex er
  rw [xcn_rcv_prefix hk hst hke hq hkr hb] at hx
  rw [xcn_rcv_prefix hk' hst' hke' hq' hkr' hb'] at hy
  have het : t ≠ e := fun c => by rw [c, hke] at hk; cases hk
  have htr : t ≠ r := fun c => by rw [c, hkr] at hk; cases hk
  have hre : r ≠ e := fun c => by rw [c, hke] at hkr; cases hkr
  have w1 := xbl_write2 hI hA e (a := .endpoint (cx_epDeq z t)) (b := .endpoint (cx_epDeq z' t)) trivial trivial (fun ho => by
    have e2 := xix_kheap_eq hI hA ho
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)
  have w2 := xbl_write2 w1.1 w1.2 r (a := .reply { xr with replyTcb := none }) (b := .reply { xr with replyTcb := none })
    trivial trivial (fun _ => rfl)
  have k : ∀ (σ : State DetExt) (o1 o2 : KernelObject), σ.kheap t = some (.tcb xs) →
      (updK (updK σ e o1) r o2).kheap t = some (.tcb xs) := fun σ o1 o2 h => by
    rw [updK_kheap, Function.update_of_ne htr, updK_kheap, Function.update_of_ne het]; exact h
  have w3 := xbl_blockStep_equiv w2.1 w2.2 ThreadState.inactive (k s _ _ hk) (k s' _ _ hk')
  have kb : ∀ (σ : State DetExt) (z0 : Endpoint), (xcnRcv σ t e r xs z0 xr).kheap t = some (.tcb { xs with tcbState := .inactive }) :=
    fun σ z0 => by unfold xcnRcv; rw [xbl_blockStep_kheap, Function.update_self]
  have sw : ∀ (σ : State DetExt) (z0 : Endpoint), SwOkX aag σ → SwOkX aag (xcnRcv σ t e r xs z0 xr) := fun σ z0 h => by
    unfold xcnRcv xbl_blockStep
    split_ifs
    · intro q hq; cases hq
    · exact h
  have rd0 : ScRdX aag (updK (updK s e (.endpoint (cx_epDeq z t))) r (.reply { xr with replyTcb := none })) :=
    hP.of_tcbs fun p y h => by
      rw [updK_kheap] at h
      by_cases hpr : p = r
      · rw [hpr, Function.update_self] at h; cases h
      · rw [Function.update_of_ne hpr, updK_kheap] at h
        by_cases hpe : p = e
        · rw [hpe, Function.update_self] at h; cases h
        · rw [Function.update_of_ne hpe] at h; exact ⟨y, h, rfl⟩
  have rd : ScRdX aag (xcnRcv s t e r xs z xr) :=
    rd0.setTcb (x' := { xs with tcbState := .inactive }) (k s _ _ hk) rfl (by unfold xcnRcv; rw [xbl_blockStep_kheap])
  exact restartThreadIfNoFault_rr w3.1 w3.2 (sw s z hs) rd hp (kb s z) (kb s' z') hx hy

/-- A relational loop: if one step keeps the relation and the invariant of the rest of the list, so does `mapMx`. -/
theorem xcn_loop {α : Type} {aag : PASX L} {l : L} {f : α → SMonad DetExt Unit} (Inv : State DetExt → List α → Prop)
    (step : ∀ u rest (s s' : State DetExt), ReadsEquivX aag s s' → AffectsEquivX aag l s s' → Inv s (u :: rest) →
      Inv s' (u :: rest) → ∀ x ∈ (f u s).1, ∀ y ∈ (f u s').1,
        ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ Inv x.2 rest ∧ Inv y.2 rest) :
    ∀ (us : List α) (s s' : State DetExt), ReadsEquivX aag s s' → AffectsEquivX aag l s s' → Inv s us → Inv s' us →
      ∀ x ∈ ((NonDet.mapMx f us : SMonad DetExt Unit) s).1, ∀ y ∈ ((NonDet.mapMx f us : SMonad DetExt Unit) s').1,
        ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ Inv x.2 [] ∧ Inv y.2 [] := by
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

/-- The loop invariant of `cancelAllIpc`: every thread left is readable and queued on `e`. -/
def CaInvX (aag : PASX L) (e : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOkX aag σ ∧ ScRdX aag σ ∧ us.Nodup ∧
    ∀ u ∈ us, aag.canRead u ∧ (CxEpPre u e σ ∨ ∃ r, aag.canRead r ∧ CxRcvPre u e r σ)

/-- The loop invariant of `cancelAllSignals`. -/
def CsInvX (aag : PASX L) (n : ObjRef) (σ : State DetExt) (us : List ObjRef) : Prop :=
  SwOkX aag σ ∧ ScRdX aag σ ∧ us.Nodup ∧ ∀ u ∈ us, aag.canRead u ∧ CxNtfnPre u n σ

/-- **One iteration of `cancelAllIpc`**, up to the invariant. -/
theorem xcn_step {aag : PASX L} {l : L} {e u : ObjRef} {rest : List ObjRef} {s s' : State DetExt}
    (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s') (h1 : CaInvX aag e s (u :: rest))
    (h2 : CaInvX aag e s' (u :: rest)) {x y : Unit × State DetExt}
    (hx : x ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) s').1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have hp : aag.canRead u := (h1.2.2.2 u (List.mem_cons_self ..)).1
  have eu : ∀ a b, s.kheap u = some (.tcb a) → s'.kheap u = some (.tcb b) → a = b := fun a b ka kb => by
    have e1 := xix_kheap_eq hI hA (Or.inl hp : aag.canRead u ∨ aag.canAffect l u)
    rw [ka, kb] at e1
    exact KernelObject.tcb.inj (Option.some.inj e1)
  have key : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
    rcases (h1.2.2.2 u (List.mem_cons_self ..)).2 with hp1 | ⟨r, hr1, hp1⟩ <;>
      rcases (h2.2.2.2 u (List.mem_cons_self ..)).2 with hp2 | ⟨r', hr2, hp2⟩
    · exact xcn_ep_rr hI hA h1.1 h1.2.1 hp hp1 hp2 hx hy
    · obtain ⟨x1, z1, k1, s1, -⟩ := id hp1
      obtain ⟨x2, z2, xr2, d2, k2, s2, -⟩ := id hp2
      rw [eu x1 x2 k1 k2, s2] at s1
      rcases s1 with ⟨q, hq⟩ | ⟨d, hq⟩ <;> cases hq
    · obtain ⟨x1, z1, xr1, d1, k1, s1, -⟩ := id hp1
      obtain ⟨x2, z2, k2, s2, -⟩ := id hp2
      rw [← eu x1 x2 k1 k2, s1] at s2
      rcases s2 with ⟨q, hq⟩ | ⟨d, hq⟩ <;> cases hq
    · obtain ⟨x1, z1, xr1, d1, k1, s1, -⟩ := id hp1
      obtain ⟨x2, z2, xr2, d2, k2, s2, -⟩ := id hp2
      rw [← eu x1 x2 k1 k2, s1] at s2
      have er : r = r' := by simpa [replyObject] using congrArg replyObject s2
      subst er
      exact xcn_rcv_rr hI hA h1.1 h1.2.1 hp hr1 hp1 hp2 hx hy
  exact ⟨key.1, key.2.1⟩

end

end Fl4Proofs.P4
