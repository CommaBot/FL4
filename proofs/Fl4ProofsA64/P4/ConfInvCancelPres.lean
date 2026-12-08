/-
P4 (DESIGN.md §9), confidentiality **C4, `cancelAllIpc` / `cancelAllSignals` loop invariants are preserved by one iteration** (replaces the all-state `[P]` premises `FfCtx.epStep` / `ntfnStep`).

One iteration `removeAndRestartEpQueuedThread u e` / `removeAndRestartNtfnQueuedThread u n` writes only the queue object, the Reply object of `u` and the TCB of `u` (`restartThreadIfNoFault`: `restart` or `inactive`, scheduling context kept) and the scheduler fields.
The rest of the queue (`Nodup`, so it does not contain `u`) keeps its TCBs, its queue membership and its Reply objects. No named premise.
-/
import Fl4ProofsA64.P4.ConfInvCancelAll

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem mem_epDeq_queue {z : Endpoint} {u w : ObjRef} (h : w ∈ z.epQueue) (hne : w ≠ u) : w ∈ (epDeq z u).epQueue := by
  rw [epDeq_queue]
  exact List.mem_filter.2 ⟨h, by simpa using hne.symm⟩

theorem ntfnQueueOf_deqN (u : ObjRef) (z : Notification) : ntfnQueueOf (deqN u z) = removeAll u (ntfnQueueOf z) := by
  unfold deqN ntfnObjUpdate
  rcases h : removeAll u (ntfnQueueOf z) with _ | ⟨a, b⟩ <;> simp [ntfnQueueOf, Ntfn.ntfnQueue, h]

theorem mem_deqN_queue {z : Notification} {u w : ObjRef} (h : w ∈ ntfnQueueOf z) (hne : w ≠ u) : w ∈ ntfnQueueOf (deqN u z) := by
  rw [ntfnQueueOf_deqN]
  exact List.mem_filter.2 ⟨h, by simpa using hne.symm⟩

/-! ### The scheduler tail leaves the heap alone -/

/-- **`possibleSwitchTo` keeps the heap** and `SwOk`. -/
theorem possibleSwitchTo_kheap (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {target : ObjRef}
    (hp : aag.canRead target) {xs : Tcb} (hk : σ.kheap target = some (.tcb xs)) {r : Unit × State DetExt}
    (hr : r ∈ ((possibleSwitchTo target : SMonad DetExt Unit) σ).1) : r.2.kheap = σ.kheap ∧ SwOk aag r.2 := by
  refine ⟨?_, (possibleSwitchTo_rr aag l (ReadsEquiv.refl aag σ) (AffectsEquiv.refl aag l σ) hs
    (fun p x sc ha hkp hx => (hP p x sc hkp hx).1 (hs p ha)) hp hk hk hr hr).2.2.1⟩
  rw [Fl4ProofsA64.P3.Sched.possibleSwitchTo_unfoldAD hk] at hr
  by_cases hc : xs.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue target σ = true
  · rw [if_pos hc] at hr
    by_cases h1 : xs.tcbDomain ≠ σ.curDomain
    · rw [if_pos h1, tcbSchedAction_eq _ hk] at hr
      rw [Set.mem_singleton_iff.mp hr]; rfl
    · rw [if_neg h1] at hr
      by_cases h2 : σ.schedulerAction ≠ .resumeCurThread
      · rw [if_pos h2] at hr
        obtain ⟨a, ha, h3⟩ := bind_mem hr
        have hrs := rescheduleRequired_rr aag l (ReadsEquiv.refl aag σ) (AffectsEquiv.refl aag l σ) hs
          (fun p x sc ha hkp hx => (hP p x sc hkp hx).1 (hs p ha)) ha ha
        have hk' : a.2.kheap target = some (.tcb xs) := by rw [hrs.2.2.1]; exact hk
        rw [tcbSchedAction_eq _ hk'] at h3
        rw [Set.mem_singleton_iff.mp h3]
        exact hrs.2.2.1
      · rw [if_neg h2] at hr
        have e : r = ((), schedUpd σ (.switchThread target)) := hr
        rw [e]; rfl
  · rw [if_neg hc] at hr
    rw [Set.mem_singleton_iff.mp hr]

/-- **`restartCore` of a readable thread**: the heap is `σ` with the thread `restart`; `SwOk` is kept. -/
theorem restartCore_pres (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {u : ObjRef} (hp : aag.canRead u)
    {xs : Tcb} (hk : σ.kheap u = some (.tcb xs)) {r : Unit × State DetExt} (hr : r ∈ ((restartCore u : SMonad DetExt Unit) σ).1) :
    r.2.kheap = (updK σ u (.tcb { xs with tcbState := ThreadState.restart })).kheap ∧ SwOk aag r.2 := by
  refine ⟨?_, (restartCore_rr aag l (ReadsEquiv.refl aag σ) (AffectsEquiv.refl aag l σ) hs hP hp hk hk hr hr).2.2.1⟩
  unfold restartCore at hr
  obtain ⟨a1, ha1, h2⟩ := bind_mem hr
  rw [setThreadState_eq .restart hk] at ha1
  rw [Set.mem_singleton_iff.mp ha1] at h2
  have kS : (stsAct (updK σ u (.tcb { xs with tcbState := ThreadState.restart })) u).kheap u =
      some (.tcb { xs with tcbState := ThreadState.restart }) := by rw [stsAct_kheapD]; simp
  obtain ⟨c2, hc2, h3⟩ := bind_mem h2
  rw [getTcbObjRef_eq kS] at hc2
  rw [Set.mem_singleton_iff.mp hc2] at h3
  obtain ⟨c3, hc3, h4⟩ := bind_mem h3
  have hspS : ∀ scp, ({ xs with tcbState := ThreadState.restart } : Tcb).tcbSchedContext = some scp →
      ∃ c n, (stsAct (updK σ u (.tcb { xs with tcbState := ThreadState.restart })) u).kheap scp = some (.schedContext c n) ∧ c.scSporadic = false := by
    intro scp hsp
    obtain ⟨c, n, hk', hsc⟩ := (hP u xs scp hk hsp).2
    have hne : scp ≠ u := fun e => by
      rw [e, hk] at hk'
      exact KernelObject.noConfusion (Option.some.inj hk')
    refine ⟨c, n, ?_, hsc⟩
    rw [stsAct_kheapD]
    simp [updK, Function.update_of_ne hne, hk']
  rw [ifSporadicAssert_nopD hspS] at hc3
  rw [Set.mem_singleton_iff.mp hc3] at h4
  have hP1 : TcbOk aag (stsAct (updK σ u (.tcb { xs with tcbState := ThreadState.restart })) u) :=
    (hP.upd_tcb (x' := { xs with tcbState := ThreadState.restart }) hk rfl).of_kheap (stsAct_kheapD u)
  have hs1 : SwOk aag (stsAct (updK σ u (.tcb { xs with tcbState := ThreadState.restart })) u) :=
    stsAct_swOk (σ := updK σ u _) (fun q hq => hs q hq) u
  rw [← stsAct_kheapD (σ := updK σ u (.tcb { xs with tcbState := ThreadState.restart })) u]
  exact (possibleSwitchTo_kheap aag l hs1 hP1 hp kS h4).1

/-- **`restartThreadIfNoFault` of a readable thread**: the heap is `σ` with the thread's state replaced; `SwOk` is kept. -/
theorem restartThreadIfNoFault_pres (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {u : ObjRef}
    (hp : aag.canRead u) {xs : Tcb} (hk : σ.kheap u = some (.tcb xs)) {r : Unit × State DetExt}
    (hr : r ∈ ((restartThreadIfNoFault u : SMonad DetExt Unit) σ).1) :
    (∃ ts, r.2.kheap = (updK σ u (.tcb { xs with tcbState := ts })).kheap) ∧ SwOk aag r.2 := by
  refine ⟨?_, (restartThreadIfNoFault_rr aag l (ReadsEquiv.refl aag σ) (AffectsEquiv.refl aag l σ) hs hP hp hk hk hr hr).2.2.1⟩
  unfold restartThreadIfNoFault at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  have c1 : xs1 = xs := by rw [hk] at hk1; exact KernelObject.tcb.inj (Option.some.inj hk1.symm)
  subst xs1
  rw [e1] at h1
  try dsimp only at h1
  by_cases hf : xs.tcbFault = none
  · rw [if_pos hf] at h1
    exact ⟨.restart, (restartCore_pres aag l hs hP hp hk h1).1⟩
  · rw [if_neg hf] at h1
    rw [setThreadState_block_eq hk rfl] at h1
    rw [Set.mem_singleton_iff.mp h1]
    refine ⟨.inactive, ?_⟩
    show (blockStep σ u xs ThreadState.inactive).kheap = _
    unfold blockStep
    split_ifs <;> rfl

/-! ### One iteration -/

/-- What one iteration leaves of the heap: the endpoint (its queue minus the thread), and every object that is neither the thread, the endpoint, nor a Reply object linked to the thread. -/
def RaeFact (σ y : State DetExt) (u e : ObjRef) : Prop :=
  ∃ z zt, σ.kheap e = some (.endpoint z) ∧ y.kheap e = some (.endpoint zt) ∧ (∀ w, w ∈ z.epQueue → w ≠ u → w ∈ zt.epQueue) ∧
    ∀ p, p ≠ u → p ≠ e → (∀ xr, σ.kheap p = some (.reply xr) → xr.replyTcb ≠ some u) → y.kheap p = σ.kheap p

theorem rae_ep_pres (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {u e : ObjRef} (hp : aag.canRead u)
    (hpre : CancelEpPre u e σ) {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1) :
    SwOk aag y.2 ∧ TcbOk aag y.2 ∧ RaeFact σ y.2 u e := by
  obtain ⟨xs, z, hk, hst, hke, hq⟩ := hpre
  rw [rae_ep_prefix hk hst hke hq] at hy
  have het : e ≠ u := fun c => by subst c; rw [hk] at hke; cases hke
  have k1 : (updK σ e (.endpoint (epDeq z u))).kheap u = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hk
  have hP1 : TcbOk aag (updK σ e (.endpoint (epDeq z u))) :=
    hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)
  have hs1 : SwOk aag (updK σ e (.endpoint (epDeq z u))) := fun q hq => hs q hq
  obtain ⟨⟨ts, ek⟩, hsw⟩ := restartThreadIfNoFault_pres aag l hs1 hP1 hp k1 hy
  refine ⟨hsw, (hP1.upd_tcb (x' := { xs with tcbState := ts }) k1 rfl).of_kheap ek, z, epDeq z u, hke, ?_, fun w hw hne => mem_epDeq_queue hw hne, ?_⟩
  · rw [ek]; simp [updK, Function.update_apply, het]
  · intro p hpu hpe _
    rw [ek]; simp [updK, Function.update_apply, hpu, hpe]

theorem rae_rcv_pres (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {u e r : ObjRef} (hp : aag.canRead u)
    (hpre : CancelRcvPre u e r σ) {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1) :
    SwOk aag y.2 ∧ TcbOk aag y.2 ∧ RaeFact σ y.2 u e := by
  obtain ⟨xs, z, xr, d, hk, hst, hke, hq, hkr, hb⟩ := hpre
  rw [rae_rcv_prefix hk hst hke hq hkr hb] at hy
  have het : e ≠ u := fun c => by subst c; rw [hk] at hke; cases hke
  have hrt : r ≠ u := fun c => by subst c; rw [hk] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hke] at hkr; cases hkr
  have h1 : TcbOk aag (updK σ e (.endpoint (epDeq z u))) :=
    hP.upd_other (fun c n h => by rw [hke] at h; cases h) (fun x h => by cases h)
  have h2 : TcbOk aag (updK (updK σ e (.endpoint (epDeq z u))) r (.reply { xr with replyTcb := none })) :=
    h1.upd_other (fun c n h => by rw [updK_kheap, Function.update_of_ne hre, hkr] at h; cases h) (fun x h => by cases h)
  have hP3 := h2.upd_tcb (x := xs) (by rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne het.symm]; exact hk)
    (x' := { xs with tcbState := .inactive }) rfl
  have kS : (stsAct (updK (updK (updK σ e (.endpoint (epDeq z u))) r (.reply { xr with replyTcb := none })) u
      (.tcb { xs with tcbState := .inactive })) u).kheap u = some (.tcb { xs with tcbState := .inactive }) := by
    rw [stsAct_kheapD]; simp
  have hs3 : SwOk aag (stsAct (updK (updK (updK σ e (.endpoint (epDeq z u))) r (.reply { xr with replyTcb := none })) u
      (.tcb { xs with tcbState := .inactive })) u) :=
    stsAct_swOk (σ := updK (updK (updK σ e _) r _) u _) (fun q hq => hs q hq) u
  have hP4 := hP3.of_kheap (σ' := stsAct (updK (updK (updK σ e (.endpoint (epDeq z u))) r (.reply { xr with replyTcb := none })) u
      (.tcb { xs with tcbState := .inactive })) u) (stsAct_kheapD u)
  obtain ⟨⟨ts, ek⟩, hsw⟩ := restartThreadIfNoFault_pres aag l hs3 hP4 hp kS hy
  have hσ1 := stsAct_kheapD (σ := updK (updK (updK σ e (.endpoint (epDeq z u))) r (.reply { xr with replyTcb := none })) u
      (.tcb { xs with tcbState := .inactive })) u
  refine ⟨hsw, (hP4.upd_tcb (x' := { ({ xs with tcbState := ThreadState.inactive } : Tcb) with tcbState := ts }) kS rfl).of_kheap ek, z, epDeq z u, hke, ?_, fun w hw hne => mem_epDeq_queue hw hne, ?_⟩
  · rw [ek, updK_kheap, Function.update_of_ne het, hσ1, updK_kheap, Function.update_of_ne het, updK_kheap,
      Function.update_of_ne hre.symm, updK_kheap, Function.update_self]
  · intro p hpu hpe hrep
    have hpr : p ≠ r := fun c => hrep xr (by rw [c]; exact hkr) hb
    rw [ek, updK_kheap, Function.update_of_ne hpu, hσ1, updK_kheap, Function.update_of_ne hpu, updK_kheap,
      Function.update_of_ne hpr, updK_kheap, Function.update_of_ne hpe]

theorem rae_ntfn_pres (aag : PASA L) (l : L) {σ : State DetExt} (hs : SwOk aag σ) (hP : TcbOk aag σ) {u n : ObjRef} (hp : aag.canRead u)
    (hpre : CancelNtfnPre u n σ) {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1) :
    SwOk aag y.2 ∧ TcbOk aag y.2 ∧ ∃ z zt, σ.kheap n = some (.notification z) ∧ y.2.kheap n = some (.notification zt) ∧
      (∀ w, w ∈ ntfnQueueOf z → w ≠ u → w ∈ ntfnQueueOf zt) ∧ ∀ p, p ≠ u → p ≠ n → y.2.kheap p = σ.kheap p := by
  obtain ⟨xs, z, hk, hst, hkn, hq⟩ := hpre
  rw [rae_ntfn_prefix hkn hq] at hy
  have hnu : n ≠ u := fun c => by subst c; rw [hk] at hkn; cases hkn
  have k1 : (updK σ n (.notification (deqN u z))).kheap u = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hnu.symm]; exact hk
  have hP1 : TcbOk aag (updK σ n (.notification (deqN u z))) :=
    hP.upd_other (fun c m h => by rw [hkn] at h; cases h) (fun x h => by cases h)
  have hs1 : SwOk aag (updK σ n (.notification (deqN u z))) := fun q hq => hs q hq
  obtain ⟨ek, hsw⟩ := restartCore_pres aag l hs1 hP1 hp k1 hy
  refine ⟨hsw, (hP1.upd_tcb (x' := { xs with tcbState := ThreadState.restart }) k1 rfl).of_kheap ek, z, deqN u z, hkn, ?_, fun w hw hne => mem_deqN_queue hw hne, ?_⟩
  · rw [ek]; simp [updK, Function.update_apply, hnu]
  · intro p hpu hpn
    rw [ek]; simp [updK, Function.update_apply, hpu, hpn]

/-! ### The loop invariants are kept -/

theorem RaeFact.ep_pre {σ y : State DetExt} {u e w : ObjRef} (hF : RaeFact σ y u e) (hw : w ≠ u) (h : CancelEpPre w e σ) : CancelEpPre w e y := by
  obtain ⟨z0, zt, hz0, hzt, hmem, hfr⟩ := hF
  obtain ⟨xw, zw, hkw, hstw, hkew, hqw⟩ := h
  rw [hz0] at hkew
  obtain rfl : z0 = zw := KernelObject.endpoint.inj (Option.some.inj hkew)
  have hwe : w ≠ e := fun c => by subst c; rw [hkw] at hz0; cases hz0
  refine ⟨xw, zt, ?_, hstw, hzt, hmem w hqw hw⟩
  rw [hfr w hw hwe (fun xr h => by rw [hkw] at h; cases h)]; exact hkw

theorem RaeFact.rcv_pre {σ y : State DetExt} {u e w r : ObjRef} (hF : RaeFact σ y u e) (hu : ∃ x, σ.kheap u = some (.tcb x)) (hw : w ≠ u) (h : CancelRcvPre w e r σ) : CancelRcvPre w e r y := by
  obtain ⟨z0, zt, hz0, hzt, hmem, hfr⟩ := hF
  obtain ⟨xw, zw, xr, d, hkw, hstw, hkew, hqw, hkr, hb⟩ := h
  rw [hz0] at hkew
  obtain rfl : z0 = zw := KernelObject.endpoint.inj (Option.some.inj hkew)
  have hwe : w ≠ e := fun c => by subst c; rw [hkw] at hz0; cases hz0
  have hru : r ≠ u := fun c => by
    obtain ⟨x, hx⟩ := hu; rw [c, hx] at hkr; cases hkr
  have hre : r ≠ e := fun c => by subst c; rw [hkr] at hz0; cases hz0
  have hrep : ∀ xr', σ.kheap r = some (.reply xr') → xr'.replyTcb ≠ some u := fun xr' h' => by
    rw [hkr] at h'; obtain rfl : xr = xr' := KernelObject.reply.inj (Option.some.inj h')
    rw [hb]; intro c; exact hw (Option.some.inj c)
  refine ⟨xw, zt, xr, d, ?_, hstw, hzt, hmem w hqw hw, ?_, hb⟩
  · rw [hfr w hw hwe (fun xr h => by rw [hkw] at h; cases h)]; exact hkw
  · rw [hfr r hru hre hrep]; exact hkr

/-- **One iteration keeps `CaInv`** for the rest of the list (replaces the all-state `FfCtx.epStep`). -/
theorem caInv_pres (aag : PASA L) (l : L) (e : ObjRef) (u : ObjRef) (rest : List ObjRef) {σ : State DetExt}
    (h : CaInv aag e σ (u :: rest)) {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartEpQueuedThread u e : SMonad DetExt Unit) σ).1) :
    CaInv aag e y.2 rest := by
  obtain ⟨hs, hP, hnd, hall⟩ := h
  obtain ⟨hp, hpre⟩ := hall u (List.mem_cons_self ..)
  have hnd' := List.nodup_cons.1 hnd
  have key : SwOk aag y.2 ∧ TcbOk aag y.2 ∧ RaeFact σ y.2 u e := by
    rcases hpre with hpre | ⟨r, -, hpre⟩
    · exact rae_ep_pres aag l hs hP hp hpre hy
    · exact rae_rcv_pres aag l hs hP hp hpre hy
  have hu : ∃ x, σ.kheap u = some (.tcb x) := by
    rcases hpre with ⟨x, z, hk, -⟩ | ⟨r, -, x, z, xr, d, hk, -⟩
    · exact ⟨x, hk⟩
    · exact ⟨x, hk⟩
  refine ⟨key.1, key.2.1, hnd'.2, fun w hw => ?_⟩
  have hwu : w ≠ u := fun c => hnd'.1 (c ▸ hw)
  obtain ⟨hwp, hwpre⟩ := hall w (List.mem_cons_of_mem _ hw)
  refine ⟨hwp, ?_⟩
  rcases hwpre with h1 | ⟨r, hr, h2⟩
  · exact Or.inl (key.2.2.ep_pre hwu h1)
  · exact Or.inr ⟨r, hr, key.2.2.rcv_pre hu hwu h2⟩

/-- **One iteration keeps `CsInv`** for the rest of the list (replaces the all-state `FfCtx.ntfnStep`). -/
theorem csInv_pres (aag : PASA L) (l : L) (n : ObjRef) (u : ObjRef) (rest : List ObjRef) {σ : State DetExt}
    (h : CsInv aag n σ (u :: rest)) {y : Unit × State DetExt} (hy : y ∈ ((removeAndRestartNtfnQueuedThread u n : SMonad DetExt Unit) σ).1) :
    CsInv aag n y.2 rest := by
  obtain ⟨hs, hP, hnd, hall⟩ := h
  obtain ⟨hp, hpre⟩ := hall u (List.mem_cons_self ..)
  have hnd' := List.nodup_cons.1 hnd
  obtain ⟨sw, tc, z0, zt, hz0, hzt, hmem, hfr⟩ := rae_ntfn_pres aag l hs hP hp hpre hy
  refine ⟨sw, tc, hnd'.2, fun w hw => ?_⟩
  have hwu : w ≠ u := fun c => hnd'.1 (c ▸ hw)
  obtain ⟨hwp, xw, zw, hkw, hstw, hkn, hq⟩ := hall w (List.mem_cons_of_mem _ hw)
  rw [hz0] at hkn
  obtain rfl : z0 = zw := KernelObject.notification.inj (Option.some.inj hkn)
  have hwn : w ≠ n := fun c => by subst c; rw [hkw] at hz0; cases hz0
  exact ⟨hwp, xw, zt, by rw [hfr w hwu hwn]; exact hkw, hstw, hzt, hmem w hq hwu⟩

end

end Fl4ProofsA64.P4
