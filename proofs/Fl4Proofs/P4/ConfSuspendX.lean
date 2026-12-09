/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `suspend`** (l4v `suspend_reads_respects`; port of the A64 `ConfInvTcbSusp`).

`suspend t` is `cancelIpc t` (`cancelIpc_rr`) followed by a deterministic rest: restart PC of a running thread, ready-queue and
release-queue removal, `yieldTo` cancel, `inactive`. That the thread's TCB and its `yieldTo` context survive `cancelIpc` is proved from
the one-run forms of `cancelIpc` (the A64 version assumed it). Premises: `t` readable, `CxPre`, and a `yieldTo` that names a scheduling
context. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCancelX2
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfFinAuxX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The TCB after `update_restart_pc` when running. -/
def xsp_a (x : Tcb) : Tcb :=
  if x.tcbState = .running then setReg x faultRegister ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister) else x

theorem xsp_a_keep (x : Tcb) : (xsp_a x).tcbDomain = x.tcbDomain ∧ (xsp_a x).tcbPriority = x.tcbPriority ∧
    (xsp_a x).tcbYieldTo = x.tcbYieldTo := by
  unfold xsp_a; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem xsp_rpc {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    updateRestartPc (Z := DetExt) t σ = ({((), updK σ t (.tcb (setReg x faultRegister
      ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister))))}, False) := by
  generalize hv : (archTcbContextGet x.tcbArch).userRegs nextInstructionRegister = v
  unfold updateRestartPc asUser
  show (NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (Fl4Proofs.P3.Notif.getTcb_eq hk)]
  show ((pure _ : NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show NonDet.selectF (σ := State DetExt)
      ((NonDet.bind (getRegister nextInstructionRegister) (setRegister faultRegister)) (archTcbContextGet x.tcbArch)) σ =
      ({(((), ⟨(archTcbContextGet x.tcbArch).userFpuState,
        Function.update (archTcbContextGet x.tcbArch).userRegs faultRegister v⟩), σ)}, False) by
    rw [← hv]
    simp only [NonDet.selectF, NonDet.bind, getRegister, setRegister, NonDet.gets, NonDet.modify]
    ext ⟨a, b⟩ <;> simp [NonDet.get, NonDet.put, NonDet.bind, NonDet.pure])]
  show ((pure _ : NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb (setReg x faultRegister v)) hk rfl) _).trans rfl

/-- The state after the update, the ready-queue dequeue and the release-queue removal. -/
def xsp_mid (σ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt :=
  relDeq (rqMap (updK σ t (.tcb (xsp_a x))) (xsp_a x).tcbDomain (xsp_a x).tcbPriority (tcbSchedDequeue t)) t
    (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true else σ.reprogramTimer)

theorem xsp_mid_kheap (σ : State DetExt) (t : ObjRef) (x : Tcb) :
    (xsp_mid σ t x).kheap = Function.update σ.kheap t (some (.tcb (xsp_a x))) := rfl

/-- The rest of `suspend` after `cancelIpc`. -/
def xsp_rest (t : ObjRef) : SMonad DetExt Unit := do
  let state ← getThreadState t
  NonDet.when (state = .running) <| updateRestartPc t
  tcbSchedAction tcbSchedDequeue t
  tcbReleaseRemove t
  schedContextCancelYieldTo t
  setThreadState t .inactive

theorem xsp_suspend_eq (t : ObjRef) : (suspend t : SMonad DetExt Unit) = (cancelIpc t >>= fun _ => xsp_rest t) := rfl

theorem xsp_restartPart {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    (NonDet.when (x.tcbState = .running) (updateRestartPc t) : SMonad DetExt Unit) σ =
      ({((), updK σ t (.tcb (xsp_a x)))}, False) := by
  unfold NonDet.when xsp_a
  by_cases h : x.tcbState = .running
  · rw [if_pos h, if_pos h, xsp_rpc hk]
  · rw [if_neg h, if_neg h, updK_self hk]; rfl

theorem xsp_yield_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = none) :
    schedContextCancelYieldTo (Z := DetExt) t σ = ({((), σ)}, False) := by
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (getTcbObjRef_eq _ hk), hy]
  rfl

theorem xsp_yield_some {σ : State DetExt} {t p : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = some p) (hsc : σ.kheap p = some (.schedContext c n)) :
    schedContextCancelYieldTo (Z := DetExt) t σ =
      ({((), updK (updK σ p (.schedContext { c with scYieldFrom := none } n)) t (.tcb { x with tcbYieldTo := none }))}, False) := by
  have hne : p ≠ t := fun h => by rw [h, hk] at hsc; cases hsc
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (getTcbObjRef_eq _ hk), hy]
  show (updateSchedContext p (scYieldFromUpdate fun _ => none) >>= fun _ => threadSet (tcbYieldToUpdate fun _ => none) t) σ = _
  rw [nd_bind_one (xsc_updSc _ hsc)]
  have hk' : (updK σ p (.schedContext (scYieldFromUpdate (fun _ => none) c) n)).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hne.symm]; exact hk
  rw [threadSet_eq _ hk']
  rfl

theorem xsp_rest_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = none) :
    xsp_rest t σ = ({((), xbl_blockStep (xsp_mid σ t x) t (xsp_a x) .inactive)}, False) := by
  have k1 : (updK σ t (.tcb (xsp_a x))).kheap t = some (.tcb (xsp_a x)) := by rw [updK_kheap, Function.update_self]
  have kM : (xsp_mid σ t x).kheap t = some (.tcb (xsp_a x)) := by rw [xsp_mid_kheap, Function.update_self]
  unfold xsp_rest
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (xsp_restartPart hk), nd_bind_one (tcbSchedAction_eqZ _ k1),
    nd_bind_one (tcbReleaseRemove_eqZ _ t)]
  show (schedContextCancelYieldTo t >>= fun _ => setThreadState t .inactive) (xsp_mid σ t x) = _
  rw [nd_bind_one (xsp_yield_none kM (by rw [(xsp_a_keep x).2.2, hy])), xbl_setThreadState_block_eq kM rfl]

/-- The state of the `yieldTo` case before `setThreadState`. -/
def xsp_yld (σ : State DetExt) (t p : ObjRef) (x : Tcb) (c : SchedContext) (n : Nat) : State DetExt :=
  updK (updK (xsp_mid σ t x) p (.schedContext { c with scYieldFrom := none } n)) t (.tcb { xsp_a x with tcbYieldTo := none })

theorem xsp_rest_some {σ : State DetExt} {t p : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = some p) (hsc : σ.kheap p = some (.schedContext c n)) :
    xsp_rest t σ = ({((), xbl_blockStep (xsp_yld σ t p x c n) t { xsp_a x with tcbYieldTo := none } .inactive)}, False) := by
  have hne : p ≠ t := fun h => by rw [h, hk] at hsc; cases hsc
  have k1 : (updK σ t (.tcb (xsp_a x))).kheap t = some (.tcb (xsp_a x)) := by rw [updK_kheap, Function.update_self]
  have kM : (xsp_mid σ t x).kheap t = some (.tcb (xsp_a x)) := by rw [xsp_mid_kheap, Function.update_self]
  have kS : (xsp_mid σ t x).kheap p = some (.schedContext c n) := by
    rw [xsp_mid_kheap, Function.update_of_ne hne]; exact hsc
  unfold xsp_rest
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (xsp_restartPart hk), nd_bind_one (tcbSchedAction_eqZ _ k1),
    nd_bind_one (tcbReleaseRemove_eqZ _ t)]
  show (schedContextCancelYieldTo t >>= fun _ => setThreadState t .inactive) (xsp_mid σ t x) = _
  rw [nd_bind_one (xsp_yield_some kM (by rw [(xsp_a_keep x).2.2, hy]) kS)]
  have kF : (xsp_yld σ t p x c n).kheap t = some (.tcb { xsp_a x with tcbYieldTo := none }) := by
    unfold xsp_yld; rw [updK_kheap, Function.update_self]
  exact xbl_setThreadState_block_eq (σ := xsp_yld σ t p x c n) kF rfl

theorem xsp_mid_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    (t : ObjRef) (x : Tcb) :
    ReadsEquivX aag (xsp_mid s t x) (xsp_mid s' t x) ∧ AffectsEquivX aag l (xsp_mid s t x) (xsp_mid s' t x) := by
  have w := xbl_write2 hI hA t (a := .tcb (xsp_a x)) (b := .tcb (xsp_a x)) trivial trivial fun _ => rfl
  have r := rqMap_equiv w.1.sched w.2 (xsp_a x).tcbDomain (xsp_a x).tcbPriority (tcbSchedDequeue t)
  unfold xsp_mid
  exact ⟨SchedEqX.reads (r.1.relDeq t _ _) hI.curThread hI.schedulerAction, r.2.relDeq t _ _⟩

/-- What the rest of `suspend` needs of its start state. -/
def SuspPreX (t : ObjRef) (s : State DetExt) : Prop :=
  ∃ x, s.kheap t = some (.tcb x) ∧
    (x.tcbYieldTo = none ∨ ∃ p c n, x.tcbYieldTo = some p ∧ s.kheap p = some (.schedContext c n))

theorem xsp_rest_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t : ObjRef} (ht : aag.canRead t) (h : SuspPreX t s) (h' : SuspPreX t s') :
    ERun aag l (xsp_rest t) s s' := by
  intro a ha b hb
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨x, hk, hy⟩ := h
  obtain ⟨x', hk', hy'⟩ := h'
  have ex : x = x' := by
    have e := xix_kheap_eq hI hA (Or.inl ht : aag.canRead t ∨ aag.canAffect l t)
    rw [hk, hk'] at e
    exact KernelObject.tcb.inj (Option.some.inj e)
  subst ex
  have m := xsp_mid_rr hI hA t x
  have km : ∀ σ : State DetExt, (xsp_mid σ t x).kheap t = some (.tcb (xsp_a x)) := fun σ => by
    rw [xsp_mid_kheap, Function.update_self]
  rcases hy with hy | ⟨p, c, n, hy, hsc⟩ <;> rcases hy' with hy' | ⟨p', c', n', hy', hsc'⟩
  · rw [xsp_rest_none hk hy] at ha
    rw [xsp_rest_none hk' hy'] at hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact xbl_blockStep_equiv m.1 m.2 .inactive (km s) (km s')
  · rw [hy] at hy'; cases hy'
  · rw [hy] at hy'; cases hy'
  · have ep : p = p' := Option.some.inj (hy.symm.trans hy')
    subst ep
    rw [xsp_rest_some hk hy hsc] at ha
    rw [xsp_rest_some hk' hy' hsc'] at hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    have w1 := xbl_write2 m.1 m.2 p (a := .schedContext { c with scYieldFrom := none } n)
      (b := .schedContext { c' with scYieldFrom := none } n') trivial trivial fun ho => by
        have e := xix_kheap_eq hI hA ho
        rw [hsc, hsc'] at e
        simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
        rw [e.1, e.2]
    have w2 := xbl_write2 w1.1 w1.2 t (a := .tcb { xsp_a x with tcbYieldTo := none })
      (b := .tcb { xsp_a x with tcbYieldTo := none }) trivial trivial fun _ => rfl
    have kf : ∀ (σ : State DetExt) (c0 : SchedContext) (n0 : Nat),
        (xsp_yld σ t p x c0 n0).kheap t = some (.tcb { xsp_a x with tcbYieldTo := none }) := fun σ c0 n0 => by
      unfold xsp_yld; rw [updK_kheap, Function.update_self]
    exact xbl_blockStep_equiv (s := xsp_yld s t p x c n) (t := xsp_yld s' t p x c' n') w2.1 w2.2 .inactive (kf _ _ _) (kf _ _ _)

/-- A write of an object that is a scheduling context only over one keeps every scheduling context. -/
theorem xsp_scW {σ : State DetExt} {p q : ObjRef} {o : KernelObject}
    (h : ∃ c n, σ.kheap p = some (.schedContext c n))
    (hq : (∀ c n, σ.kheap q ≠ some (.schedContext c n)) ∨ ∃ c n, o = .schedContext c n) :
    ∃ c n, (updK σ q o).kheap p = some (.schedContext c n) := by
  by_cases e : p = q
  · rcases hq with hq | ⟨c, n, ho⟩
    · obtain ⟨c, n, h⟩ := h
      exact absurd h (e ▸ hq c n)
    · exact ⟨c, n, by rw [updK_kheap, e, Function.update_self, ho]⟩
  · rw [updK_kheap, Function.update_of_ne e]; exact h

theorem xsp_bs {σ : State DetExt} {p t : ObjRef} {x : Tcb} {ts : ThreadState} (ht : ∀ c n, σ.kheap t ≠ some (.schedContext c n))
    (h : ∃ c n, σ.kheap p = some (.schedContext c n)) : ∃ c n, (xbl_blockStep σ t x ts).kheap p = some (.schedContext c n) := by
  rw [xbl_blockStep_kheap]
  exact xsp_scW (o := .tcb { x with tcbState := ts }) h (Or.inl ht)

/-- **`cancelIpc` keeps the thread a TCB with the same `yieldTo`, and keeps every scheduling context.** -/
theorem xsp_survive {aag : PASX L} {t : ObjRef} {s : State DetExt} (h : CxPre aag t s) {x : Tcb} (hk : s.kheap t = some (.tcb x))
    {y : Unit × State DetExt} (hy : y ∈ ((cancelIpc t : SMonad DetExt Unit) s).1) :
    (∃ x', y.2.kheap t = some (.tcb x') ∧ x'.tcbYieldTo = x.tcbYieldTo) ∧
    ∀ p, (∃ c n, s.kheap p = some (.schedContext c n)) → ∃ c n, y.2.kheap p = some (.schedContext c n) := by
  have nt : ∀ c n, s.kheap t ≠ some (.schedContext c n) := fun c n e => by rw [hk] at e; cases e
  have k1 : (updK s t (.tcb (cx_x1 x))).kheap t = some (.tcb (cx_x1 x)) := by rw [updK_kheap, Function.update_self]
  have s1 : ∀ p, (∃ c n, s.kheap p = some (.schedContext c n)) →
      ∃ c n, (updK s t (.tcb (cx_x1 x))).kheap p = some (.schedContext c n) := fun p h => xsp_scW h (Or.inl nt)
  have tcbNs : ∀ (σ : State DetExt) (z : Tcb), σ.kheap t = some (.tcb z) → ∀ c n, σ.kheap t ≠ some (.schedContext c n) :=
    fun σ z h c n e => by rw [h] at e; cases e
  have fin : ∀ (σ : State DetExt) (z : Tcb), z.tcbYieldTo = x.tcbYieldTo → σ.kheap t = some (.tcb z) →
      (∀ p, (∃ c n, s.kheap p = some (.schedContext c n)) → ∃ c n, σ.kheap p = some (.schedContext c n)) →
      y.2 = σ → (∃ x', y.2.kheap t = some (.tcb x') ∧ x'.tcbYieldTo = x.tcbYieldTo) ∧
        ∀ p, (∃ c n, s.kheap p = some (.schedContext c n)) → ∃ c n, y.2.kheap p = some (.schedContext c n) :=
    fun σ z hz hkz hsc e => by rw [e]; exact ⟨⟨z, hkz, hz⟩, hsc⟩
  have bk : ∀ (σ : State DetExt) (z : Tcb), (xbl_blockStep σ t z .inactive).kheap t = some (.tcb { z with tcbState := .inactive }) :=
    fun σ z => by rw [xbl_blockStep_kheap, Function.update_self]
  have over : ∀ (σ : State DetExt) (q : ObjRef) (o o' : KernelObject), s.kheap q = some o → (∀ c n, o ≠ .schedContext c n) →
      q ≠ t → σ.kheap q = s.kheap q → ∀ p, (∃ c n, σ.kheap p = some (.schedContext c n)) →
      ∃ c n, (updK σ q o').kheap p = some (.schedContext c n) := fun σ q o o' hq ho _ e p h =>
    xsp_scW h (Or.inl fun c n hc => by rw [e, hq] at hc; exact ho c n (Option.some.inj hc))
  rcases h with ⟨n, x0, q, k0, hs, kn, hm⟩ | ⟨e, x0, z, k0, hs, ke, hm⟩ | ⟨e, r, -, x0, z, xr, d, k0, hs, ke, hm, kr, hb⟩ |
    ⟨r, -, x0, xr, k0, hs, kr, hb, hsc⟩ | ⟨x0, k0, h4⟩
  all_goals
    have ex : x0 = x := KernelObject.tcb.inj (Option.some.inj (k0.symm.trans hk))
    subst ex
  · rw [cx_cancel_ntfn hk hs kn hm] at hy
    have hnt : n ≠ t := fun c => by rw [c, hk] at kn; cases kn
    refine fin _ { cx_x1 x0 with tcbState := .inactive } rfl (bk _ _) (fun p h => ?_) (by rw [Set.mem_singleton_iff.mp hy])
    have k2 : (updK (updK s t (.tcb (cx_x1 x0))) n (.notification (cx_ntDeq q t))).kheap t = some (.tcb (cx_x1 x0)) := by
      rw [updK_kheap, Function.update_of_ne hnt.symm]; exact k1
    exact xsp_bs (tcbNs _ _ k2) (over _ n _ _ kn (fun _ _ h => by cases h) hnt
      (by rw [updK_kheap, Function.update_of_ne hnt]) p (s1 p h))
  · rw [cx_cancel_ep hk hs ke hm] at hy
    have het : e ≠ t := fun c => by rw [c, hk] at ke; cases ke
    refine fin _ { cx_x1 x0 with tcbState := .inactive } rfl (bk _ _) (fun p h => ?_) (by rw [Set.mem_singleton_iff.mp hy])
    have k2 : (updK (updK s t (.tcb (cx_x1 x0))) e (.endpoint (cx_epDeq z t))).kheap t = some (.tcb (cx_x1 x0)) := by
      rw [updK_kheap, Function.update_of_ne het.symm]; exact k1
    exact xsp_bs (tcbNs _ _ k2) (over _ e _ _ ke (fun _ _ h => by cases h) het
      (by rw [updK_kheap, Function.update_of_ne het]) p (s1 p h))
  · rw [cx_cancel_rcv hk hs ke hm kr hb] at hy
    have het : e ≠ t := fun c => by rw [c, hk] at ke; cases ke
    have hrt : r ≠ t := fun c => by rw [c, hk] at kr; cases kr
    have hre : r ≠ e := fun c => by rw [c, ke] at kr; cases kr
    refine fin _ { { cx_x1 x0 with tcbState := .inactive } with tcbState := .inactive } rfl (bk _ _) (fun p h => ?_)
      (by rw [Set.mem_singleton_iff.mp hy])
    have k2 : (updK (updK (updK s t (.tcb (cx_x1 x0))) e (.endpoint (cx_epDeq z t))) r (.reply { xr with replyTcb := none })).kheap t =
        some (.tcb (cx_x1 x0)) := by
      rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne het.symm]; exact k1
    refine xsp_bs (tcbNs _ _ (bk _ _)) (xsp_bs (tcbNs _ _ k2) ?_)
    exact over _ r _ _ kr (fun _ _ h => by cases h) hrt
      (by rw [updK_kheap, Function.update_of_ne hre, updK_kheap, Function.update_of_ne hrt]) p
      (over _ e _ _ ke (fun _ _ h => by cases h) het (by rw [updK_kheap, Function.update_of_ne het]) p (s1 p h))
  · have hrt : r ≠ t := fun c => by rw [c, hk] at kr; cases kr
    have nr : ∀ c n, s.kheap r ≠ some (.schedContext c n) := fun c n h => by rw [kr] at h; cases h
    rcases hsc with hf | ⟨q, w, m, hf, hq, hass⟩
    · rw [cx_cancel_reply_none hk hs kr hb hf] at hy
      refine fin _ { cx_x1 x0 with tcbState := .inactive } rfl (bk _ _) (fun p h => ?_) (by rw [Set.mem_singleton_iff.mp hy])
      have k2 : (updK (updK s t (.tcb (cx_x1 x0))) r (.reply { xr with replyTcb := none })).kheap t = some (.tcb (cx_x1 x0)) := by
        rw [updK_kheap, Function.update_of_ne hrt.symm]; exact k1
      exact xsp_bs (tcbNs _ _ k2) (over _ r _ _ kr (fun _ _ h => by cases h) hrt
        (by rw [updK_kheap, Function.update_of_ne hrt]) p (s1 p h))
    · rw [cx_cancel_reply_some hk hs kr hb hf hq hass] at hy
      have hqt : q ≠ t := fun c => by rw [c, hk] at hq; cases hq
      have hrq : r ≠ q := fun c => by rw [c, hq] at kr; cases kr
      refine fin _ { cx_x1 x0 with tcbState := .inactive } rfl (bk _ _) (fun p h => ?_) (by rw [Set.mem_singleton_iff.mp hy])
      refine xsp_bs (fun c n e => ?_) (xsp_scW (xsp_scW (xsp_scW (s1 p h) (Or.inr ⟨_, _, rfl⟩)) (Or.inl fun c n e => ?_))
        (Or.inl fun c n e => ?_))
      · rw [updK_kheap, Function.update_of_ne hrt.symm, updK_kheap, Function.update_of_ne hrt.symm, updK_kheap,
          Function.update_of_ne hqt.symm, k1] at e
        cases e
      · rw [updK_kheap, Function.update_of_ne hrq, updK_kheap, Function.update_of_ne hrt, kr] at e
        cases e
      · rw [updK_kheap, Function.update_self] at e
        cases e
  · rw [cx_cancel_other hk h4] at hy
    exact fin _ (cx_x1 x0) rfl k1 s1 (by rw [Set.mem_singleton_iff.mp hy])

/-- **`suspend_reads_respects`**. -/
theorem suspend_rr {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t : ObjRef} (ht : aag.canRead t) (h : CxPre aag t s) (h' : CxPre aag t s') (hy : SuspPreX t s) (hy' : SuspPreX t s') :
    ERun aag l (suspend t : SMonad DetExt Unit) s s' := by
  have keep : ∀ σ : State DetExt, CxPre aag t σ → SuspPreX t σ → ∀ y ∈ ((cancelIpc t : SMonad DetExt Unit) σ).1,
      SuspPreX t y.2 := fun σ hc hs y hm => by
    obtain ⟨x, hk, hyt⟩ := hs
    obtain ⟨⟨x', hk', ey⟩, sc⟩ := xsp_survive hc hk hm
    refine ⟨x', hk', ?_⟩
    rcases hyt with hn | ⟨p, c, n, hp, hq⟩
    · exact Or.inl (ey.trans hn)
    · obtain ⟨c', n', hq'⟩ := sc p ⟨c, n, hq⟩
      exact Or.inr ⟨p, c', n', ey.trans hp, hq'⟩
  rw [xsp_suspend_eq]
  intro a ha b hb
  obtain ⟨c, hc, ha1⟩ := bind_mem ha
  obtain ⟨d, hd, hb1⟩ := bind_mem hb
  obtain ⟨-, hI1, hA1⟩ := cancelIpc_rr aag l t ht s s' hI hA h h' c hc d hd
  exact xsp_rest_rr hI1 hA1 ht (keep s h hy c hc) (keep s' h' hy' d hd) a ha1 b hb1

end

end Fl4Proofs.P4
