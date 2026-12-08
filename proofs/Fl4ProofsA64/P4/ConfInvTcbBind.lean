/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `schedContextBindTcb` / `schedContextUnbindTcb`** (the scheduling-context arm of `invokeTcb`'s `threadControlSched`, l4v
`sched_context_bind_tcb_reads_respects`, `sched_context_unbind_tcb_reads_respects`) on `State DetExt`.

* **Unbind** (`unbStep`): `rescheduleRequired` when the bound thread is current, dequeue it, remove it from the release queue, clear its context, clear the context's `scTcb`. The first four
  writes are `donMid` (the donation's old-owner part, `ConfDonate`); the thread is observed (`canRead`), so its TCB and queues are equal in two related runs, the context is observed, so
  `scTcb` is the same thread.
* **Bind** (`bindStep`): set the thread's context, set the context's `scTcb`, the sporadic refill test (a no-op), `schedContextResume` (a no-op under `RefillOk`), and, when the thread
  is then `schedulable`, enqueue it and `rescheduleRequired`. `schedulable` is the same in two related runs (thread state, context activity, release-queue membership are all observed).

**Scope premises** (all in `BindPre` / `UnbPre`): [S] `NoSwitch` (C5 removes it); [S] the context is not sporadic (`ConfRefill`, deferred, removes it); [S] `RefillOk`: the head
refill is ready and sufficient, so `schedContextResume` does not postpone; [P] the context is non-empty (`scRefills ≠ []`, an invariant); [P] `aag.canRead` of the thread and of the
context (`PasRefined`, from the `control` of the thread cap and the readable context cap); [P] (unbind) the context's `scTcb` is a readable thread and the thread's context is this one
(the `sc_tcb_sc_at` invariant). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbSusp
import Fl4ProofsA64.P4.ConfInvTcbRestart

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### Unbind -/

/-- The state after `schedContextUnbindTcb scp` for the context `c` bound to `t`. -/
def unbStep (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  updK (donMid σ t x) scp (.schedContext (scTcbUpdate (fun _ => none) c) n)

/-- The three queue / context writes after the optional reschedule, from any state. -/
theorem unbInner_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    (do tcbSchedAction tcbSchedDequeue t
        tcbReleaseRemove t
        setTcbObjRef tcbSchedContextUpdate t none : SMonad DetExt Unit) σ =
      ({((), updK (relDeq (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t
        (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true else σ.reprogramTimer))
        t (.tcb { x with tcbSchedContext := none }))}, False) := by
  rw [nd_bind_one (tcbSchedAction_eq _ hk)]
  rw [nd_bind_one (tcbReleaseRemove_eq _ t)]
  have kf : ∀ b, (relDeq (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t b).kheap t = some (.tcb x) := fun b => hk
  rw [threadSet_eq _ (kf _)]
  rfl

theorem schedContextUnbindTcb_eq {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hsc : σ.kheap scp = some (.schedContext c n)) (hct : c.scTcb = some t) (hk : σ.kheap t = some (.tcb x)) (hq : NoSwitch σ) :
    schedContextUnbindTcb (Z := DetExt) scp σ = ({((), unbStep σ scp t c n x)}, False) := by
  have hne : scp ≠ t := fun e => by rw [e, hk] at hsc; cases hsc
  unfold schedContextUnbindTcb
  rw [nd_bind_one (getSchedContext_eq' hsc), nd_bind_one (show NonDet.assertOpt c.scTcb σ = ({(t, σ)}, False) by rw [hct]; rfl),
    nd_gets_bind]
  unfold NonDet.when
  have fin : ∀ σ0 : State DetExt, σ0.kheap scp = some (.schedContext c n) → ∀ σ1 : State DetExt,
      σ1 = updK (relDeq (rqMap σ0 x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t
        (if σ0.releaseQueue ≠ [] ∧ the σ0.releaseQueue.head? = t then true else σ0.reprogramTimer))
        t (.tcb { x with tcbSchedContext := none }) →
      setScObjRef scTcbUpdate scp (none : Option ObjRef) σ1 = ({((), updK σ1 scp (.schedContext (scTcbUpdate (fun _ => none) c) n))}, False) := by
    intro σ0 h0 σ1 e1
    subst e1
    exact updateSchedContext_eq _ (by rw [updK_kheap, Function.update_of_ne hne]; exact h0)
  by_cases h : t = σ.curThread
  · rw [if_pos h, nd_bind_one (rescheduleRequired_eq hq)]
    have hk' : (schedUpd σ .chooseNewThread).kheap t = some (.tcb x) := hk
    have hs' : (schedUpd σ .chooseNewThread).kheap scp = some (.schedContext c n) := hsc
    rw [nd_bind_one (unbInner_eq hk')]
    rw [fin _ hs' _ rfl]
    unfold unbStep donMid
    rw [if_pos h]
    rfl
  · rw [if_neg h, nd_bind_one (np σ)]
    rw [nd_bind_one (unbInner_eq hk)]
    rw [fin _ hsc _ rfl]
    unfold unbStep donMid
    rw [if_neg h]
    rfl

theorem donMid_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (f : ObjRef) (xf : Tcb) :
    ReadsEquiv aag (donMid s f xf) (donMid t f xf) ∧ AffectsEquiv aag l (donMid s f xf) (donMid t f xf) := by
  unfold donMid
  generalize (if s.releaseQueue ≠ [] ∧ the s.releaseQueue.head? = f then true else s.reprogramTimer) = b1
  generalize (if t.releaseQueue ≠ [] ∧ the t.releaseQueue.head? = f then true else t.reprogramTimer) = b2
  have r1 := rqMap_equiv hI hA xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)
  have r3 := write2_equiv (r1.1.relDeq f b1 b2) (r1.2.relDeq f b1 b2) f (NonArch.tcb { xf with tcbSchedContext := none })
    (NonArch.tcb { xf with tcbSchedContext := none }) fun _ => rfl
  rw [← hI.curThread]
  split_ifs
  · exact ⟨r3.1.schedUpd_same _, r3.2.schedUpd_any _ _⟩
  · exact r3

/-- The precondition of the unbind of the context `scp`. -/
def UnbPre (aag : PASA L) (scp : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c n tt x, σ.kheap scp = some (.schedContext c n) ∧ c.scTcb = some tt ∧ σ.kheap tt = some (.tcb x) ∧ aag.canRead tt ∧ NoSwitch σ

theorem schedContextUnbindTcb_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {scp : ObjRef} (hsr : aag.canRead scp) (hps : UnbPre aag scp s) (hpt : UnbPre aag scp t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindTcb scp : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextUnbindTcb scp : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, n, tt, xs, hsc, hct, hk, hr, hq⟩ := hps
  obtain ⟨c', m, tt', xt, hsc', hct', hk', -, hq'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead scp ∨ aag.canAffect l scp)
  rw [hsc, hsc'] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl : tt = tt' := Option.some.inj (hct.symm.trans hct')
  obtain rfl := tcb_same hI hA hr hk hk'
  rw [schedContextUnbindTcb_eq hsc hct hk hq] at hx
  rw [schedContextUnbindTcb_eq hsc' hct hk' hq'] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  have mid := donMid_equiv hI hA tt xs
  exact write2_equiv mid.1 mid.2 scp (NonArch.schedContext (scTcbUpdate (fun _ => none) c) n)
    (NonArch.schedContext (scTcbUpdate (fun _ => none) c) n) fun _ => rfl

/-! ### Bind -/

/-- The state after the two reference writes of `schedContextBindTcb scp t`. -/
def bindMid (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  updK (updK σ t (.tcb (tcbSchedContextUpdate (fun _ => some scp) x))) scp (.schedContext (scTcbUpdate (fun _ => some t) c) n)

/-- The state after `schedContextBindTcb scp t` (with `RefillOk`, `schedContextResume` is a no-op). -/
def bindStep (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  if schedulable t (bindMid σ scp t c n x) = true then
    schedUpd (rqMap (bindMid σ scp t c n x) x.tcbDomain x.tcbPriority (tcbSchedEnqueue t)) .chooseNewThread
  else bindMid σ scp t c n x

theorem bindMid_kt {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hne : scp ≠ t) :
    (bindMid σ scp t c n x).kheap t = some (.tcb (tcbSchedContextUpdate (fun _ => some scp) x)) := by
  unfold bindMid
  rw [updK_kheap, Function.update_of_ne hne.symm, updK_kheap]
  simp

theorem bindMid_ksc (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) :
    (bindMid σ scp t c n x).kheap scp = some (.schedContext (scTcbUpdate (fun _ => some t) c) n) := by
  unfold bindMid
  simp

theorem schedulable_bind {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hne : scp ≠ t) :
    schedulable t (bindMid σ scp t c n x) = true ↔ (runnable x.tcbState = true ∧ scActive c = true ∧ t ∉ σ.releaseQueue) := by
  have k := bindMid_kt (σ := σ) (c := c) (n := n) hne
  have s := bindMid_ksc σ scp t c n x
  have e : (bindMid σ scp t c n x).releaseQueue = σ.releaseQueue := rfl
  have a : scActive (scTcbUpdate (fun _ => some t) c) = scActive c := rfl
  simp [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf, k, s, e, a, tcbSchedContextUpdate]

/-- The precondition of the bind of `t` to the context `scp`. -/
def BindPre (scp t : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x c n, σ.kheap t = some (.tcb x) ∧ σ.kheap scp = some (.schedContext c n) ∧ x.tcbSchedContext = none ∧ c.scSporadic = false ∧ c.scRefills ≠ [] ∧
    refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true ∧ NoSwitch σ

theorem bindRest_eq {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hxs : x.tcbSchedContext = none) (hst : scp ≠ t) (hspor : c.scSporadic = false) (hne : c.scRefills ≠ [])
    (hr1 : refillReady σ.curTime (refillHd c) = true) (hr2 : refillSufficient 0 (refillHd c) = true) (hq : NoSwitch σ) :
    (do ifSporadicCurScTestRefillUnblockCheck (some scp)
        schedContextResume scp
        let sched ← NonDet.gets (schedulable t)
        NonDet.when sched <| do
          tcbSchedAction tcbSchedEnqueue t
          rescheduleRequired : SMonad DetExt Unit) (bindMid σ scp t c n x) = ({((), bindStep σ scp t c n x)}, False) := by
  have s2 := bindMid_ksc σ scp t c n x
  have k2 := bindMid_kt (σ := σ) (c := c) (n := n) (x := x) hst
  have hne' : (scTcbUpdate (fun _ => some t) c).scRefills ≠ [] := hne
  have hsp' : (scTcbUpdate (fun _ => some t) c).scSporadic = false := hspor
  rw [nd_bind_one (ifSporadic_nopD s2 hsp')]
  have hrs : ∀ ts, ¬(runnable ts = true ∧ scActive (scTcbUpdate (fun _ => some t) c) = true ∧
      ¬(refillReady (bindMid σ scp t c n x).curTime (refillHd (scTcbUpdate (fun _ => some t) c)) = true ∧
        refillSufficient 0 (refillHd (scTcbUpdate (fun _ => some t) c)) = true)) := fun ts h => h.2.2 ⟨hr1, hr2⟩
  have hres : schedContextResume (Z := DetExt) scp (bindMid σ scp t c n x) = ({((), bindMid σ scp t c n x)}, False) := by
    unfold schedContextResume
    rw [nd_bind_one (getSchedContext_eq' s2)]
    rw [nd_bind_one (show NonDet.assertOpt (scTcbUpdate (fun _ => some t) c).scTcb (bindMid σ scp t c n x) =
      ({(t, bindMid σ scp t c n x)}, False) from rfl)]
    rw [nd_gets_bind]
    unfold NonDet.when
    by_cases hS : schedulable t (bindMid σ scp t c n x) = true
    · rw [if_pos hS, nd_bind_one (threadGet_eq _ k2), nd_bind_one (getScRefillReady_eqD s2 hne'),
        nd_bind_one (getScRefillSufficient_eqD s2 hne' 0)]
      split
      · rename_i h; exact (hrs _ h).elim
      · exact np _
    · rw [if_neg hS]
      exact np _
  rw [nd_bind_one hres, nd_gets_bind]
  unfold NonDet.when bindStep
  by_cases hS : schedulable t (bindMid σ scp t c n x) = true
  · rw [if_pos hS, if_pos hS]
    rw [nd_bind_one (tcbSchedAction_eq _ (show (bindMid σ scp t c n x).kheap t = some (.tcb (tcbSchedContextUpdate (fun _ => some scp) x)) from k2))]
    rw [rescheduleRequired_eq (σ := rqMap (bindMid σ scp t c n x) _ _ _) (fun p => hq p)]
    rfl
  · rw [if_neg hS, if_neg hS]
    exact np _

theorem schedContextBindTcb_eq {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hsc : σ.kheap scp = some (.schedContext c n)) (hxs : x.tcbSchedContext = none) (hspor : c.scSporadic = false)
    (hne : c.scRefills ≠ []) (hr1 : refillReady σ.curTime (refillHd c) = true) (hr2 : refillSufficient 0 (refillHd c) = true) (hq : NoSwitch σ) :
    schedContextBindTcb (Z := DetExt) scp t σ = ({((), bindStep σ scp t c n x)}, False) := by
  have hst : scp ≠ t := fun e => by rw [e, hk] at hsc; cases hsc
  unfold schedContextBindTcb
  rw [nd_bind_one (threadSet_eq _ hk)]
  have k1 : (updK σ t (.tcb (tcbSchedContextUpdate (fun _ => some scp) x))).kheap scp = some (.schedContext c n) := by
    rw [updK_kheap, Function.update_of_ne hst]; exact hsc
  rw [nd_bind_one (updateSchedContext_eq _ k1)]
  exact bindRest_eq hxs hst hspor hne hr1 hr2 hq

theorem bindMid_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {scp tt : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} :
    ReadsEquiv aag (bindMid s scp tt c n x) (bindMid t scp tt c n x) ∧ AffectsEquiv aag l (bindMid s scp tt c n x) (bindMid t scp tt c n x) := by
  have w1 := write2_equiv hI hA tt (NonArch.tcb (tcbSchedContextUpdate (fun _ => some scp) x))
    (NonArch.tcb (tcbSchedContextUpdate (fun _ => some scp) x)) fun _ => rfl
  exact write2_equiv w1.1 w1.2 scp (NonArch.schedContext (scTcbUpdate (fun _ => some tt) c) n)
    (NonArch.schedContext (scTcbUpdate (fun _ => some tt) c) n) fun _ => rfl

theorem schedContextBindTcb_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {scp tt : ObjRef} (hr : aag.canRead tt) (hsr : aag.canRead scp) (hps : BindPre scp tt s) (hpt : BindPre scp tt t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextBindTcb scp tt : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextBindTcb scp tt : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨xs, c, n, hk, hsc, hxs, hspor, hne, hr1, hr2, hq⟩ := hps
  obtain ⟨xt, c', m, hk', hsc', hxs', hspor', hne', hr1', hr2', hq'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead scp ∨ aag.canAffect l scp)
  rw [hsc, hsc'] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl := tcb_same hI hA hr hk hk'
  have hst : scp ≠ tt := fun e => by rw [e, hk] at hsc; cases hsc
  rw [schedContextBindTcb_eq hk hsc hxs hspor hne hr1 hr2 hq] at hx
  rw [schedContextBindTcb_eq hk' hsc' hxs hspor hne hr1' hr2' hq'] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  have mid := bindMid_equiv (scp := scp) (tt := tt) (c := c) (n := n) (x := xs) hI hA
  have hm := releaseQueue_mem_equiv hI hr
  unfold bindStep
  have iff : schedulable tt (bindMid s scp tt c n xs) = true ↔ schedulable tt (bindMid t scp tt c n xs) = true := by
    rw [schedulable_bind hst, schedulable_bind hst]
    exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr hm))
  by_cases hS : schedulable tt (bindMid s scp tt c n xs) = true
  · rw [if_pos hS, if_pos (iff.1 hS)]
    have r := rqMap_equiv mid.1 mid.2 xs.tcbDomain xs.tcbPriority (tcbSchedEnqueue tt)
    exact ⟨r.1.schedUpd_same _, r.2.schedUpd_any _ _⟩
  · rw [if_neg hS, if_neg (fun h => hS (iff.2 h))]
    exact mid

end

end Fl4ProofsA64.P4
