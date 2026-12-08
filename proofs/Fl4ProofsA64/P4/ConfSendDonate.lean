/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a plain Send that donates its scheduling context** (`canDonate`, the
receiver has none): `sendIpc block false badge cg cgr true p e` to a waiting receiver `d` with no Reply object. After the register
transfer, `schedContextDonate` moves the sender's context `sc` to `d` (`ConfDonate`), `d` runs, and `possibleSwitchTo d` enqueues it
(`ConfSwitch`). `d` is readable (the partner of a readable endpoint).

**Scope preconditions ([S], named in `DonHead`)**: `quiet` = `NoSwitch` (removal line not yet set); `sporadic`: the donated
context is not sporadic, so the refill test is a no-op (**to be removed by `ConfRefill` (deferred, not yet written)**). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSwitch
import Fl4ProofsA64.P4.ConfIpcInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **The subject reads the scheduling context of a thread it reads**: the context's `schedBind` edge to its thread
(`PasRefined`), then the policy's `schedBind` read rule. So the objects `DonHead`/`DonCallHead`/`DonRecvCall` fix are readable. Not used by the branch theorems of this round (the
branches read the owner through the partner's edge); reserved for `ConfRefill`, which needs the context's readability. -/
theorem PasRefined.canRead_sc {aag : PASA L} {σ : State Unit} (hp : PasRefined aag σ) {t sc : ObjRef} {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = some sc) (ht : aag.canRead t) : aag.canRead sc :=
  .schedBind ht (hp.objs sc .schedBind t (.tcbSc t sc ⟨x, by simp [Fl4ProofsA64.P4.tcbOf, hx], hsc⟩))

/-! ### The thread running again with its (donated) scheduling context -/

/-- **[S] `sporadic`, to be removed by `ConfRefill` (deferred)**: with a non-sporadic context the refill test is a no-op. -/
theorem ifCond_nop {σ : State Unit} {scp : ObjRef} {c : SchedContext} {n : Nat} (asst : Option Bool)
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifCondRefillUnblockCheck (Z := Unit) (some scp) (some false) asst σ = ({((), σ)}, False) := by
  unfold ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getSchedContext_eq' hk), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun h => by simp [hs] at h)]
  exact np σ

theorem ifSporadic_nop {σ : State Unit} {scp : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (some scp) σ = ({((), σ)}, False) := ifCond_nop _ hk hs

theorem ifSporadicAssert_nop {σ : State Unit} {scp : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (some scp) σ = ({((), σ)}, False) := ifCond_nop _ hk hs

/-- `set_thread_state d Running` of a thread that is not the current one: only its TCB changes. -/
theorem setRun_eq {σ : State Unit} {d : ObjRef} {x : Tcb} (hk : σ.kheap d = some (.tcb x)) (hdc : d ≠ σ.curThread) :
    setThreadState (Z := Unit) d .running σ = ({((), updK σ d (.tcb { x with tcbState := .running }))}, False) := by
  rw [setThreadState_eq _ hk]
  unfold stsAct
  rw [if_neg (fun c => hdc c.1)]

/-- `d` (not the current thread) with its context `sc` becomes `Running`, the refill test is a no-op, `possibleSwitchTo d`. -/
def runSwStep (σ : State Unit) (d : ObjRef) (x : Tcb) : State Unit :=
  swStep (updK σ d (.tcb { x with tcbState := .running })) d { x with tcbState := .running }

theorem runSw_out {σ : State Unit} {d sc : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hk : σ.kheap d = some (.tcb x))
    (hdc : d ≠ σ.curThread) (hxs : x.tcbSchedContext = some sc) (hsc : σ.kheap sc = some (.schedContext c n))
    (hsp : c.scSporadic = false) (hq : NoSwitch σ) :
    (do setThreadState (Z := Unit) d .running
        let destSc ← getTcbObjRef Tcb.tcbSchedContext d
        ifSporadicCurScTestRefillUnblockCheck destSc
        possibleSwitchTo d : SMonad Unit Unit) σ = ({((), runSwStep σ d x)}, False) := by
  have hset := setRun_eq hk hdc
  have kd : (updK σ d (.tcb { x with tcbState := .running })).kheap d = some (.tcb { x with tcbState := .running }) := by
    rw [updK_kheap, Function.update_self]
  have dsc : sc ≠ d := fun e => by rw [e, hk] at hsc; cases hsc
  have ksc : (updK σ d (.tcb { x with tcbState := .running })).kheap sc = some (.schedContext c n) := by
    rw [updK_kheap, Function.update_of_ne dsc]; exact hsc
  have hg : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (updK σ d (.tcb { x with tcbState := .running })) =
      ({(some sc, updK σ d (.tcb { x with tcbState := .running }))}, False) := by
    rw [getTcbObjRef_eq kd]; simp [hxs]
  rw [nd_bind_one hset, nd_bind_one hg]
  rw [nd_bind_one (ifSporadic_nop ksc hsp)]
  rw [possibleSwitchTo_eq kd hq]
  rfl

theorem runSw_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {d : ObjRef} {xs xt : Tcb} (hd : aag.canRead d) (hs : s.kheap d = some (.tcb xs)) (ht : t.kheap d = some (.tcb xt)) :
    ReadsEquiv aag (runSwStep s d xs) (runSwStep t d xt) ∧ AffectsEquiv aag l (runSwStep s d xs) (runSwStep t d xt) := by
  have e : xs = xt := by
    have c := kheap_eq_of_obs hI hA (Or.inl hd)
    rw [hs, ht] at c
    simpa using c
  subst e
  have w := write2_equiv hI hA d (NonArch.tcb { xs with tcbState := .running }) (NonArch.tcb { xs with tcbState := .running })
    fun _ => rfl
  have k : ∀ σ : State Unit, (updK σ d (.tcb { xs with tcbState := .running })).kheap d = some (.tcb { xs with tcbState := .running }) :=
    fun σ => by rw [updK_kheap, Function.update_self]
  exact swStep_equiv w.1 w.2 hd (k s) (k t)

/-! ### The donating Send -/

/-- `RecvHead` (receiver `d` with no Reply object and no scheduling context), the sender `p` owns the context `sc` of which `sc`
names `p` as owner. -/
structure DonHead (p e d : ObjRef) (grant : Bool) (sc : ObjRef) (σ : State Unit) : Prop extends RecvHead p e d grant none σ where
  owns : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some p ∧ c.scSporadic = false
  quiet : NoSwitch σ
  dcur : d ≠ σ.curThread

def scAt (σ : State Unit) (sc : ObjRef) : SchedContext × Nat :=
  match σ.kheap sc with
  | some (.schedContext c n) => (c, n)
  | _ => (Classical.ofNonempty, 0)

theorem scAt_eq {σ : State Unit} {sc : ObjRef} {c : SchedContext} {n : Nat} (h : σ.kheap sc = some (.schedContext c n)) :
    scAt σ sc = (c, n) := by simp only [scAt, h]

/-- The state after the donating Send. -/
def donSendStep (σ : State Unit) (p e d : ObjRef) (badge : Badge) (sc : ObjRef) : State Unit :=
  let σ1 := xferStep σ p e d badge
  runSwStep (donStep σ1 sc d p (scAt σ1 sc).1 (scAt σ1 sc).2 (tcbAt σ1 p) (tcbAt σ1 d)) d
    { tcbAt σ1 d with tcbSchedContext := some sc }

theorem sendIpc_donate_out {p e d sc : ObjRef} {cg : Bool} {σ : State Unit} (h : DonHead p e d cg sc σ)
    (block : Bool) (badge : Badge) (cgr : Bool) :
    sendIpc (Z := Unit) block false badge cg cgr true p e σ = ({((), donSendStep σ p e d badge sc)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hcp, hsp⟩ := h.ctx
  obtain ⟨hdq, ⟨hne, xs0, xr0, hks', hkr, hf', -, -⟩, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨-, xs, xr1, hks, hkr1, hf, -⟩ := h.xfer
  obtain ⟨x2, hx2, -, hsc2⟩ := ha.dest
  have pd : p ≠ d := h.xfer.1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, xs', -, hks', -⟩ := h.xfer
    rw [c, hq] at hks'; simp at hks'
  have sd : sc ≠ d := fun c => by rw [c, hkr1] at hsc; cases hsc
  have se : sc ≠ e := fun c => by rw [c, hq] at hsc; cases hsc
  have hsc1 : (xferStep σ p e d badge).kheap sc = some (.schedContext c n) := (ha.rest sc sd se).trans hsc
  have hp1 : (xferStep σ p e d badge).kheap p = some (.tcb xs) := (ha.rest p pd pe).trans hks
  have ep1 := h.owns xs hks
  have et : tcbAt (xferStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have ep' : tcbAt (xferStep σ p e d badge) p = xs := by simp only [tcbAt, hp1]
  have hq1 : NoSwitch (xferStep σ p e d badge) := h.quiet
  have don : (do let threadSc ← getTcbObjRef (Z := Unit) Tcb.tcbSchedContext p
                 schedContextDonate (the threadSc) d : SMonad Unit Unit) (xferStep σ p e d badge) =
      ({((), donStep (xferStep σ p e d badge) sc d p c n xs x2)}, False) := by
    rw [nd_bind_one (getTcbObjRef_eq hp1), ep1]
    exact schedContextDonate_eq hsc1 hcp hp1 hx2 pd hq1
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (xferStep σ p e d badge) = ({(none, xferStep σ p e d badge)}, False) := by
    rw [← hsc2]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault p (xferStep σ p e d badge) = ({(none, xferStep σ p e d badge)}, False) := by
    rw [← hf]; exact threadGet_eq _ hp1
  have kd : (donStep (xferStep σ p e d badge) sc d p c n xs x2).kheap d = some (.tcb { x2 with tcbSchedContext := some sc }) := by
    unfold donStep; rw [updK_kheap, Function.update_self]
  have dc : d ≠ (donStep (xferStep σ p e d badge) sc d p c n xs x2).curThread := by
    show d ≠ (donMid (xferStep σ p e d badge) p xs).curThread
    rw [donMid_cur]; exact h.dcur
  have ksc : (donStep (xferStep σ p e d badge) sc d p c n xs x2).kheap sc = some (.schedContext { c with scTcb := some d } n) := by
    unfold donStep
    rw [updK_kheap, Function.update_of_ne sd, updK_kheap, Function.update_self]
  have nq : NoSwitch (donStep (xferStep σ p e d badge) sc d p c n xs x2) := donMid_noSwitch hq1 p xs
  have run := runSw_out (c := { c with scTcb := some d }) kd dc rfl ksc hsp nq
  unfold sendIpc donSendStep
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false, true_and, NonDet.when, if_true, eq_self]
  rw [nd_bind_one don]
  rw [scAt_eq hsc1, et, ep']
  exact run

theorem donStep_kd (σ : State Unit) (sc d f : ObjRef) (c : SchedContext) (n : Nat) (xf xd : Tcb) :
    (donStep σ sc d f c n xf xd).kheap d = some (.tcb { xd with tcbSchedContext := some sc }) := by
  unfold donStep; rw [updK_kheap, Function.update_self]

/-- The heap facts of the donating Send at the state after the transfer, and its outcome in terms of them. -/
theorem donFacts {p e d sc : ObjRef} {cg : Bool} {σ : State Unit} (h : DonHead p e d cg sc σ) (badge : Badge) :
    ∃ c n xs x2, (xferStep σ p e d badge).kheap sc = some (.schedContext c n) ∧
      (xferStep σ p e d badge).kheap p = some (.tcb xs) ∧ (xferStep σ p e d badge).kheap d = some (.tcb x2) ∧
      donSendStep σ p e d badge sc = runSwStep (donStep (xferStep σ p e d badge) sc d p c n xs x2) d
        { x2 with tcbSchedContext := some sc } := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, -⟩ := h.ctx
  obtain ⟨-, xs, xr1, hks, hkr1, -⟩ := h.xfer
  have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
  obtain ⟨x2, hx2, -, -⟩ := ha.dest
  have pd : p ≠ d := h.xfer.1
  have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have sd : sc ≠ d := fun c => by rw [c, hkr1] at hsc; cases hsc
  have se : sc ≠ e := fun c => by rw [c, hq] at hsc; cases hsc
  have hsc1 : (xferStep σ p e d badge).kheap sc = some (.schedContext c n) := (ha.rest sc sd se).trans hsc
  have hp1 : (xferStep σ p e d badge).kheap p = some (.tcb xs) := (ha.rest p pd pe).trans hks
  refine ⟨c, n, xs, x2, hsc1, hp1, hx2, ?_⟩
  have et : tcbAt (xferStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have ep' : tcbAt (xferStep σ p e d badge) p = xs := by simp only [tcbAt, hp1]
  simp only [donSendStep, scAt_eq hsc1, et, ep']

/-- **A Send that donates its scheduling context to a waiting receiver respects reads** (registers only, receiver without a
Reply object or a scheduling context; `NoSwitch`, non-sporadic context). -/
theorem sendIpc_donate_reads_respects (aag : PASA L) (l : L) (p e d sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (block : Bool) (badge : Badge) (cg cgr : Bool) :
    ReadsRespects aag l (DonHead p e d cg sc) (sendIpc block false badge cg cgr true p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => donSendStep σ p e d badge sc)
    (fun σ h => congrArg Prod.fst (sendIpc_donate_out h block badge cgr)) (fun s t hI hA hs ht => ?_)
  have w := prefix_equiv hp hI hA hs.toRecvHead ht.toRecvHead badge
  obtain ⟨c, n, xs, x2, k1, k2, k3, es⟩ := donFacts hs badge
  obtain ⟨c', n', xs', x2', k1', k2', k3', et⟩ := donFacts ht badge
  rw [es, et]
  have D := donStep_equiv w.1 w.2 hp k2 k2' k1 k1' k3 k3'
  exact runSw_equiv D.1 D.2 hd (donStep_kd _ _ _ _ _ _ _ _) (donStep_kd _ _ _ _ _ _ _ _)

end

end Fl4ProofsA64.P4
