/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a plain Send that donates its scheduling context** (`canDonate`, the
receiver has none): `sendIpc block false badge cg cgr true p e` to a waiting receiver `d` with no Reply object. After the register
transfer, `schedContextDonate` moves the sender's context `sc` to `d` (`ConfDonate`), `d` runs, and `possibleSwitchTo d` enqueues it
(`ConfSwitch`). `d` is readable (the partner of a readable endpoint).

**Scope preconditions ([S], named in `DonHead`)**: `quiet` = `NoSwitch` (removed by the scheduler line); `sporadic`: the donated
context is not sporadic, so the refill test is a no-op (**removed by round 2 `ConfRefill`**). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSwitch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-! ### The thread running again with its (donated) scheduling context -/

/-- **[S] `sporadic`, removed by round 2 `ConfRefill`**: with a non-sporadic context the refill test is a no-op. -/
theorem ifSporadic_nop {σ : State Unit} {scp : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicCurScTestRefillUnblockCheck (Z := Unit) (some scp) σ = ({((), σ)}, False) := by
  unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getSchedContext_eq' hk), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun h => by simp [hs] at h)]
  exact np σ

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
  have hset : setThreadState (Z := Unit) d .running σ = ({((), updK σ d (.tcb { x with tcbState := .running }))}, False) := by
    rw [setThreadState_eq _ hk]
    unfold stsAct
    rw [if_neg (fun c => hdc c.1)]
  have kd : (updK σ d (.tcb { x with tcbState := .running })).kheap d = some (.tcb { x with tcbState := .running }) := by
    rw [updK_kheap, Function.update_self]
  have dsc : sc ≠ d := fun e => by rw [e, hk] at hsc; cases hsc
  have ksc : (updK σ d (.tcb { x with tcbState := .running })).kheap sc = some (.schedContext c n) := by
    rw [updK_kheap, Function.update_of_ne dsc]; exact hsc
  rw [nd_bind_one hset, nd_bind_one (getTcbObjRef_eq kd), hxs]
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
  obtain ⟨hdq, ⟨hne, xs, xr0, hks, hkr, hf, -, -⟩, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨x2, hx2, -, hsc2⟩ := ha.dest
  have pd : p ≠ d := h.xfer.1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, xs', -, hks', -⟩ := h.xfer
    rw [c, hq] at hks'; simp at hks'
  have sd : sc ≠ d := fun c => by rw [c, hkr] at hsc; cases hsc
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
  have ksc : (updK σ d (.tcb { x with tcbState := .running })).kheap sc = some (.schedContext c n) := by
    rw [updK_kheap, Function.update_of_ne dsc]; exact hsc
  rw [nd_bind_one hset, nd_bind_one (getTcbObjRef_eq kd), hxs]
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
  obtain ⟨hdq, ⟨hne, xs, xr0, hks, hkr, hf, -, -⟩, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨x2, hx2, -, hsc2⟩ := ha.dest
  have pd : p ≠ d := h.xfer.1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, xs', -, hks', -⟩ := h.xfer
    rw [c, hq] at hks'; simp at hks'
  have sd : sc ≠ d := fun c => by rw [c, hkr] at hsc; cases hsc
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
  have dc : d ≠ (donStep (xferStep σ p e d badge) sc d p c n xs x2).curThread := fun e' => by
    unfold donStep donMid at e'
    split_ifs at e' <;> exact h.dcur e'
  have ksc : (donStep (xferStep σ p e d badge) sc d p c n xs x2).kheap sc = some (.schedContext { c with scTcb := some d } n) := by
    unfold donStep
    rw [updK_kheap, Function.update_of_ne sd.symm, updK_kheap, Function.update_self]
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

end

end Fl4ProofsA64.P4
