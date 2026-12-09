/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 1c, witness for `cancelBadgedSends_rr`** at `DetExt` (policy `gD`, no `gF`).

The family `wU o` is `vS o` (`ConfWitFfArm`) with the endpoint `2` a **non-empty send queue** `sendEP [5]` and the thread `5` blocked sending on it with badge `1` (`tB`, no scheduling context). The two runs differ in the hidden
notification `0`. `cancelBadgedSends 2 1` dequeues `5` (the badge matches), restarts it and runs `rescheduleRequired`: one outcome in each run (`out o`), both `PasRefined`, `ReadsEquiv` / `AffectsEquiv` by `cancelBadgedSends_rr`
itself, and different. No premises.
-/
import Fl4ProofsA64.P4.ConfWitFfArm
import Fl4ProofsA64.P4.ConfInvCancelBadged

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

def plB : SenderPayload := ⟨1, false, false, false⟩
def tB : Tcb := { tW frR with tcbState := .blockedOnSend 2 plB }
def tR : Tcb := { tB with tcbState := .restart }

theorem tB_wit : WitTcb tB :=
  { c1 := Or.inl rfl, c2 := rfl, c3 := frR_wit, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl, sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl,
    st := stAuth_send (by decide) plB, rr := fun _ _ _ h => (by cases h), bn := fun _ h => (by cases h), buf := Nat.zero_mod _ }

theorem tR_wit : WitTcb tR :=
  { c1 := Or.inl rfl, c2 := rfl, c3 := frR_wit, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl, sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl,
    st := fun o a h => (by simp [tR, tcbStToAuth] at h), rr := fun _ _ _ h => (by cases h), bn := fun _ h => (by cases h), buf := Nat.zero_mod _ }

def eB : Endpoint := .sendEP [5]

theorem updK_comm' (σ : State Unit) {p q : ObjRef} (h : p ≠ q) (a b : KernelObject) : updK (updK σ p a) q b = updK (updK σ q b) p a := by
  simp only [updK]
  rw [Function.update_comm h]

def wU (o : Notification) : State Unit := updK (updK (vS o) 2 (.endpoint eB)) 5 (.tcb tB)

theorem wU_witSt {o : Notification} (h : o.ntfnSc = none) : WitSt (wU o) :=
  ((vS_witSt h).upd 2 (Or.inr (Or.inr (Or.inl ⟨_, rfl, by decide⟩)))).upd 5 (Or.inr (Or.inl ⟨_, rfl, by decide, tB_wit⟩))

theorem wU_n0 (o o' : Notification) : wU o' = updK (wU o) 0 (.notification o') := by
  unfold wU
  rw [vS_n0 o o', updK_comm' _ (show (0 : ObjRef) ≠ 2 by decide), updK_comm' _ (show (0 : ObjRef) ≠ 5 by decide)]

def sD (o : Notification) : State DetExt := emb (wU o)

theorem sD_k5 (o : Notification) : (sD o).kheap 5 = some (.tcb tB) := by simp [sD, wU, emb_kheap, updK_kheap]

theorem sD_k2 (o : Notification) : (sD o).kheap 2 = some (.endpoint eB) := by
  simp [sD, wU, emb_kheap, updK_kheap, Function.update_of_ne (show (2 : ObjRef) ≠ 5 by decide)]

theorem sD_k0 (o : Notification) : (sD o).kheap 0 = some (.notification o) := by
  show (wU o).kheap 0 = _
  simp only [wU, updK_kheap]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  simp [vS_kheap, uK]

def S1 (o : Notification) : State DetExt := updK (updK (sD o) 2 (.endpoint (epDeq eB 5))) 5 (.tcb tR)
def S2 (o : Notification) : State DetExt := stsAct (S1 o) 5
def out (o : Notification) : State DetExt := schedUpd (S2 o) .chooseNewThread

theorem S2_k5 (o : Notification) : (S2 o).kheap 5 = some (.tcb tR) := by simp [S2, S1, stsAct_kheapD, updK_kheap]

theorem noSw (o : Notification) : NoSwitch (S2 o) := fun p h => by
  have h1 := stsAct_actD (σ := S1 o) (t := 5) h
  have e : (S1 o).schedulerAction = .resumeCurThread := rfl
  rw [e] at h1; cases h1

theorem rab_eq (o : Notification) : removeAndRestartBadgedThread (Z := DetExt) 5 2 1 (sD o) = ({((), S2 o)}, False) := by
  have hk1 : (updK (sD o) 2 (.endpoint (epDeq eB 5))).kheap 5 = some (.tcb tB) := by
    rw [updK_kheap, Function.update_of_ne (by decide)]; exact sD_k5 o
  unfold removeAndRestartBadgedThread
  rw [nd_bind_one (getThreadState_eq (sD_k5 o))]
  unfold NonDet.when
  rw [if_pos (show blockingIpcBadge tB.tcbState = 1 from rfl)]
  rw [nd_bind_one (tcbEpDequeue_eq (sD_k2 o) (show (5 : ObjRef) ∈ eB.epQueue from List.mem_singleton_self 5))]
  unfold restartThreadIfNoFault
  rw [nd_bind_one (threadGet_eqAD _ hk1)]
  rw [if_pos (show tB.tcbFault = none from rfl)]
  rw [nd_bind_one (setThreadState_eq .restart hk1)]
  have kS : (stsAct (updK (updK (sD o) 2 (.endpoint (epDeq eB 5))) 5 (.tcb { tB with tcbState := .restart })) 5).kheap 5 = some (.tcb tR) := by
    simp [stsAct_kheapD, updK_kheap, tR]
  rw [nd_bind_one (getTcbObjRef_eq kS)]
  rw [nd_bind_one (ifSporadicAssert_nopD (fun scp h => by cases h))]
  rw [Fl4ProofsA64.P3.Sched.possibleSwitchTo_unfoldAD kS, if_neg (fun h => h.1 rfl)]
  rfl

theorem cb_mem (o : Notification) : ((), out o) ∈ ((cancelBadgedSends 2 1 : SMonad DetExt Unit) (sD o)).1 := by
  unfold cancelBadgedSends
  refine mem_bind_ndD (x := (eB, sD o)) (by rw [getEndpoint_eq (sD_k2 o)]; exact Set.mem_singleton _) ?_
  refine mem_bind_ndD (x := ((), S2 o)) ?_ ?_
  · refine mem_bind_ndD (x := ((), S2 o)) (by show ((), S2 o) ∈ ((removeAndRestartBadgedThread 5 2 1 : SMonad DetExt Unit) (sD o)).1; rw [rab_eq]; exact Set.mem_singleton _) ?_
    exact Set.mem_singleton _
  · rw [rescheduleRequired_eq (noSw o)]; exact Set.mem_singleton _

theorem sD_swOk {L : Type} (aag : PASA L) (o : Notification) : SwOk aag (sD o) := fun p hp => by
  have e : (sD o).schedulerAction = .resumeCurThread := rfl
  rw [e] at hp; cases hp

theorem sD_tcbOk {L : Type} (aag : PASA L) (o : Notification) : TcbOk aag (sD o) := by
  intro p x sc hk hx
  change (wU o).kheap p = some (.tcb x) at hk
  simp only [wU, updK_kheap, vS_kheap, uK, Function.update_apply] at hk
  split_ifs at hk <;> first
    | (cases hk; simp [tU, tW, tB, tcbF, defaultTcb, setReg, setRegUc] at hx)
    | (exfalso; cases hk)

theorem sD_cbInv (o : Notification) : CbInv (wAag gD ExL.lo) 2 (sD o) eB.epQueue := by
  refine ⟨sD_swOk _ o, sD_tcbOk _ o, List.nodup_singleton 5, fun u hu => ?_⟩
  obtain rfl : u = 5 := List.mem_singleton.1 hu
  exact ⟨canRead_of_owned (lo_owned (by decide)), tB, eB, sD_k5 o, Or.inl ⟨plB, rfl⟩, sD_k2 o, List.mem_singleton_self 5⟩

theorem out_ref (o : Notification) (h : o.ntfnSc = none) : PasRefined (wAag gD ExL.lo) (out o) := by
  refine pasRefined_trunc.1 (wit_refinedD (σ := trunc (out o)) ?_)
  have S := ((wU_witSt h).upd 2 (ko := .endpoint (epDeq eB 5)) (Or.inr (Or.inr (Or.inl ⟨_, rfl, by decide⟩)))).upd 5 (ko := .tcb tR)
    (Or.inr (Or.inl ⟨_, rfl, by decide, tR_wit⟩))
  refine S.of_eq ?_ ?_ ?_ ?_
  all_goals first
    | (show (out o).kheap = _
       simp only [out, schedUpd, S2, S1, stsAct_kheapD, sD, wU, emb_kheap, updK_kheap, updK, emb]
       first | rfl | (funext x; simp only [Function.update_apply]; split_ifs <;> simp_all))
    | (unfold out schedUpd S2 S1 stsAct; split_ifs <;> rfl)

theorem out_k0 (o : Notification) : (out o).kheap 0 = some (.notification o) := by
  show (stsAct (S1 o) 5).kheap 0 = _
  rw [stsAct_kheapD]
  simp only [S1, updK_kheap]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact sD_k0 o

/-- **The `cancelBadgedSends` witness at `DetExt`** (diagonal policy `gD`): a non-empty send queue whose thread has the matching badge is dequeued and restarted; in two runs that differ in the hidden notification `0`,
`cancelBadgedSends_rr` gives `ReadsEquiv` / `AffectsEquiv`, both outcomes are `PasRefined`, and they differ. -/
theorem cancelBadged_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined (wAag gD ExL.lo) (sD o) ∧ PasRefined (wAag gD ExL.lo) (sD o') ∧
    ReadsEquiv (wAag gD ExL.lo) (sD o) (sD o') ∧ sD o ≠ sD o' ∧
    ∃ x y : Unit × State DetExt, x ∈ ((cancelBadgedSends 2 1 : SMonad DetExt Unit) (sD o)).1 ∧ y ∈ ((cancelBadgedSends 2 1 : SMonad DetExt Unit) (sD o')).1 ∧
      PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have hI : ReadsEquiv (wAag gD ExL.lo) (wU o) (wU o') := by
    rw [wU_n0 o o, wU_n0 o o']
    exact (ReadsEquiv.refl (wAag gD ExL.lo) (wU o)).write_unobs (NonArch.notification o) (NonArch.notification o') gD_hidden
  have hA : AffectsEquiv (wAag gD ExL.lo) ExL.lo (wU o) (wU o') := by
    rw [wU_n0 o o, wU_n0 o o']
    have h2 : AffectsEquiv (wAag gD ExL.lo) ExL.lo (wU o) (wU o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gD_hidden h.2
  have hI' : ReadsEquiv (wAag gD ExL.lo) (sD o) (sD o') := ReadsEquiv.emb hI
  have hA' : AffectsEquiv (wAag gD ExL.lo) ExL.lo (sD o) (sD o') := AffectsEquiv.emb hA
  have hne' : sD o ≠ sD o' := fun h => hne (by
    have := congrArg (fun σ : State DetExt => σ.kheap 0) h
    simp only [sD_k0] at this
    exact KernelObject.notification.inj (Option.some.inj this))
  have key := cancelBadgedSends_rr (wAag gD ExL.lo) ExL.lo hI' hA' (e := 2) (b := 1) (sD_k2 o) (sD_k2 o') ⟨sD_swOk _ o, sD_tcbOk _ o⟩
    ⟨sD_swOk _ o', sD_tcbOk _ o'⟩ (sD_cbInv o) (sD_cbInv o') (cb_mem o) (cb_mem o')
  refine ⟨pasRefined_emb.2 (wit_refinedD (wU_witSt ho)), pasRefined_emb.2 (wit_refinedD (wU_witSt ho')), hI', hne', ((), out o), ((), out o'),
    cb_mem o, cb_mem o', out_ref o ho, out_ref o' ho', key.1, key.2.1, fun h => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [out_k0] at this
  exact KernelObject.notification.inj (Option.some.inj this)

end

end Fl4ProofsA64.P4
