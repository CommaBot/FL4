/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the donating-notification witness, part 3: delivery of a pending badge**.
`xwns_deliver`: the premises of `xnsc_completeSignal_rr` hold, `completeSignal` runs on both sides with the context donated,
and the exits are `PasRefined`, related and different. The context is not sporadic, so the refill check does not run.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitNtfnScRunX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwns_ntA (bd : Badge) : Notification := { defaultNotification with ntfnObj := .activeNtfn bd, ntfnSc := some xwns_sc }
def xwns_ntD (bd : Badge) : Notification := ntfnObjUpdate (fun _ => .idleNtfn) (xwns_ntA bd)
def xwns_xU : Tcb := { defaultTcb xwp_loD with tcbState := .running }
def xwns_xB (bd : Badge) : Tcb := setReg xwns_xU badge_register bd

theorem xwns_xB_tcb (bd : Badge) : XwnsTcb (xwns_given (xwns_xB bd)) :=
  ⟨rfl, rfl, by simp [xww_ObjL, xwns_xB, setReg, xwns_xU, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD, xwns_loS,
    tcbSchedContextUpdate], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem xwns_del_ok (bd : Badge) : XwnsOk (xwns_ntA bd) xwns_xU xwns_c ∧ XwnsOk (xwns_ntD bd) (xwns_xB bd) xwns_c ∧
    XwnsOk (xwns_ntD bd) (xwns_given (xwns_xB bd)) xwns_c1 := by
  have o : xww_ObjL wAagSX xwns_d (.tcb xwns_xU) := by
    simp [xww_ObjL, xwns_xU, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD]
  have o' : xww_ObjL wAagSX xwns_d (.tcb (xwns_xB bd)) := by
    simp [xww_ObjL, xwns_xB, setReg, xwns_xU, defaultTcb, tcbStToAuth, xwp_domLo, xwns_loD]
  exact ⟨⟨⟨o, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun s h => (Option.some.inj h).symm, xwns_ctxOk.1⟩,
    ⟨⟨o', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun s h => (Option.some.inj h).symm, xwns_ctxOk.1⟩,
    ⟨(xwns_xB_tcb bd).obj, fun s h => (Option.some.inj h).symm, xwns_ctxOk.2⟩⟩

theorem xwns_prefix (q : Priority) (bd : Badge) :
    updK (updK (xwns_T q (xwns_ntA bd) xwns_xU xwns_c) xwns_d (.tcb (xwns_xB bd))) xwns_n (.notification (xwns_ntD bd)) =
      xwns_T q (xwns_ntD bd) (xwns_xB bd) xwns_c := by
  rw [xwns_updD, xwns_updN]

theorem xwns_delOk (q : Priority) (bd : Badge) :
    XnscComplete wAagSX ExL.lo xwns_d xwns_n (xwns_T q (xwns_ntA bd) xwns_xU xwns_c) := by
  refine { thread := ⟨_, xwns_kd _ _ _ _⟩, ntfn := ⟨_, bd, xwns_kn _ _ _ _, rfl⟩, tail := fun x nt badge k1 k2 ha => ?_ }
  have ex : xwns_xU = x := KernelObject.tcb.inj (Option.some.inj ((xwns_kd q _ _ _).symm.trans k1))
  have en : xwns_ntA bd = nt := KernelObject.notification.inj (Option.some.inj ((xwns_kn q _ _ _).symm.trans k2))
  rw [← en] at ha
  have eb : bd = badge := Ntfn.activeNtfn.inj ha
  rw [← en, ← ex, ← eb]
  have p := xwns_prefix q bd
  unfold xwns_xB xwns_ntD at p
  rw [p]
  have don := xwns_donate (q := q) (nt := xwns_ntD bd) (x := xwns_xB bd) (xwns_xB_tcb bd) rfl rfl
  refine ⟨xwns_don (xwns_del_ok bd).2.1 rfl (xwns_del_ok bd).2.2, fun a ha' => ?_⟩
  have h : a ∈ ((maybeDonateSc xwns_d xwns_n : SMonad DetExt Unit) (xwns_T q (xwns_ntD bd) (xwns_xB bd) xwns_c)).1 := ha'
  rw [don] at h
  rw [show a = ((), xwns_T q (xwns_ntD bd) (xwns_given (xwns_xB bd)) xwns_c1) from Set.mem_singleton_iff.mp h]
  refine ⟨⟨_, xwns_kd _ _ _ _, fun sc h' => ?_⟩, _, xwns_kn _ _ _ _⟩
  rw [← Option.some.inj (show some xwns_sc = some sc from h')]
  exact ⟨xwp_read (by decide), xwp_read (p := xwp_s1) (by decide)⟩

theorem xwns_delRun (q : Priority) (bd : Badge) :
    completeSignal (Z := DetExt) xwns_n xwns_d (xwns_T q (xwns_ntA bd) xwns_xU xwns_c) =
      ({((), xwns_T q (xwns_ntD bd) (xwns_given (xwns_xB bd)) xwns_c1)}, False) := by
  have reg : asUser (Z := DetExt) xwns_d (setRegister badge_register bd) (xwns_T q (xwns_ntA bd) xwns_xU xwns_c) =
      ({((), xwns_T q (xwns_ntA bd) (xwns_xB bd) xwns_c)}, False) := by
    rw [asUser_setRegister_eq _ _ (xwns_kd q _ _ _), xwns_updD]
    rfl
  have sn : setNotification (Z := DetExt) xwns_n (xwns_ntD bd) (xwns_T q (xwns_ntA bd) (xwns_xB bd) xwns_c) =
      ({((), xwns_T q (xwns_ntD bd) (xwns_xB bd) xwns_c)}, False) := by
    rw [setNotification_eq _ (xwns_kn q _ _ _), xwns_updN]
  have don := xwns_donate (q := q) (nt := xwns_ntD bd) (x := xwns_xB bd) (xwns_xB_tcb bd) rfl rfl
  have e : getNotification (Z := DetExt) xwns_n (xwns_T q (xwns_ntA bd) xwns_xU xwns_c) =
      ({(xwns_ntA bd, xwns_T q (xwns_ntA bd) xwns_xU xwns_c)}, False) := getNotification_eq (xwns_kn q _ _ _)
  unfold completeSignal
  rw [nd_bind_one e]
  show (asUser xwns_d (setRegister badge_register bd) >>= _) _ = _
  rw [nd_bind_one reg]
  show (setNotification xwns_n (xwns_ntD bd) >>= _) _ = _
  rw [nd_bind_one sn, nd_bind_one don, nd_bind_one (xsc_getTcbObjRef (xwns_kd q _ _ _) _)]
  show NonDet.maybeM _ (some xwns_sc) _ = _
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_getScG (xwns_ks q _ _ _))]
  unfold NonDet.when
  rw [if_neg (show ¬ xwns_c1.scSporadic = true from Bool.false_ne_true)]
  rfl

/-- **Delivery of a pending badge donates**. -/
theorem xwns_deliver (bd : Badge) : xwe_Joint (xwns_T 0 (xwns_ntA bd) xwns_xU xwns_c) (xwns_T 1 (xwns_ntA bd) xwns_xU xwns_c) ∧
    ∃ u v : State DetExt,
    completeSignal (Z := DetExt) xwns_n xwns_d (xwns_T 0 (xwns_ntA bd) xwns_xU xwns_c) = ({((), u)}, False) ∧
    completeSignal (Z := DetExt) xwns_n xwns_d (xwns_T 1 (xwns_ntA bd) xwns_xU xwns_c) = ({((), v)}, False) ∧
    PasRefined wAagSX u ∧ PasRefined wAagSX v ∧ u ≠ v ∧ ReadsEquivX wAagSX u v ∧ AffectsEquivX wAagSX ExL.lo u v := by
  have j := xwns_joint (xwns_del_ok bd).1
  obtain ⟨-, -, hI, hA, -⟩ := id j
  have h := xnsc_completeSignal_rr wAagSX ExL.lo xwns_d xwns_n (xwp_read (by decide)) (xwp_read (by decide))
    _ _ hI hA (xwns_delOk 0 bd) (xwns_delOk 1 bd) _ (by rw [xwns_delRun]; rfl) _ (by rw [xwns_delRun]; rfl)
  have ex := xwns_joint (xwns_del_ok bd).2.2
  exact ⟨j, _, _, xwns_delRun 0 bd, xwns_delRun 1 bd, ex.1, ex.2.1, ex.2.2.2.2.2.2, h.2⟩

end

end Fl4Proofs.P4
