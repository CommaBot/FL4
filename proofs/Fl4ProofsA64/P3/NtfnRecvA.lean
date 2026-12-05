/-
P3 (aarch64, A64-P3-IPC gen 1): **`receive_signal` polling refines `receive_signal`** of `Fl4SpecA64` (`Z = Unit`;
x86 `P3/NtfnRecv`'s hypothesis-free part, ported):

* `receive_signal_poll`: polling (`blocking = false`) a notification that is not active writes 0 to the badge
  register (l4v `do_nbrecv_failed_transfer`); single spec outcome, no hypothesis on other subsystems;
* the store-side pieces of the active case: `set_badge_reg_rel` (the badge register written), `set_idle_rel` (an
  active notification made idle), and the spec's unfolding `receiveSignal_cap` / `receiveSignal_notActive`.

The active receive (`maybe_donate_sched_context`, the sporadic unblock check), the blocking receive (`schedule_tcb`,
`ntfn_append`, `maybe_return_sched_context`) and `complete_signal` involve the scheduler / SC relation (x86
`RecvHyps` over an abstract `SR`): gen 2, against `JAtZA`'s `SchedRelA` / `SchedRestA` instead of an abstract `SR`.

The receive's cap is a notification cap to `n` (`Cap.notificationCap (specPtr n) _ _`). No named premise.
-/
import Fl4ProofsA64.P3.NtfnQueueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

section SpecDefs
open Fl4SpecA64

/-- The spec's tail of `receive_signal` on an active notification (x86 `specRecvTail`). -/
def specRecvTail (t n : ObjRef) : SMonad Unit Unit := do
  maybeDonateSc t n
  let scPtr ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScTestRefillUnblockCheck scPtr

theorem badgeOf_setReg (x : Tcb) (v : Word) : badgeOf (setReg x badge_register v) = v := by
  simp [badgeOf, setReg, setRegUc, archTcbContextSet, archTcbContextGet]

theorem setReg_state (x : Tcb) (r : Register) (v : Word) : (setReg x r v).tcbState = x.tcbState := rfl

theorem setReg_prio (x : Tcb) (r : Register) (v : Word) : (setReg x r v).tcbPriority = x.tcbPriority := rfl

end SpecDefs

/-! ## Single writes -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64}

/-- Writing the badge register of a TCB. -/
theorem set_badge_reg_rel (hP : NPlaced T N) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : NtfnStateRel N T (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (v : U64) :
    NtfnStateRel N T (L.mem (L.wr s (badgeRegA t) v)) (updK σ (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register v.bv))) ∧
      WritesIn st s (L.wr s (badgeRegA t) v) (NWrite N T) ∧
      NtfnStep σ (updK σ (specPtr t) (.tcb (setReg x Fl4SpecA64.badge_register v.bv))) := by
  have hx := hR.at_tcb ht hk
  obtain ⟨hw, hoth⟩ := twr_wr (st := st) hP ht (K := 256#u64) (Or.inr (Or.inr rfl)) s v
  rw [← badgeRegA_eq] at hw hoth
  refine ⟨hR.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inr ⟨?_, ?_⟩) ⟨?_, ?_, ?_, ?_⟩, hw.foot,
    NtfnStep.tcb hk x.tcbState _⟩
  · rw [stA_eq, hoth _ (by simp) (by simp) (by simp)]
  · rw [tBlockA_eq, hoth _ (by simp) (by simp) (by simp)]
  · show (L.mem _ (stA t)).val = tsCode (setReg x _ _).tcbState
    rw [setReg_state, stA_eq, hoth _ (by simp) (by simp) (by simp), ← stA_eq]; exact hx.st
  · intro n' hn'
    rw [setReg_state] at hn'
    rw [tBlockA_eq, hoth _ (by simp) (by simp) (by simp), ← tBlockA_eq]; exact hx.blk n' hn'
  · show (L.mem _ (badgeRegA t)).bv = badgeOf (setReg x _ _)
    rw [badgeOf_setReg, rd_wr_eq (foot_breg hP ht).1]
  · show (L.mem _ (prioA t)).val = (setReg x _ _).tcbPriority.toNat
    rw [setReg_prio, prioA_eq', hoth _ (by simp) (by simp) (by simp), ← prioA_eq']; exact hx.prio

theorem zero_and3' : (obj.NTFN_IDLE &&& 3#u64) = 0#u64 := by rw [ntfn_consts.1]; decide

/-- Making an active notification idle (`set_state(NTFN_IDLE)`). -/
theorem set_idle_rel (hP : NPlaced T N) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : NtfnStateRel N T (L.mem s) σ) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0) :
    let s' := L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    NtfnStateRel N T (L.mem s') (updK σ (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) ∧
      WritesIn st s s' (NWrite N T) ∧
      NtfnStep σ (updK σ (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) := by
  intro s'
  have hna := hP.ntfn n hn
  have h : NWr st N T n s s' := by
    show NWr st N T n s (L.wr s (epTSA n) _); rw [epTSA_eq]; exact nwr_wr hP hn (by simp) (by simp) _ _
  have hx := hR.at_ntfn hn hk
  have hobj := hx.obj
  rw [hact] at hobj
  obtain ⟨-, hq, -⟩ := hobj
  rw [queueRel_nil_iff] at hq
  have ne_ts : ∀ K : U64, K.val < 40 → K.val % 8 = 0 → K ≠ 8#u64 →
      L.mem s' (core.num.U64.wrapping_add n K) = L.mem s (core.num.U64.wrapping_add n K) := by
    intro K hK hK8 hne
    show L.mem (L.wr _ (epTSA n) _) _ = _
    rw [epTSA_eq]
    exact rd_wr_ne (nword hP hn (by simp) (by simp)).1 (nword hP hn hK hK8).1
      (nwords_ne hna (by simp) (by omega) (Ne.symm hne))
  have e_head : L.mem s' (epHeadA n) = L.mem s (epHeadA n) := by rw [epHeadA_eq, ne_ts _ (by simp) (by simp) (by simp)]
  have e_ts : L.mem s' (epTSA n) = (L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64) :=
    rd_wr_eq (foot_ts hP hn).1
  have e_bound : L.mem s' (nBoundA n) = L.mem s (nBoundA n) := by
    rw [nBoundA_eq, ne_ts _ (by simp) (by simp) (by simp)]
  have e_sc : L.mem s' (nScA n) = L.mem s (nScA n) := by rw [nScA_eq, ne_ts _ (by simp) (by simp) (by simp)]
  refine ⟨hR.upd_ntfn hn _ h.ntfn (fun y hy => (h.tcb y hy).1) (fun y hy _ => (h.tcb y hy).2) ⟨?_, ?_, ?_, ?_⟩,
    h.foot, NtfnStep.ntfn hk rfl rfl⟩
  · show NtfnObjRel _ T n .idleNtfn
    refine ⟨?_, ?_⟩
    · rw [stOf, e_ts, ts_state]; exact zero_and3'
    · rw [queueRel_nil_iff]
      refine ⟨?_, ?_⟩
      · show L.mem s' (epHeadA n) = 0#u64
        rw [e_head]; exact hq.1
      · show L.mem s' (epTSA n) &&& ~~~3#u64 = 0#u64
        rw [e_ts, ts_end]; exact hq.2
  · show x.ntfnBoundTcb = _; rw [e_bound]; exact hx.bound
  · rw [e_bound]; exact hx.bound_mem
  · show x.ntfnSc = _; rw [e_sc]; exact hx.sc

end

/-! ## `receive_signal` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}

/-- The spec's `receive_signal` on a notification cap to `p`, unfolded to the
notification. -/
theorem receiveSignal_cap {σ : Fl4SpecA64.State Unit} {p t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Notification}
    (hk : σ.kheap p = some (.notification x)) (b : Fl4SpecA64.Badge) (r : Fl4SpecA64.CapRights) (blk : Bool) :
    Fl4SpecA64.receiveSignal (Z := Unit) t (.notificationCap p b r) blk σ =
      (match x.ntfnObj with
        | .activeNtfn badge => do
          Fl4SpecA64.asUser t <| Fl4SpecA64.setRegister Fl4SpecA64.badge_register badge
          Fl4SpecA64.setNotification p <| Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x
          specRecvTail t p
        | _ => Fl4SpecA64.receiveSignalBlocked t p blk) σ := by
  unfold Fl4SpecA64.receiveSignal
  dsimp only
  rw [nd_pure_bind', nd_bind_one (getNotification_eq hk)]
  rfl

/-- `receive_signal` on a notification that is not active is
`receive_signal_blocked`. -/
theorem receiveSignal_notActive {σ : Fl4SpecA64.State Unit} {p t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Notification}
    (hk : σ.kheap p = some (.notification x)) (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (b : Fl4SpecA64.Badge)
    (r : Fl4SpecA64.CapRights) (blk : Bool) :
    Fl4SpecA64.receiveSignal (Z := Unit) t (.notificationCap p b r) blk σ = Fl4SpecA64.receiveSignalBlocked t p blk σ := by
  rw [receiveSignal_cap hk]
  revert hna
  cases x.ntfnObj with
  | activeNtfn b' => intro h; exact absurd rfl (h b')
  | _ => intro _; rfl

/-- **Polling** a notification that is not active: the badge register gets
0. -/
theorem receive_signal_poll (hP : NPlaced T N) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hR : NtfnStateRel N T (L.mem s) σ) {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b) (cb : Fl4SpecA64.Badge) (cr : Fl4SpecA64.CapRights) :
    notification.receive_signal st ar s a t n false ⦃ r =>
      r.2 = a ∧ SingleRel (st := st) N T s σ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) false σ) r.1 ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨xt, hkt, -⟩ := hR.tcb t ht
  have hspec : Fl4SpecA64.receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) false σ =
      ({((), updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register 0)))}, False) := by
    rw [receiveSignal_cap hk]
    have : (match x.ntfnObj with
        | .activeNtfn badge => (do
          Fl4SpecA64.asUser (specPtr t) <| Fl4SpecA64.setRegister Fl4SpecA64.badge_register badge
          Fl4SpecA64.setNotification (specPtr n) <| Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x
          specRecvTail (specPtr t) (specPtr n) : Fl4SpecA64.SMonad Unit Unit)
        | _ => Fl4SpecA64.receiveSignalBlocked (specPtr t) (specPtr n) false) = Fl4SpecA64.receiveSignalBlocked (specPtr t) (specPtr n) false := by
      cases h : x.ntfnObj with
      | activeNtfn b => exact absurd h (hna b)
      | _ => rfl
    rw [this]
    unfold Fl4SpecA64.receiveSignalBlocked Fl4SpecA64.doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkt)]
    rfl
  have hst : stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING := by
    have := hx.obj
    cases h : x.ntfnObj with
    | idleNtfn => exact Or.inl (stOf_idle (T := T) (h ▸ this) rfl)
    | waitingNtfn q => exact Or.inr (stOf_waiting (T := T) (h ▸ this) rfl)
    | activeNtfn b => exact absurd h (hna b)
  obtain ⟨hR', hW, hS⟩ := set_badge_reg_rel hP hR ht hkt 0#u64
  unfold notification.receive_signal
  step
  rw [st_post, epState_eq] at *
  rcases hst with hst | hst
  · simp only [hst, ↓reduceIte, Bool.false_eq_true]
    step
    subst s1_post
    exact ⟨_, hspec, hR', hS, hW⟩
  · simp only [hst, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte,
      Bool.false_eq_true]
    step
    subst s1_post
    exact ⟨_, hspec, hR', hS, hW⟩

end

end

end Fl4ProofsA64.P3.Notif
