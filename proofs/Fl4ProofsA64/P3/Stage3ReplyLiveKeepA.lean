/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the live Reply joint with the record's exports**, the sibling of
`Endp.do_reply_transfer_fullA` for a fault-free receiver, a fault-free sender without an extra-cap insert, and a
receiver whose timeout handler is no endpoint cap.

* **`do_reply_transfer_keepA`**: besides `IpcSchedRelA` and the (narrow, `ReplyFootW`) write set it exports
  `EpStateRel`, `ReplyStackRelA` (over a stack contained in the old one) and the spec keeps `IpcKeepA`, `SInvXA`,
  `SIdleA`, `SchedValidA`, `QSendA` and the user-memory frame.

Premises: those of `do_reply_transfer_jointA` ([S] `hlocal`, `unb`; [P] `hmb`), the tail locality `tailS` (stated at
the reached state, with the spec keeps and the write set), the case selectors `hfs`, `hcaps`, `hfr`, `hto`, and record
facts at the entry (`hback`, `hinv`, `hI`, `hSV`, `hA`, `hsw`, `hnq`, `hcur`, `hal`). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyKeepSpecA
import Fl4ProofsA64.P3.Stage3RqDomPrioA
import Fl4ProofsA64.P3.Stage3ReplyRemQA
import Fl4ProofsA64.P3.Stage3ReplyTmoMidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem reachedRA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The `Running` write of an `Inactive` thread keeps the endpoint relation. -/
theorem epRel_runningA {s s' : S} {σ σ' : State Unit} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) (E0 : EpStateRel Z.T E R Bf (L.mem s) σ)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hx : x.tcbState = .inactive)
    (hkh : σ'.kheap = Function.update σ.kheap (specPtr t) (some (.tcb { x with tcbState := .running })))
    (hm : σ'.machineState = σ.machineState) (hst : (L.mem s' (stA t)).val = tsCode ThreadState.running)
    (w : WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    EpStateRel Z.T E R Bf (L.mem s') σ' := by
  have hT : TcbRelE R (L.mem s) t x := by
    obtain ⟨y, hy, h⟩ := E0.tcb t ht
    rw [hk] at hy
    cases hy
    exact h
  have h0 : (L.mem s (stA t)).val = 0 := by rw [hT.st, hx]; rfl
  have nq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz hmem
    obtain ⟨z', hz', hr⟩ := E0.ep e he
    rw [hz] at hz'
    cases hz'
    have key : ∀ (xs : List U64) (k : Nat), k ≠ 0 → (∀ y ∈ xs, QueuedOn (L.mem s) e k y) →
        specPtr t ∈ xs.map specPtr → False := by
      intro xs k hk0 hq hmm
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 hmm
      have := (hq y hy).1
      rw [specPtr_inj ey, h0] at this
      exact hk0 this.symm
    cases z with
    | idleEP => cases hmem
    | sendEP q =>
      obtain ⟨-, xs, -, eq, -, hq⟩ := hr
      rw [Endpoint.epQueue, eq] at hmem
      exact key xs 4 (by omega) hq hmem
    | recvEP q =>
      obtain ⟨-, xs, -, eq, -, hq⟩ := hr
      rw [Endpoint.epQueue, eq] at hmem
      exact key xs 3 (by omega) hq hmem
  have node : ∀ b, EFoot Z.T E R Bf b → b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    intro b hb e
    refine endpFootOffWrite H P hb ?_
    rw [e]
    exact Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
  have hA : Agree (L.mem s) (L.mem s') (fun b => EFoot Z.T E R Bf b ∧ ¬ TF t b) := by
    intro b ha hb
    refine w.2.2 b ha fun h => ?_
    rcases h with h | h
    · refine hb.2 ?_
      rw [h]
      exact (a_st (PE.tcb t ht)).2
    · exact node b hb.1 h
  have hT' : TcbRelE R (L.mem s') t { x with tcbState := .running } := by
    refine TcbRelE.with_state (PE.tcb t ht) hT .running (by decide) hst fun b ha hb => w.2.2 b ha fun h => ?_
    rcases h with h | h
    · exact hb.2 (by rw [h])
    · exact node b (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl hb.1⟩))) h
  have U := EpStateRel.upd_tcb E0 PE ht _ hA (Or.inl nq) hT'
  refine U.frame PE (fun _ _ _ => rfl) ⟨fun p y h => ?_, fun p y h => ⟨y, ?_, rfl⟩,
    fun p y h => ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [hkh]; exact h
  · rw [hkh]; exact h
  · rw [hkh]; exact h
  · rw [hm]; rfl

set_option maxHeartbeats 1000000 in
/-- **The live Reply with the record's exports, the timeout send handed to `tmo`** (module docstring). -/
theorem do_reply_transfer_keepTA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64} {n : Nat}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sender r t : U64} {grant : Bool} (hr : r ∈ R) (hs : sender ∈ Z.T) (ht : t ∈ Z.T)
    (hne : sender ≠ t)
    {xt xs : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hks : σ.kheap (specPtr sender) = some (.tcb xs))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hfr : xt.tcbFault = none)
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      y.scTcb = some (specPtr t))
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hSV : SchedValidA σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hcur : specPtr t ≠ σ.curThread) (hsact : SActA σ)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → BoundActive (specPtr t) σ4 →
      SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 →
      WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler))
    {RT : S → A → State Unit → Prop}
    (tmo : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 stack4 (x : Tcb),
      ReplyTmoMidA st Z m κ E R Bf s σ σ t (ReplyNwA (st := st) Z m σ s R r t Bf) s4 σ4 Q4 R4 stack4 x →
      ∀ sc y k (badge : U64), L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
      σ4.kheap (scNameA m sc) = some (.schedContext y k) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true →
      faults.handle_timeout st ar s4 a t (.Timeout badge) ⦃ o =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧ RT o.1 o.2 σ' ⦄) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ5,
      ((), σ5) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧ ((∃ stack', out.2 = a ∧
      IpcSchedRelA st Z m κ out.1 σ5 ∧
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ5 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ5 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA σ σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧ QSendA σ σ5 ∧
      (∃ y2 : Tcb, y2.tcbIpcframe = xt.tcbIpcframe ∧ y2.tcbIpcBuffer = xt.tcbIpcBuffer ∧
        UFrA (BufBytesA (ipcBufOfA true y2)) σ σ5) ∧
      WritesIn st s out.1 (ReplyNwA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 ∧ σ5.kheap = σ4.kheap ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running) ∧
        (∀ u, σ4.schedulerAction ≠ .switchThread u) ∧ ReplyExitA (specPtr t) (specPtr r) σ σ4 σ5) ∧ RepEndA σ σ5) ∨ RT out.1 out.2 σ5) ⦄ := by
  have hrt : xr.replyTcb = optRef (L.mem s (Endp.rTcbA r)) := by
    obtain ⟨x, hx, h⟩ := HE.reply r hr
    rw [hkr] at hx
    cases hx
    exact h
  obtain ⟨hw0, hwt⟩ := optRef_some (hrt.symm.trans hb)
  have hw : L.mem s (Endp.rTcbA r) = t := specPtr_inj hwt
  have htr : obj.Reply.tcb st r s = ok t :=
    (eq_of_spec_fd (obj.Reply.tcb.spec (st := st) s r)).trans (by rw [hw])
  have hn : t ≠ 0#u64 := hw ▸ hw0
  have hrel : TcbRelE R (L.mem s) t xt := by
    obtain ⟨x, hx, h⟩ := HE.tcb t ht
    rw [hkt] at hx
    cases hx
    exact h
  have hsr : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY := by
    have hsw' : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY := by
      apply UScalar.eq_of_val_eq
      rw [hrel.st, hst]
      unfold sched.TS_BLOCKED_ON_REPLY
      rfl
    exact (eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)).trans (by rw [hsw'])
  have hD : RqDomPrio σ := rqDomPrio_of_schedA H
  refine do_reply_transfer_liveA
    (M1 := fun s1 a1 σ1 => a1 = a ∧ replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      replyUnblockProgramA st s1 t ⦃ s2 => ∃ σ2,
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ∧ WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) ⦄)
    (M2 := fun s2 a1 σ2 => a1 = a ∧ (∃ σ1, replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False)) ∧ ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ∧
      WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t))
    (M3 := fun s4 a4 σ4 ft fault => a4 = a ∧ ft = fl4_abi.consts.fault.NullFault ∧ fault = none ∧
      ∃ σ1 σ2 σ3 stack' Q R' x y2 ys,
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        (∃ s2 : S, StateRelA Z.th (L.mem s2) σ2 ∧ SlotsValidA Z.th (L.mem s2)) ∧
        σ2.kheap (specPtr sender) = some (.tcb ys) ∧ σ2.kheap (specPtr t) = some (.tcb y2) ∧
        ys.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false ys = none ∨
          unat (dataToMessageInfo (ys.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∧
        y2.tcbIpcframe = xt.tcbIpcframe ∧ y2.tcbIpcBuffer = xt.tcbIpcBuffer ∧
        (∀ rb, ipcBufOfA true y2 = some rb → (bufAddr rb 0).toNat % 8 = 0) ∧
        ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1 ∧
        RqDomPrio σ3 ∧ ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1 ∧
        SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧ StEqA Z.T (L.mem s4) σ4 ∧
        σ4.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = .running ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        EpStateRel Z.T E R Bf (L.mem s4) σ4 ∧ ReplyStackRelA (L.mem s4) R Z.C σ4 (scNameA m) stack' ∧
        WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ4 ∧
        WritesIn st s s4 (ReplyNwA (st := st) Z m σ s R r t Bf))
    (R := fun s' a' σ' => (∃ stack', a' = a ∧ IpcSchedRelA st Z m κ s' σ' ∧
      WritesIn st s s' (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ' ∧
      EpStateRel Z.T E R Bf (L.mem s') σ' ∧ ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA σ σ' ∧ SInvXA σ' m n ∧ SIdleA σ' m n ∧ SchedValidA σ' ∧ QSendA σ σ' ∧
      (∃ y2 : Tcb, y2.tcbIpcframe = xt.tcbIpcframe ∧ y2.tcbIpcBuffer = xt.tcbIpcBuffer ∧
        UFrA (BufBytesA (ipcBufOfA true y2)) σ σ') ∧
      WritesIn st s s' (ReplyNwA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 ∧ σ'.kheap = σ4.kheap ∧
        EpStateRel Z.T E R Bf (L.mem s') σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running) ∧
        (∀ u, σ4.schedulerAction ≠ .switchThread u) ∧ ReplyExitA (specPtr t) (specPtr r) σ σ4 σ') ∧ RepEndA σ σ') ∨ RT s' a' σ')
    hkr hb hkt hst htr hn hsr ?_ ?_ ?_ ?_
  · refine WP.spec_mono (replyRemoveThenUnblockQA (ar := ar) a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal
      unb hoff hSt hV hC hNative) ?_
    rintro out ⟨σ1, h1, ha, hU⟩
    exact ⟨σ1, h1, ha, h1, hU⟩
  · rintro s1 a1 σ1 ⟨ha, h1, hU⟩
    refine WP.spec_mono hU ?_
    rintro s2 ⟨σ2, h2, hM⟩
    exact ⟨σ2, h2, ha, ⟨σ1, h1, h2⟩, hM⟩
  · rintro s2 a1 σ2 ft ⟨ha1, ⟨σ1, h1, h2⟩, hM⟩ hft
    obtain ⟨⟨Q1, R1, stack', H2, E2, S2, -, keep, hSt2, hV2, hC2, hN2, ⟨y2, hy2, hy2s⟩, wm, szm⟩, wn⟩ := id hM
    have hrel2 : TcbRelE R (L.mem s2) t y2 := by
      obtain ⟨x, hx, h⟩ := E2.tcb t ht
      rw [hy2] at hx
      cases hx
      exact h
    obtain ⟨ys, st1, sc1, hys, eys⟩ := keep.2.2 _ xs hks
    obtain ⟨yt, st2, sc2, hyt, eyt⟩ := keep.2.2 _ xt hkt
    have e2 : yt = y2 := by
      rw [hy2] at hyt
      exact (KernelObject.tcb.inj (Option.some.inj hyt)).symm
    subst e2
    have hf2 : yt.tcbFault = none := by rw [eyt]; exact hfr
    have h0 : ft = fl4_abi.consts.fault.NullFault := by
      rw [hft]
      exact (hrel2.fault0.2 hf2).trans (by unfold fl4_abi.consts.fault.NullFault; rfl)
    subst h0
    have hfys : ys.tcbFault = none := by rw [eys]; exact hfs
    have hcys : grant = false ∨ ipcBufOfA false ys = none ∨
        unat (dataToMessageInfo (ys.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0 := by
      rw [eys]; exact hcaps
    have hif : yt.tcbIpcframe = xt.tcbIpcframe := by rw [eyt]
    have hib : yt.tcbIpcBuffer = xt.tcbIpcBuffer := by rw [eyt]
    have hbuf : ipcBufOfA true yt = ipcBufOfA true xt := by rw [eyt]; rfl
    have hu2 : ∀ rp, ipcBufOfA true yt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ2 := by
      intro rp hrp k hk
      rw [hbuf] at hrp
      have hin := hu rp hrp k hk
      unfold inUserFrame at hin ⊢
      obtain ⟨sz, hsz⟩ := hin
      exact ⟨sz, keep.2.1 _ _ hsz (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩
    let Rb : S → A → State Unit → Prop := fun s4 a4 σ4 => a4 = a1 ∧ ∃ σ3 Q R' x,
          ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1 ∧
          RqDomPrio σ3 ∧ ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1 ∧
          SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧ StEqA Z.T (L.mem s4) σ4 ∧
          σ4.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = .running ∧
          (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
          EpStateRel Z.T E R Bf (L.mem s4) σ4 ∧ ReplyStackRelA (L.mem s4) R Z.C σ4 (scNameA m) stack' ∧
          WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ4 ∧
          WritesIn st s s4 (ReplyNwA (st := st) Z m σ s R r t Bf)
    have body : replyBodyProgramA st ar s2 a1 sender t fl4_abi.consts.fault.NullFault grant ⦃ r => ∃ σ4, ((), σ4) ∈ ((fl4DoIpcTransfer (Z := Unit)
          (specPtr sender) none 0 grant (specPtr t) >>= fun _ => setThreadState (specPtr t) .running) σ2).1 ∧
        Rb r.1 r.2 σ4 ⦄ := by
      refine replyNormalBody_refinesA (st := st) (ar := ar) (s := s2) (a := a1) (σ := σ2) (sender := sender)
        (t := t) (grant := grant) (M := fun s3 σ3 =>
          ((), σ3) ∈ (doIpcTransfer (Z := Unit) (specPtr sender) none (0 : Badge) grant (specPtr t) σ2).1 ∧
          XferPostA (st := st) (L := L) Z.T E R Bf (IpcSchedRelA st Z m κ) s2 σ2 t yt s3 σ3) (R := Rb)
        hys hy2 hfys ?_ ?_
      · refine WP.spec_mono (do_ipc_transfer_anyA (ar := ar) (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P)
          PE H2.toSchedSRN.place s2 a1 σ2 E2 ⟨_, _, H2⟩ hSt2 hV2 hC2 hN2 hs ht hne
          ((H2.toSchedSRN.thT sender).2 hs) ((H2.toSchedSRN.thT t).2 ht) hys hy2 hu2 hoff 0#u64 0#u64 grant
          (Or.inl ⟨hfys, hcys⟩) none) ?_
        rintro s3 ⟨σ3, he, hpost⟩
        have hm : ((), σ3) ∈
            (doIpcTransfer (Z := Unit) (specPtr sender) none (0#u64 : U64).bv grant (specPtr t) σ2).1 := by
          rw [he]
          exact Set.mem_singleton _
        exact ⟨σ3, hm, hm, hpost⟩
      · rintro s3 σ3 ⟨p3, E3, ⟨Q3, R3, H3⟩, hag, w3, es3, hoth, x3, hx3, ex3⟩
        have hst3 : StEqA Z.T (L.mem s3) σ3 := fun u hu x hx => (E3.at_tcb hu hx).st
        have hx3s : x3.tcbState = .inactive := (congrArg Tcb.tcbState ex3).trans hy2s
        have hnq3 := H3.notQueued hx3 (by rw [hx3s]; rfl)
        have pD : RqDomPrio σ3 := rqDomPrio_of_schedA H3
        refine WP.spec_mono (set_thread_state_exAnyA H3 hst3 ht hx3 (ts := .running) rfl
          (v := sched.TS_RUNNING) (by unfold sched.TS_RUNNING; rfl)) ?_
        rintro s4 ⟨σ4, he4, hk4, HB, hst4, ws⟩
        have p4 : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) .running σ3).1 := by
          rw [he4]; exact Set.mem_singleton _
        have e4 : σ4 = stsActA (updKSc σ3 (specPtr t) (.tcb { x3 with tcbState := .running })) (specPtr t) :=
          det_outA he4 (setThreadState_stsActExA hx3 _)
        have hq4 : σ4.readyQueues = σ3.readyQueues ∧ σ4.releaseQueue = σ3.releaseQueue ∧
            σ4.machineState = σ3.machineState := by
          rw [e4]
          unfold stsActA
          split <;> exact ⟨rfl, rfl, rfl⟩
        have hkh : σ4.kheap = Function.update σ3.kheap (specPtr t) (some (.tcb { x3 with tcbState := .running })) := by
          rw [hk4, updKSc_kheap]
        have hx4 : σ4.kheap (specPtr t) = some (.tcb { x3 with tcbState := .running }) := by
          rw [hkh, Function.update_self]
        have hz23 : SSzA σ2 σ3 := ssz_of_epStep es3
        have hz34 : SSzA σ3 σ4 := (SPresInst.pres (m := setThreadState (Z := Unit) (specPtr t) .running)
          σ3 _ p4).2.1
        have E4 : EpStateRel Z.T E R Bf (L.mem s4) σ4 :=
          epRel_runningA (Z := { Z with Q := Q3, R := R3 }) H3.toSchedSRN P PE E3 ht hx3 hx3s hkh hq4.2.2 (hst4 t ht _ hx4) ws
        -- the reply stack
        have wa3 : ∀ b, b = stA t ∨ b = L.nodeAt s3 (L.cpu s3) layout.node.SCHED_ACTION →
            ReplyFootW (st := st) { Z with Q := Q3, R := R3 } m σ3 s3 E R Bf b := by
          rintro b (h | h)
          · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
            have hfit := (PE.tcb t ht).fits
            have v : (stA t).val = t.val + 3328 := by
              rw [stA_eq, tw_val (PE.tcb t ht) (by simp)]; simp
            rw [h]
            exact ⟨by omega, by unfold TWOffN; omega⟩
          · refine Or.inr (Or.inl (Or.inr (Or.inl ?_)))
            rw [h]
            exact H3.toSchedSRN.node_sks H3.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])
        have w3' : WritesIn st s2 s3 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ2 s2 E R Bf) :=
          w3.mono fun b h => Or.inl h
        have w4' : WritesIn st s3 s4 (ReplyFootW (st := st) { Z with Q := Q3, R := R3 } m σ3 s3 E R Bf) :=
          ws.mono wa3
        have w24 : WritesIn st s2 s4 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ2 s2 E R Bf) :=
          ReplyFootW.trans (Z := { Z with Q := Q1, R := R1 }) (Z' := { Z with Q := Q3, R := R3 }) rfl rfl
            w3' hz23 w4'
        have w04 : WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) :=
          ReplyFootW.trans (Z' := { Z with Q := Q1, R := R1 }) rfl rfl wm szm w24
        have S4 : ReplyStackRelA (L.mem s4) R Z.C σ4 (scNameA m) stack' := by
          have link : ∀ q ∈ R, ∀ b, Aligned b → q.val < b.val → b.val < q.val + 32 → L.mem s4 b = L.mem s2 b := by
            intro q hq b ha hl hh
            have off := replyLinkOffEp H2.toSchedSRN P PE hq hl hh
            have off3 := replyLinkOffEp H3.toSchedSRN P PE hq hl hh
            have a3 : L.mem s3 b = L.mem s2 b := w3.2.2 b ha fun h => off h.foot
            rw [← a3]
            refine ws.2.2 b ha fun h => ?_
            rcases h with h | h
            · refine off3 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
              rw [h]; exact (a_st (PE.tcb t ht)).2
            · refine (replyWordOffSchedA (b := b) H3.toSchedSRN P hq (by omega) (by omega)).2 ?_
              rw [h]
              exact Or.inr (Or.inl (H3.toSchedSRN.node_sks H3.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
          have kh : ∀ p o, σ4.kheap p = some o → (∀ x, o ≠ .tcb x) → (∀ x, o ≠ .endpoint x) → (∀ x, o ≠ .reply x) →
              σ2.kheap p = some o := by
            intro p o h n1 n2 n3
            have npt : p ≠ specPtr t := fun e => by
              rw [e, hx4] at h
              exact n1 _ (Option.some.inj h).symm
            rw [hkh, Function.update_of_ne npt] at h
            rcases es3.2.2 p with e | ⟨_, y, _, e⟩ | ⟨_, y, _, e, _⟩ | ⟨_, y, _, e, _⟩
            · rwa [e] at h
            · rw [e] at h; exact absurd (Option.some.inj h).symm (n2 y)
            · rw [e] at h; exact absurd (Option.some.inj h).symm (n3 y)
            · rw [e] at h; exact absurd (Option.some.inj h).symm (n1 y)
          refine S2.frame (fun q hq => ?_) (fun c _ x k hx => ?_) (fun q hq x' hx' => ?_)
          · have v1 := replyNextPlaceA (Z := Z) PE hq
            have v2 := replyPrevPlaceA (Z := Z) PE hq
            exact ⟨link q hq _ v1.1 (by omega) (by omega), link q hq _ v2.1 (by omega) (by omega)⟩
          · refine ⟨x, k, ?_, rfl⟩
            have npt : scNameA m c ≠ specPtr t := fun e => by rw [e, hy2] at hx; cases hx
            rw [hkh, Function.update_of_ne npt]
            rcases es3.2.2 (scNameA m c) with e | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩
            · rwa [e]
            all_goals (rw [hx] at e; cases e)
          · have npt : specPtr q ≠ specPtr t := fun e => by
              rw [e, hx4] at hx'; cases hx'
            rw [hkh, Function.update_of_ne npt] at hx'
            rcases es3.2.2 (specPtr q) with e | ⟨_, y, _, e⟩ | ⟨z, y, ez, e, er⟩ | ⟨_, y, _, e, _⟩
            · exact ⟨x', by rw [← e]; exact hx', rfl⟩
            · rw [e] at hx'; cases hx'
            · rw [e] at hx'
              cases hx'
              exact ⟨z, ez, er⟩
            · rw [e] at hx'; cases hx'
        have w04n : WritesIn st s s4 (ReplyNwA (st := st) Z m σ s R r t Bf) := by
          have w3n : WritesIn st s2 s3 (fun b => RcvRegA t b ∨ BufW Bf b) :=
            ⟨w3.1, w3.2.1, fun b hb hn => hag b hb ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩⟩
          refine ((wn.trans w3n).trans ws).mono fun b hb => ?_
          rcases hb with (h | h | h) | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · refine Or.inl (Or.inr (Or.inr (Or.inr (mwr_back (Z := Z) (Z' := { Z with Q := Q3, R := R3 }) rfl rfl
              (szm.trans hz23) (w3.1.trans wm.1) (Or.inr (Or.inl ?_))))))
            rw [h]
            exact H3.toSchedSRN.node_sks H3.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])
        refine ⟨σ4, p4, rfl, σ3, Q3, R3, { x3 with tcbState := .running }, p3, pD, p4, HB, hst4, hx4, rfl,
          fun d p => by rw [hq4.1]; exact hnq3.1 d p, by rw [hq4.2.1]; exact hnq3.2, E4, S4, w04,
          szm.trans (hz23.trans hz34), w04n⟩
    refine WP.spec_mono body ?_
    rintro out ⟨σ4, hm, ha4, σ3, Q, R', x, p3, pD, p4, rest⟩
    refine ⟨σ4, yt, hy2, Or.inl ⟨hf2, hm⟩, ha4.trans ha1, rfl, hf2,
      σ1, σ2, σ3, stack', Q, R', x, yt, ys, h1, h2, ⟨s2, hSt2, hV2⟩, hys, hy2, hfys, hcys, hif, hib,
      (fun rb h => hal rb (hbuf ▸ h)), p3, pD, p4, rest⟩
  · rintro s4 a4 σ4 ft fault ⟨ha4, hft0, hf0, σ1, σ2, σ3, stack', Q, R', x, y2, ys, h1, h2, ⟨s2, hSt2, hV2⟩, hys,
      hy2, hfys, hcys, hif, hib, hal2, p3, pD, p4, HB, hst4, hx4, hxr, hnqs, hnrel, E4, S4, w04, sz04, w04n⟩
    subst hft0 hf0
    have m1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1 := by
      rw [h1]; exact Set.mem_singleton _
    have m2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1).1 := by
      rw [h2]; exact Set.mem_singleton _
    have htr' : Z.th t = some .tcb := (H.toSchedSRN.thT t).2 ht
    obtain ⟨S14, F4, B4⟩ := replyLive_midA H.toSchedSRN.place s2 hkt hst hinv hI hSV hD hA m1 m2 hSt2 hV2 htr' hys hy2
      hfys hcys hal2 p3 p4
    obtain ⟨RS4, QS4, D4, U4, SW4⟩ := replyLive_midXA H.toSchedSRN.place s2 hkt hst hI hinv ⟨hinv, hI, hsact⟩ hsw m1 m2 hSt2 hV2 htr' hys hy2
      hfys hcys hal2 p3 pD p4
    obtain ⟨hon, hcpu, hact, hv⟩ := tailS s4 σ4 Q R' x HB hx4 B4 S14 w04
    have hcls : runnable x.tcbState = true ∨ ¬ inClassRSc x.tcbState x.tcbFault := Or.inl (by rw [hxr]; rfl)
    have hbuf : ipcBufOfA true y2 = ipcBufOfA true xt := by unfold ipcBufOfA; rw [hif, hib]
    have MID : ReplyTmoMidA st Z m κ E R Bf s σ σ t (ReplyNwA (st := st) Z m σ s R r t Bf) s4 σ4 Q R' stack' x :=
      { sr := HB, stq := hst4, kx := hx4, run := by rw [hxr]; rfl, nq := hnqs, nrel := hnrel, ep := E4, rs := S4,
        w := w04, wn := w04n, sz := sz04, clr := Or.inl rfl, keep := S14, fia := F4, bnd := B4, dom := D4, qs := QS4,
        rsub := RS4, ufr := ⟨xt, hkt, hbuf ▸ U4⟩, nsw := SW4,
        bl := replyLive_blA H.toSchedSRN.place s2 m1 m2 hSt2 hV2 htr' hys hy2 hfys hcys hal2 p3 p4 }
    have tmo4 := tmo s4 σ4 Q R' stack' x MID
    rw [← ha4] at tmo4
    have key := replyTailExTA (st := st) (ar := ar) (a := a4) (ft := fl4_abi.consts.fault.NullFault)
      (R := fun s' a' σ' => (¬ ReplyTmoCondA σ4 (specPtr t) none ∧ a' = a4 ∧
        (∃ Q'' R'', SchedSRA st { Z with Q := Q'', R := R'' } m κ s' σ') ∧
        σ'.kheap = σ4.kheap ∧ WritesIn st s4 s' (MWrA (st := st) { Z with Q := Q, R := R' } m σ4 s4)) ∨ RT s' a' σ')
      HB hst4 ht hon (hmb a4) none hx4 hcls hidle hact hv
      (by unfold fl4_abi.consts.fault.NullFault fl4_abi.consts.fault.Timeout; decide) hcpu hnqs hnrel
      (fun hnt H' => Or.inl ⟨hnt, rfl, ⟨_, _, H'⟩, rfl, WritesIn.refl _ _⟩)
      (fun hnt _ _ Q' H' hk w => Or.inl ⟨hnt, rfl, ⟨Q', R', H'⟩, hk, w.mono fun _ hb => Or.inr hb⟩)
      (fun hnt _ _ R'' H' hk _ w => Or.inl ⟨hnt, rfl, ⟨Q, R'', H'⟩, hk, w.mono fun b hb => Or.inr (by
        rcases hb with hb | hb
        · exact HB.toSchedSRN.qfoot_swr (fun v hv => (List.mem_cons.1 hv).elim (· ▸ ht)
            (fun e => (HB.toSchedSRN.relAct v e).1)) HB.toSchedSRN.sch.cpuCs ht hb
        · rw [hb]; exact HB.toSchedSRN.repr_swr)⟩)
      (fun sc y k badge h1 h2 h3 h4 h5 _ _ => WP.spec_mono (tmo4 sc y k badge h1 h2 h3 h4 h5)
        fun _ ⟨σ', hm, hR⟩ => ⟨σ', hm, Or.inr hR⟩)
    refine WP.spec_mono key ?_
    rintro out ⟨σ5, hm, hR⟩
    refine ⟨σ5, hm, ?_⟩
    rcases hR with ⟨hnt, ha5, ⟨Q5, R5, H5⟩, hk5, w5⟩ | hRT
    swap
    · exact Or.inr hRT
    refine Or.inl ?_
    have m5 : ((), σ5) ∈ (replyTailSpecA (specPtr t) none σ4).1 := hm
    obtain ⟨K, I5, D5, V5, Qs, Rs, U5, -, mach, X5⟩ := replyLive_specKeepA H.toSchedSRN.place s2 hkt hst hnt hfr hback hinv hI
      hSV hD hA hsw hnq hcur m1 m2 hSt2 hV2 htr' hys hy2 hfys hcys hal2 p3 pD p4
      (fun z hz => by rw [hx4] at hz; cases hz; exact hxr)
      (fun x' p y k hx' hp hy ha => by
        rw [fl4RefillSufficient_eq_l4v hag]
        exact HB.inv.suff hy ha (HB.inv.tcbScNotIdle _ x' p hx' hp hidle)) m5
    have E5 : EpStateRel Z.T E R Bf (L.mem out.1) σ5 := by
      refine E4.frame PE (fun b ha hb => w5.2.2 b ha (endpFootOffWrite HB.toSchedSRN P hb)) ⟨fun p y h => ?_,
        fun p y h => ⟨y, ?_, rfl⟩, fun p y h => ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩, mach⟩
      · rw [hk5]; exact h
      · rw [hk5]; exact h
      · rw [hk5]; exact h
    have S5 : ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' := by
      refine S4.frame (fun q hq => ?_) (fun c _ y k h => ⟨y, k, by rw [hk5]; exact h, rfl⟩)
        (fun q _ y h => ⟨y, by rw [← hk5]; exact h, rfl⟩)
      have link : ∀ b, Aligned b → q.val < b.val → b.val < q.val + 32 → L.mem out.1 b = L.mem s4 b :=
        fun b ha hl hh => w5.2.2 b ha (replyWordOffSchedA (b := b) HB.toSchedSRN P hq (by omega) (by omega)).2
      have v1 := replyNextPlaceA (Z := Z) PE hq
      have v2 := replyPrevPlaceA (Z := Z) PE hq
      exact ⟨link _ v1.1 (by omega) (by omega), link _ v2.1 (by omega) (by omega)⟩
    have sub : ∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c := by
      intro c hc q hq
      obtain ⟨⟨y5, n5, hy5, l5⟩, -⟩ := S5.stackRel c hc
      obtain ⟨⟨y0, n0, hy0, l0⟩, -⟩ := HS.stackRel c hc
      obtain ⟨y, k, hy, sb⟩ := Rs _ _ _ hy5
      rw [hy0] at hy
      cases hy
      have := sb (specPtr q) (by rw [l5]; exact List.mem_map_of_mem hq)
      rw [l0] at this
      obtain ⟨q', hq', e⟩ := List.mem_map.1 this
      rwa [specPtr_inj e] at hq'
    have w05 : WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) :=
      ReplyFootW.trans (Z' := { Z with Q := Q, R := R' }) rfl rfl w04 sz04 (w5.mono fun _ h => Or.inr (Or.inl h))
    have sz45 : SSzA σ4 σ5 := SSzA.of_kheap hk5
    have w05n : WritesIn st s out.1 (ReplyNwA (st := st) Z m σ s R r t Bf) :=
      (w04n.trans w5).mono fun b hb => hb.elim id fun h => Or.inl (Or.inr (Or.inr (Or.inr
        (mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl sz04 w04.1 h))))
    exact ⟨stack', ha5.trans ha4, ⟨Q5, R5, H5⟩, w05, sz04.trans sz45, E5, S5, sub, K, I5, D5, V5, Qs,
      ⟨y2, hif, hib, U5⟩, w05n, ⟨σ4, S14, hk5,
      E4.frame PE (fun b ha hb => w5.2.2 b ha (endpFootOffWrite HB.toSchedSRN P hb))
        ⟨fun _ _ h => h, fun _ y h => ⟨y, h, rfl⟩, fun _ y h => ⟨y, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      fun z hz => by rw [hx4] at hz; cases hz; exact hxr,
      fun u e => by
        rcases S14.act with c | c | ⟨y, hy, c⟩
        · exact hsw u (c.symm.trans e)
        · rw [c] at e; cases e
        · rw [c] at e; cases e; exact (SW4 _ c).2 hy,
      X5⟩,
      RepEndA.ofTail S14 rfl rfl hcur hsw (fun u e => (SW4 u e).2)
        (replyLive_blA H.toSchedSRN.place s2 m1 m2 hSt2 hV2 htr' hys hy2 hfys hcys hal2 p3 p4) hx4 B4 hnt m5 hk5⟩


set_option maxHeartbeats 1000000 in
/-- **The live Reply with the record's exports** (module docstring). -/
theorem do_reply_transfer_keepA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64} {n : Nat}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sender r t : U64} {grant : Bool} (hr : r ∈ R) (hs : sender ∈ Z.T) (ht : t ∈ Z.T)
    (hne : sender ≠ t)
    {xt xs : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hks : σ.kheap (specPtr sender) = some (.tcb xs))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hfr : xt.tcbFault = none) (hto : isEpCap xt.tcbTimeoutHandler = false)
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      y.scTcb = some (specPtr t))
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hSV : SchedValidA σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hcur : specPtr t ≠ σ.curThread) (hsact : SActA σ)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → BoundActive (specPtr t) σ4 →
      SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 →
      WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler)) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ5 stack',
      ((), σ5) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧ out.2 = a ∧
      IpcSchedRelA st Z m κ out.1 σ5 ∧
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ5 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ5 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA σ σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧ QSendA σ σ5 ∧
      (∃ y2 : Tcb, y2.tcbIpcframe = xt.tcbIpcframe ∧ y2.tcbIpcBuffer = xt.tcbIpcBuffer ∧
        UFrA (BufBytesA (ipcBufOfA true y2)) σ σ5) ∧
      WritesIn st s out.1 (ReplyNwA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true σ σ4 ∧ σ5.kheap = σ4.kheap ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running)) ∧ RepEndA σ σ5 ⦄ := by
  refine WP.spec_mono (do_reply_transfer_keepTA (RT := fun _ _ _ => False) H P PE HE HS hr hs ht hne hkt hkr hb hst hks hq
    cov hsc0 hlocal unb hoff hSt hV hC hNative hfs hcaps hu hal hag hmb hidle hfr hback hinv hI hSV hA hsw hnq hcur hsact tailS
    ?_) ?_
  · intro s4 σ4 Q4 R4 stack4 x M sc y k badge _ _ _ _ he
    exfalso
    obtain ⟨z, hz, g⟩ := M.keep.tcbF hkt
    rw [M.kx] at hz
    cases hz
    have one : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
      simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
    rw [Option.some.inj ((one x).symm.trans ((congrFun g.caps (tcbCnodeIndex 4)).trans (one xt))), hto] at he
    cases he
  · rintro out ⟨σ5, hm, ⟨stack', rest⟩ | h⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ⟨σ4, k1, k2, k3, k4, -, -⟩, hre⟩ := rest
      exact ⟨σ5, stack', hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ⟨σ4, k1, k2, k3, k4⟩, hre⟩
    · exact h.elim
end Store

end

end Fl4ProofsA64.P3.Sched
