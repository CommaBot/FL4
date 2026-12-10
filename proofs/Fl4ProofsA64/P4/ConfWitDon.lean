/-
P4 (DESIGN.md §9), confidentiality **scheduling-context witnesses** (donation round 2): the family `jS` of `ConfWitFam` with a
scheduling context `7` owned by one thread, `donM p σ`; the scheduler action is `resumeCurThread` and the current thread is `1` (so
`NoSwitch` holds concretely) and the context's Reply stack is empty in the witnesses (the heads no longer require it: `FreshStack` is removed in C3d), its `scSporadic` is `false`.
The four heads of the donating branches hold in members of the family, and the states are `PasRefined` (`WitSt` with a context,
`wit_refined`); the donating Send has a full outcome witness: pre-state `PasRefined`, `AcInvQcapA`, `EpCapPre`, both runs have an
outcome, `ReadsEquiv`, post-states `PasRefined`. No premises.

In every receive-side state (`donM 5 …`) the current thread `1` has no scheduling context; the context `7` belongs to the sender `5`.

Round 3: the same statement holds under any `WitAag` policy (`DonOutcome`, `sendIpc_donate_core_gen`); `sendIpc_donate_outcome3` is
the **cross-label** donation (under `aag3` the `lo` sender's context moves to the `mid` receiver). The other three heads have full
outcome witnesses too: `receiveIpc_sc_core_gen` (a receive from a sender that owns a context; the current thread `1` has none; under
`aag4` the owner `5` is `mid`), `sendIpc_calldon_outcome` and `receiveIpc_calldon_outcome`. **Declared limit**: the last two are under
the one-label policy only (the cross-label Call needs `Good` through the unlink, push and bind steps); a Reply object may now carry
`replySc = some s` (`WitObj`), and `tops_don_wit` shows the preconditions of the four donating tops are satisfiable.
-/
import Fl4ProofsA64.P4.ConfWitOut
import Fl4ProofsA64.P4.ConfWitLab
import Fl4ProofsA64.P4.ConfSendDonTop
import Fl4ProofsA64.P4.ConfRecvDonTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The scheduling context `7` of the thread `p`: not sporadic, empty Reply stack, one refill that is ready and sufficient. -/
def scW (p : ObjRef) : SchedContext :=
  { (Classical.ofNonempty : SchedContext) with
    scTcb := some p, scReplies := [], scSporadic := false, scYieldFrom := none
    scRefills := [{ rTime := 0, rAmount := MIN_BUDGET }] }

/-- The state with the current thread replaced. -/
def curUpd (s : State Unit) (c : ObjRef) : State Unit := { s with curThread := c }

theorem StatesEquivFor.curUpd_eq {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Unit}
    (h : StatesEquivFor P Q R S s t) (c : ObjRef) : StatesEquivFor P Q R S (curUpd s c) (curUpd t c) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem ReadsEquiv.curUpd_same {L : Type} {aag : PASA L} {s t : State Unit} (h : ReadsEquiv aag s t) (c : ObjRef) :
    ReadsEquiv aag (curUpd s c) (curUpd t c) :=
  { h with states := fun d hd => StatesEquivFor.curUpd_eq (h.states d hd) c, curThread := rfl }

theorem AffectsEquiv.curUpd_same {L : Type} {aag : PASA L} {l : L} {s t : State Unit} (h : AffectsEquiv aag l s t) (c : ObjRef) :
    AffectsEquiv aag l (curUpd s c) (curUpd t c) := fun hc => StatesEquivFor.curUpd_eq (h hc) c

/-- The state with the context `7` owned by the thread `p`, the current thread `1`, scheduler action `resumeCurThread`. -/
def donM (p : ObjRef) (σ : State Unit) : State Unit :=
  curUpd (schedUpd (updK (updK σ 7 (.schedContext (scW p) 0)) p (.tcb { tcbAt σ p with tcbSchedContext := some 7 }))
    .resumeCurThread) 1

theorem donM_kn {p x : ObjRef} {σ : State Unit} (hp : x ≠ p) (h7 : x ≠ 7) : (donM p σ).kheap x = σ.kheap x := by
  show (updK (updK σ 7 _) p _).kheap x = _
  rw [updK_kheap, Function.update_of_ne hp, updK_kheap, Function.update_of_ne h7]

theorem donM_kp {p : ObjRef} {σ : State Unit} (hp : p ≠ 7) :
    (donM p σ).kheap p = some (.tcb { tcbAt σ p with tcbSchedContext := some 7 }) := by
  show (updK (updK σ 7 _) p _).kheap p = _
  rw [updK_kheap, Function.update_self]

theorem donM_k7 {p : ObjRef} {σ : State Unit} (hp : p ≠ 7) : (donM p σ).kheap 7 = some (.schedContext (scW p) 0) := by
  show (updK (updK σ 7 _) p _).kheap 7 = _
  rw [updK_kheap, Function.update_of_ne hp.symm, updK_kheap, Function.update_self]

theorem donM_witSt {σ : State Unit} (S : WitSt σ) {p : ObjRef} {x : Tcb} (hp : σ.kheap p = some (.tcb x)) (h7 : p ≠ 7) :
    WitSt (donM p σ) := by
  obtain ⟨hp0, w⟩ := S.tcb _ _ hp
  have e : tcbAt σ p = x := by simp only [tcbAt, hp]
  have S1 := S.upd 7 (ko := .schedContext (scW p) 0)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scW p, 0, rfl, by decide, fun t h => by
      simp only [scW, Option.some.injEq] at h; subst h; exact hp0, fun r hr => by simp [scW] at hr, rfl⟩))))))
  have S2 := S1.upd p (ko := .tcb { tcbAt σ p with tcbSchedContext := some 7 })
    (Or.inr (Or.inl ⟨_, rfl, hp0, by rw [e]; exact { w with sc := fun s h => by cases h; decide }⟩))
  exact S2.of_eq rfl rfl rfl rfl

/-! ### The four heads -/

theorem tcbAt_jS1 (f : WFam) : tcbAt (jS f) 1 = f.t1 := by simp only [tcbAt, k1_of]
theorem tcbAt_jS5 (f : WFam) : tcbAt (jS f) 5 = f.t5 := by simp only [tcbAt, k5_of]

theorem d1k1 (f : WFam) : (donM 1 (jS f)).kheap 1 = some (.tcb { f.t1 with tcbSchedContext := some 7 }) := by
  rw [donM_kp (by decide), tcbAt_jS1]
theorem d1k2 (f : WFam) : (donM 1 (jS f)).kheap 2 = some (.endpoint f.ep) := by
  rw [donM_kn (by decide) (by decide)]; exact k2_of f
theorem d1k3 (f : WFam) : (donM 1 (jS f)).kheap 3 = some (.reply f.rp) := by
  rw [donM_kn (by decide) (by decide)]; exact k3_of f
theorem d1k5 (f : WFam) : (donM 1 (jS f)).kheap 5 = some (.tcb f.t5) := by
  rw [donM_kn (by decide) (by decide)]; exact k5_of f
theorem d5k1 (f : WFam) : (donM 5 (jS f)).kheap 1 = some (.tcb f.t1) := by
  rw [donM_kn (by decide) (by decide)]; exact k1_of f
theorem d5k2 (f : WFam) : (donM 5 (jS f)).kheap 2 = some (.endpoint f.ep) := by
  rw [donM_kn (by decide) (by decide)]; exact k2_of f
theorem d5k3 (f : WFam) : (donM 5 (jS f)).kheap 3 = some (.reply f.rp) := by
  rw [donM_kn (by decide) (by decide)]; exact k3_of f
theorem d5k5 (f : WFam) : (donM 5 (jS f)).kheap 5 = some (.tcb { f.t5 with tcbSchedContext := some 7 }) := by
  rw [donM_kp (by decide), tcbAt_jS5]

theorem donM_quiet (p : ObjRef) (σ : State Unit) : NoSwitch (donM p σ) := fun a h => by cases h

theorem don_send_head (r : Option ObjRef) (o : Notification) : RecvHead 1 2 5 false r (donM 1 (jS (fSend r o))) :=
  ⟨⟨[], d1k2 _⟩, ⟨by decide, _, _, d1k1 _, d1k5 _, rfl, by simp [ipcBufOfA, fSend, fBase, tcbF, defaultTcb], Or.inl rfl⟩,
    fun x h => by
      rw [d1k5] at h
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨⟨_, rfl⟩, rfl⟩⟩

theorem don_head (o : Notification) : DonHead 1 2 5 false 7 (donM 1 (jS (fSend none o))) where
  toRecvHead := don_send_head none o
  owns := fun x h => by
    rw [d1k1] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h; rfl
  ctx := ⟨scW 1, 0, donM_k7 (by decide), rfl, rfl⟩
  quiet := donM_quiet _ _
  dcur := by show (5 : ObjRef) ≠ 1; decide

theorem don_call_head (o : Notification) : DonCallHead 1 2 5 3 false 7 (donM 1 (jS (fSend (some 3) o))) where
  toCallHead := { toRecvHead := don_send_head (some 3) o, reply := ⟨{ replyTcb := some 5, replySc := none }, d1k3 _, rfl⟩ }
  owns := fun x h => by
    rw [d1k1] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h; rfl
  ctx := ⟨scW 1, 0, donM_k7 (by decide), rfl, rfl, fun r0 rs h => by simp [scW] at h⟩
  quiet := donM_quiet _ _
  dcur := by show (5 : ObjRef) ≠ 1; decide

theorem don_recv_head (pl : SenderPayload) (hg : pl.senderCanGrant = false) (o : Notification) :
    SendHeadG 1 2 5 pl (some 7) (donM 5 (jS (fRecv pl o))) :=
  ⟨⟨[], d5k2 _⟩, ⟨by decide, _, _, d5k5 _, d5k1 _, rfl, by simp [ipcBufOfA, fRecv, fBase, tcbF, defaultTcb], Or.inl hg⟩,
    fun x h => by
      rw [d5k5] at h
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩,
    fun x h => by
      rw [d5k1] at h
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact Or.inl rfl⟩

theorem don_recv_sc_head (o : Notification) : RecvScHead 1 2 5 plP 7 (donM 5 (jS (fRecv plP o))) where
  toSendHeadG := don_recv_head plP rfl o
  ctx := ⟨scW 5, 0, donM_k7 (by decide), rfl⟩
  quiet := donM_quiet _ _
  dcur := by show (5 : ObjRef) ≠ 1; decide
  notCall := rfl

theorem don_recv_call_head (o : Notification) : DonRecvCall 1 2 5 3 clP 7 (donM 5 (jS (fRecv clP o))) where
  toSendHeadG := don_recv_head clP rfl o
  reply := ⟨defaultReply, d5k3 _, rfl⟩
  ctx := ⟨scW 5, 0, donM_k7 (by decide), rfl, rfl, fun r0 rs h => by simp [scW] at h⟩
  calleeNoSc := fun x h => by
    rw [d5k1] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h; rfl
  quiet := donM_quiet _ _
  isCall := rfl
  grant := Or.inr rfl

/-- **The four heads are satisfiable**, each in a `PasRefined` state of the family (with `NoSwitch` and a non-sporadic
context holding concretely). -/
theorem donation_heads_sat (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    (PasRefined (wAag gF ExL.lo) (donM 1 (jS (fSend none o))) ∧ DonHead 1 2 5 false 7 (donM 1 (jS (fSend none o)))) ∧
    (PasRefined (wAag gF ExL.lo) (donM 1 (jS (fSend (some 3) o))) ∧
      DonCallHead 1 2 5 3 false 7 (donM 1 (jS (fSend (some 3) o)))) ∧
    (PasRefined (wAag gF ExL.lo) (donM 5 (jS (fRecv plP o))) ∧ RecvScHead 1 2 5 plP 7 (donM 5 (jS (fRecv plP o)))) ∧
    (PasRefined (wAag gF ExL.lo) (donM 5 (jS (fRecv clP o))) ∧ DonRecvCall 1 2 5 3 clP 7 (donM 5 (jS (fRecv clP o)))) :=
  ⟨⟨wit_refined (donM_witSt (jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho))) (k1_of _) (by decide)),
      don_head o⟩,
    ⟨wit_refined (donM_witSt (jS_witSt (fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o
      (ntfn_ok ho))) (k1_of _) (by decide)), don_call_head o⟩,
    ⟨wit_refined (donM_witSt (jS_witSt (fRecv_ok plP o (ntfn_ok ho))) (k5_of _) (by decide)), don_recv_sc_head o⟩,
    ⟨wit_refined (donM_witSt (jS_witSt (fRecv_ok clP o (ntfn_ok ho))) (k5_of _) (by decide)), don_recv_call_head o⟩⟩

/-! ### The donating Send: a full outcome witness -/

theorem swStep_kheap (σ : State Unit) (t : ObjRef) (x : Tcb) : (swStep σ t x).kheap = σ.kheap := by
  unfold swStep; split_ifs <;> rfl

theorem swStep_witSt {σ : State Unit} (S : WitSt σ) (t : ObjRef) (x : Tcb) : WitSt (swStep σ t x) :=
  S.of_eq (swStep_kheap σ t x) (by unfold swStep; split_ifs <;> rfl) (by unfold swStep; split_ifs <;> rfl)
    (by unfold swStep; split_ifs <;> rfl)

theorem donMid_witSt {σ : State Unit} (S : WitSt σ) {f : ObjRef} {xf : Tcb} (hf : σ.kheap f = some (.tcb xf)) :
    WitSt (donMid σ f xf) := by
  obtain ⟨hp0, w⟩ := S.tcb _ _ hf
  exact (S.upd f (ko := .tcb { xf with tcbSchedContext := none })
    (Or.inr (Or.inl ⟨_, rfl, hp0, { w with sc := fun _ h => nomatch h }⟩))).of_eq
    (by rw [donMid_kheap, updK_kheap]) (by unfold donMid; split_ifs <;> rfl) (by unfold donMid; split_ifs <;> rfl)
    (by unfold donMid; split_ifs <;> rfl)

theorem witTcb_sc {x : Tcb} (w : WitTcb x) {s : ObjRef} (hs : s ≠ 0) : WitTcb { x with tcbSchedContext := some s } :=
  { w with sc := fun s' h' => by rw [← Option.some.inj h']; exact hs }

/-- **The post-state of the donating Send is a witness state.** -/
theorem donSendStep_witSt {σ : State Unit} (S : WitSt σ) {p e d sc : ObjRef} {g : Bool} (h : DonHead p e d g sc σ) (badge : Badge) :
    WitSt (donSendStep σ p e d badge sc) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨-, xs0, xr0, hks, hkr, -⟩ := h.xfer
  have S1 : WitSt (xferStep σ p e d badge) := (S.of_xfer hq hks hkr d badge).1
  obtain ⟨c, n, xs, x2, k1, k2, k3, es⟩ := donFacts h badge
  rw [es]
  obtain ⟨hsc0, ht0, -, -⟩ := S1.scObj k1
  obtain ⟨hp0, wp⟩ := S1.tcb _ _ k2
  obtain ⟨hd0, wd⟩ := S1.tcb _ _ k3
  have pd : p ≠ d := h.xfer.1
  have S2 := donMid_witSt S1 k2
  have S3 := S2.upd sc (ko := .schedContext { c with scTcb := some d } n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨{ c with scTcb := some d }, n, rfl, hsc0,
      fun t h' => by cases h'; exact hd0, fun r hr => (S1.scObj k1).2.2.1 r hr, (S1.scObj k1).2.2.2⟩))))))
  have S4 := S3.upd d (ko := .tcb { x2 with tcbSchedContext := some sc })
    (Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_sc wd hsc0⟩))
  have S5 := S4.upd d (ko := .tcb { { x2 with tcbSchedContext := some sc } with tcbState := .running })
    (Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_run (witTcb_sc wd hsc0)⟩))
  exact swStep_witSt S5 d _

theorem donSendStep_kheap_other {σ : State Unit} {p e d sc x : ObjRef} {badge : Badge} (hp : x ≠ p) (hd : x ≠ d) (he : x ≠ e)
    (hsc : x ≠ sc) : (donSendStep σ p e d badge sc).kheap x = σ.kheap x := by
  simp [donSendStep, runSwStep, swStep_kheap, donStep, donMid_kheap, xferStep, deqStep, updK_kheap, Function.update_of_ne,
    hp, hd, he, hsc]

theorem dS_witQ (o : Notification) : WitQ (donM 1 (jS (fSend none o))) where
  queue := fun e q hk u hu => by
    have he1 : e ≠ 1 := fun h => by subst h; rw [d1k1] at hk; cases hk
    have he7 : e ≠ 7 := fun h => by subst h; rw [donM_k7 (by decide)] at hk; cases hk
    rw [donM_kn he1 he7] at hk
    obtain ⟨x, hx, hst⟩ := (jS_witQ (fSend_q none o)).queue e q hk u hu
    have hu1 : u ≠ 1 := fun h => by
      subst h
      rw [k1_of] at hx
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hx
      subst hx
      cases q <;> simp [EpQueuedSt, fSend, fBase, tcbF] at hst
    have hu7 : u ≠ 7 := fun h => by subst h; rw [jS_kheap] at hx; simp [jK] at hx
    exact ⟨x, by rw [donM_kn hu1 hu7]; exact hx, hst⟩
  capEp := fun p n cs l e b R hk hc => by
    have hp1 : p ≠ 1 := fun h => by subst h; rw [d1k1] at hk; cases hk
    have hp7 : p ≠ 7 := fun h => by subst h; rw [donM_k7 (by decide)] at hk; cases hk
    rw [donM_kn hp1 hp7] at hk
    obtain ⟨q, hq⟩ := (jS_witQ (fSend_q none o)).capEp p n cs l e b R hk hc
    have he1 : e ≠ 1 := fun h => by subst h; rw [k1_of] at hq; cases hq
    have he7 : e ≠ 7 := fun h => by subst h; rw [jS_kheap] at hq; simp [jK] at hq
    exact ⟨q, by rw [donM_kn he1 he7]; exact hq⟩

theorem dS_epCapPre_gen {L : Type} {aag : PASA L} (h4 : aag.objAbs 4 = aag.objAbs 1) (o : Notification) (ho : o = nIdle ∨ o = nAct)
    (hp : PasRefined aag (donM 1 (jS (fSend none o)))) : EpCapPre aag 1 2 rwF (donM 1 (jS (fSend none o))) where
  refined := hp
  inv := (donM_witSt (jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho))) (k1_of _) (by decide)).invQ (dS_witQ o)
  cap := by
    have k : (donM 1 (jS (fSend none o))).kheap 4 = some (.cnode 1 csF) := by
      rw [donM_kn (by decide) (by decide)]; simp [jS_kheap, jK]
    refine ⟨(4, [false]), 0, ?_, Or.inr ⟨1, csF, k, csF_wf⟩, h4⟩
    unfold capsOfState
    dsimp only
    rw [k]
    simp [capOf, csF]
  thread := ⟨_, d1k1 _⟩

theorem dS_epCapPre (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    EpCapPre (wAag gF ExL.lo) 1 2 rwF (donM 1 (jS (fSend none o))) :=
  dS_epCapPre_gen (by simp [wAag]) o ho (donation_heads_sat o ho).1.1

theorem donM_equiv {L : Type} {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (p : ObjRef) (e : tcbAt s p = tcbAt t p) :
    ReadsEquiv aag (donM p s) (donM p t) ∧ AffectsEquiv aag l (donM p s) (donM p t) := by
  unfold donM
  rw [e]
  have w1 := write2_equiv hI hA 7 (NonArch.schedContext (scW p) 0) (NonArch.schedContext (scW p) 0) fun _ => rfl
  have w2 := write2_equiv w1.1 w1.2 p (NonArch.tcb { tcbAt t p with tcbSchedContext := some 7 })
    (NonArch.tcb { tcbAt t p with tcbSchedContext := some 7 }) fun _ => rfl
  exact ⟨(w2.1.schedUpd_same _).curUpd_same _, ((w2.2.schedUpd_any _ _).curUpd_same _)⟩

/-- **A Send that donates its context, on a state of the family with a scheduling context** (the head of `sendIpc_donate_*`
holds, `NoSwitch` and the non-sporadic context hold concretely): both pre-states are `PasRefined`, `AcInvQcapA`,
`EpCapPre`; the two differ and are `ReadsEquiv`; both runs have an outcome, the outcomes are `ReadsEquiv`, differ at the notification
`0`, and are `PasRefined`. -/
theorem sendIpc_donate_outcome :
    (∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (donM 1 (jS (fSend none o))) ∧
      AcInvQcapA (donM 1 (jS (fSend none o))) ∧ EpCapPre (wAag gF ExL.lo) 1 2 rwF (donM 1 (jS (fSend none o))) ∧
      DonHead 1 2 5 false 7 (donM 1 (jS (fSend none o)))) ∧
    ReadsEquiv (wAag gF ExL.lo) (donM 1 (jS (fSend none nIdle))) (donM 1 (jS (fSend none nAct))) ∧
    donM 1 (jS (fSend none nIdle)) ≠ donM 1 (jS (fSend none nAct)) ∧
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nIdle)))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nAct)))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (fSend none o) := fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)
  have Sw : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (donM 1 (jS (fSend none o))) := fun o ho =>
    donM_witSt (jS_witSt (hok o ho)) (k1_of _) (by decide)
  have P := jS_pair_gen (wAag gF ExL.lo) ExL.lo rfl gF_hidden (fSend none nIdle) pair_ne
  have D := donM_equiv P.1 P.2.1 1 (by rw [tcbAt_jS1, tcbAt_jS1])
  have hp : (wAag gF ExL.lo).canRead 1 := gF_canRead (by decide)
  have hd : (wAag gF ExL.lo).canRead 5 := gF_canRead (by decide)
  have ms : ((), donSendStep (donM 1 (jS (fSend none nIdle))) 1 2 5 7 7) ∈
      (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nIdle)))).1 := by
    rw [sendIpc_donate_out (don_head nIdle) true 7 false]; rfl
  have mt : ((), donSendStep (donM 1 (jS (fSend none nAct))) 1 2 5 7 7) ∈
      (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nAct)))).1 := by
    rw [sendIpc_donate_out (don_head nAct) true 7 false]; rfl
  refine ⟨fun o ho => ⟨(donation_heads_sat o ho).1.1, (Sw o ho).invQ (dS_witQ o), dS_epCapPre o ho, don_head o⟩, D.1, ?_,
    _, _, ms, mt, (sendIpc_donate_reads_respects _ ExL.lo 1 2 5 7 hp hd true 7 false false _ _ D.1 D.2 (don_head nIdle)
      (don_head nAct) _ ms _ mt).2.1, ?_, ?_, wit_refined (donSendStep_witSt (Sw nIdle (Or.inl rfl)) (don_head nIdle) 7),
    wit_refined (donSendStep_witSt (Sw nAct (Or.inr rfl)) (don_head nAct) 7)⟩
  · intro h
    have := congrArg (fun σ : State Unit => σ.kheap 0) h
    rw [donM_kn (by decide) (by decide), donM_kn (by decide) (by decide)] at this
    simp [jS_kheap, jK, fSend, fBase] at this
    exact pair_ne this
  · rw [donSendStep_kheap_other (by decide) (by decide) (by decide) (by decide), donM_kn (by decide) (by decide)]
    simp [jS_kheap, jK, fSend, fBase]
  · rw [donSendStep_kheap_other (by decide) (by decide) (by decide) (by decide), donM_kn (by decide) (by decide)]
    simp [jS_kheap, jK, fSend, fBase]

/-! ### The donating Send under any `WitAag` policy (cross-label donation) -/

theorem Good.donM {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p : ObjRef} {x : Tcb} (hp : σ.kheap p = some (.tcb x))
    (h7 : p ≠ 7) (h2 : p ≠ 2) : Good Q (donM p σ) := by
  have e : tcbAt σ p = x := by simp only [tcbAt, hp]
  have G1 := G.upd (p := 7) (ko := .schedContext (scW p) 0) (hn := fun y hy => nomatch hy) (ht := fun y hy => nomatch hy)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)
  have hn := G.nrr
  have G2 := G1.upd (p := p) (ko := .tcb { tcbAt σ p with tcbSchedContext := some 7 })
    (fun y hy ep r pl => by cases hy; rw [e]; exact hn p x ep r pl hp)
    (fun y hy => by cases hy; rw [e]; exact G.tcb p x hp) (fun h => absurd h h2) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)
  exact G2.congr rfl

theorem Good.donSend {Q : Auth → Prop} {g : Bool} {σ : State Unit} (G : Good Q σ) (h : DonHead 1 2 5 g 7 σ) (badge : Badge) :
    Good Q (donSendStep σ 1 2 5 badge 7) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨-, xs0, xr0, hks, hkr, -⟩ := h.xfer
  have G1 : Good Q (xferStep σ 1 2 5 badge) := G.of_xfer hq hks hkr 5 badge
  obtain ⟨c, n, xs, x2, k1, k2, k3, es⟩ := donFacts h badge
  rw [es]
  have G2 : Good Q (donMid (xferStep σ 1 2 5 badge) 1 xs) :=
    (G1.upd (p := 1) (ko := .tcb { xs with tcbSchedContext := none })
      (fun y hy ep r pl => by cases hy; exact G1.nrr 1 xs ep r pl k2) (fun y hy => by cases hy; exact G1.tcb 1 xs k2)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)).congr
      (by rw [donMid_kheap, updK_kheap])
  have G3 := G2.upd (p := 7) (ko := .schedContext { c with scTcb := some 5 } n) (fun y hy => nomatch hy) (fun y hy => nomatch hy)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ _ => nofun)
  have hd := G1.tcb 5 x2 k3
  have G4 := G3.upd (p := 5) (ko := .tcb { x2 with tcbSchedContext := some 7 })
    (fun y hy ep r pl => by cases hy; exact G1.nrr 5 x2 ep r pl k3) (fun y hy => by cases hy; exact hd)
    (fun h => absurd h (by decide)) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)
  have G5 := G4.upd (p := 5) (ko := .tcb { { x2 with tcbSchedContext := some 7 } with tcbState := .running })
    (fun y hy ep r pl => by cases hy; exact fun h => nomatch h)
    (fun y hy => by cases hy; exact TI.state (x := { x2 with tcbSchedContext := some 7 }) hd (fun o a m => by simp [tcbStToAuth] at m))
    (fun h => absurd h (by decide)) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)
  exact G5.congr (swStep_kheap _ _ _)

/-- The statement of `sendIpc_donate_outcome`, under a policy `aag` with subject `l`. -/
def DonOutcome {L : Type} (aag : PASA L) : Prop :=
    (∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (donM 1 (jS (fSend none o))) ∧
      AcInvQcapA (donM 1 (jS (fSend none o))) ∧ EpCapPre aag 1 2 rwF (donM 1 (jS (fSend none o))) ∧
      DonHead 1 2 5 false 7 (donM 1 (jS (fSend none o)))) ∧
    ReadsEquiv aag (donM 1 (jS (fSend none nIdle))) (donM 1 (jS (fSend none nAct))) ∧
    donM 1 (jS (fSend none nIdle)) ≠ donM 1 (jS (fSend none nAct)) ∧
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nIdle)))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nAct)))).1 ∧
      ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined aag s' ∧ PasRefined aag t'

/-- **The donating Send, under any policy that fits the family** (`WitAag`): the statement of `sendIpc_donate_outcome`. With `aag3`
the context moves from the `lo` sender to the `mid` receiver. -/
theorem sendIpc_donate_core_gen {L : Type} {aag : PASA L} {l : L} {Q : Auth → Prop} (A : WitAag aag l Q) (hq : Q .receive) :
    DonOutcome aag := by
  have hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (fSend none o) := fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)
  have Sw : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (donM 1 (jS (fSend none o))) := fun o ho =>
    donM_witSt (jS_witSt (hok o ho)) (k1_of _) (by decide)
  have Gw : ∀ o, (o = nIdle ∨ o = nAct) → Good Q (donM 1 (jS (fSend none o))) := fun o ho =>
    (jS_good (Q := Q) (f := fSend none o) (fun _ _ _ h => nomatch h) (fun _ _ _ h => by cases h) (tiF_run 1) (tiF_rcv none hq)).donM (k1_of _) (by decide)
      (by decide)
  have Rw : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (donM 1 (jS (fSend none o))) := fun o ho => A.refined _ (Sw o ho) (Gw o ho)
  have P := jS_pair_gen aag l A.lsub A.hidden (fSend none nIdle) pair_ne
  have D := donM_equiv P.1 P.2.1 1 (by rw [tcbAt_jS1, tcbAt_jS1])
  have ms : ((), donSendStep (donM 1 (jS (fSend none nIdle))) 1 2 5 7 7) ∈
      (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nIdle)))).1 := by
    rw [sendIpc_donate_out (don_head nIdle) true 7 false]; rfl
  have mt : ((), donSendStep (donM 1 (jS (fSend none nAct))) 1 2 5 7 7) ∈
      (sendIpc (Z := Unit) true false 7 false false true 1 2 (donM 1 (jS (fSend none nAct)))).1 := by
    rw [sendIpc_donate_out (don_head nAct) true 7 false]; rfl
  refine ⟨fun o ho => ⟨Rw o ho, (Sw o ho).invQ (dS_witQ o), dS_epCapPre_gen A.cap4 o ho (Rw o ho), don_head o⟩, D.1, ?_,
    _, _, ms, mt, (sendIpc_donate_reads_respects _ l 1 2 5 7 A.rd1 A.rd5 true 7 false false _ _ D.1 D.2 (don_head nIdle)
      (don_head nAct) _ ms _ mt).2.1, ?_, ?_,
    A.refined _ (donSendStep_witSt (Sw nIdle (Or.inl rfl)) (don_head nIdle) 7) ((Gw nIdle (Or.inl rfl)).donSend (don_head nIdle) 7),
    A.refined _ (donSendStep_witSt (Sw nAct (Or.inr rfl)) (don_head nAct) 7) ((Gw nAct (Or.inr rfl)).donSend (don_head nAct) 7)⟩
  · intro h
    have := congrArg (fun σ : State Unit => σ.kheap 0) h
    rw [donM_kn (by decide) (by decide), donM_kn (by decide) (by decide)] at this
    simp [jS_kheap, jK, fSend, fBase] at this
    exact pair_ne this
  · rw [donSendStep_kheap_other (by decide) (by decide) (by decide) (by decide), donM_kn (by decide) (by decide)]
    simp [jS_kheap, jK, fSend, fBase]
  · rw [donSendStep_kheap_other (by decide) (by decide) (by decide) (by decide), donM_kn (by decide) (by decide)]
    simp [jS_kheap, jK, fSend, fBase]

/-- **Cross-label donation**: under `aag3` (subject `lo`, the endpoint and the receiver `5` are `mid`) the `lo` sender donates its
context `7` to the `mid` receiver. -/
theorem sendIpc_donate_outcome3 : DonOutcome aag3 := sendIpc_donate_core_gen A3 trivial

/-! ### Item 3: the receiving heads -/

theorem WitQ.donM {σ : State Unit} (Q : WitQ σ) {p : ObjRef} {x : Tcb} (hp : σ.kheap p = some (.tcb x)) (h7 : σ.kheap 7 = none)
    (hp7 : p ≠ 7) : WitQ (donM p σ) where
  queue := fun e q hk u hu => by
    have he1 : e ≠ p := fun h => by subst h; rw [donM_kp hp7] at hk; cases hk
    have he7 : e ≠ 7 := fun h => by subst h; rw [donM_k7 hp7] at hk; cases hk
    rw [donM_kn he1 he7] at hk
    obtain ⟨y, hy, hst⟩ := Q.queue e q hk u hu
    by_cases hu1 : u = p
    · have e : tcbAt σ p = x := by simp only [tcbAt, hp]
      rw [hu1] at hy ⊢
      rw [hp] at hy; cases hy
      exact ⟨_, donM_kp hp7, by rw [e]; exact hst⟩
    · have hu7 : u ≠ 7 := fun h => by subst h; rw [h7] at hy; cases hy
      exact ⟨y, by rw [donM_kn hu1 hu7]; exact hy, hst⟩
  capEp := fun p' n cs l e b R hk hc => by
    have hp1 : p' ≠ p := fun h => by subst h; rw [donM_kp hp7] at hk; cases hk
    have hp7' : p' ≠ 7 := fun h => by subst h; rw [donM_k7 hp7] at hk; cases hk
    rw [donM_kn hp1 hp7'] at hk
    obtain ⟨q, hq⟩ := Q.capEp p' n cs l e b R hk hc
    have he1 : e ≠ p := fun h => by subst h; rw [hp] at hq; cases hq
    have he7 : e ≠ 7 := fun h => by subst h; rw [h7] at hq; cases hq
    exact ⟨q, by rw [donM_kn he1 he7]; exact hq⟩

theorem epCapPre_donM {L : Type} {aag : PASA L} {f : WFam} (h4 : aag.objAbs 4 = aag.objAbs 1) (hok : FamOk f) (hq : FamQ f) {p : ObjRef}
    {x : Tcb} (hp : (jS f).kheap p = some (.tcb x)) (hp7 : p ≠ 7) (hpd : p = 1 ∨ p = 5)
    (hr : PasRefined aag (donM p (jS f))) : EpCapPre aag 1 2 rwF (donM p (jS f)) where
  refined := hr
  inv := (donM_witSt (jS_witSt hok) hp hp7).invQ ((jS_witQ hq).donM hp (by simp [jS_kheap, jK]) hp7)
  cap := by
    have k : (donM p (jS f)).kheap 4 = some (.cnode 1 csF) := by
      rw [donM_kn (by rcases hpd with rfl | rfl <;> decide) (by decide)]; simp [jS_kheap, jK]
    refine ⟨(4, [false]), 0, ?_, Or.inr ⟨1, csF, k, csF_wf⟩, h4⟩
    unfold capsOfState
    dsimp only
    rw [k]
    simp [capOf, csF]
  thread := by
    rcases hpd with rfl | rfl
    · exact ⟨_, donM_kp (by decide)⟩
    · exact ⟨_, by rw [donM_kn (by decide) (by decide)]; exact k1_of f⟩

theorem WitSt.of_runSw {σ : State Unit} (S : WitSt σ) {d : ObjRef} {x : Tcb} (hd : d ≠ 0) (hx : σ.kheap d = some (.tcb x))
    (w : WitTcb x) : WitSt (runSwStep σ d (tcbAt σ d)) := by
  have e : tcbAt σ d = x := by simp only [tcbAt, hx]
  unfold runSwStep
  exact swStep_witSt (S.upd d (ko := .tcb { tcbAt σ d with tcbState := .running })
    (Or.inr (Or.inl ⟨_, rfl, hd, by rw [e]; exact witTcb_run w⟩))) _ _

theorem Good.of_runSw {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {d : ObjRef} {x : Tcb} (hx : σ.kheap d = some (.tcb x)) :
    Good Q (runSwStep σ d (tcbAt σ d)) := by
  have e : tcbAt σ d = x := by simp only [tcbAt, hx]
  unfold runSwStep
  exact (G.upd (p := d) (ko := .tcb { tcbAt σ d with tcbState := .running }) (fun y hy ep r pl => by cases hy; exact fun h => nomatch h)
    (fun y hy => by cases hy; rw [e]; exact (G.tcb d x hx).state (fun o a m => by simp [tcbStToAuth] at m))
    (fun h => by subst h; obtain ⟨q, hq⟩ := G.q2; rw [hx] at hq; cases hq) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)).congr
    (swStep_kheap _ _ _)

/-- The statement of the receive-from-an-SC-owner witness, under a policy `aag`. -/
def RecvScOutcome {L : Type} (aag : PASA L) : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (donM 5 (jS (fRecv plP o))) ∧ AcInvQcapA (donM 5 (jS (fRecv plP o))) ∧
    EpCapPre aag 1 2 rwF (donM 5 (jS (fRecv plP o))) ∧ RecvScHead 1 2 5 plP 7 (donM 5 (jS (fRecv plP o)))) ∧
  ReadsEquiv aag (donM 5 (jS (fRecv plP nIdle))) (donM 5 (jS (fRecv plP nAct))) ∧
  donM 5 (jS (fRecv plP nIdle)) ≠ donM 5 (jS (fRecv plP nAct)) ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (donM 5 (jS (fRecv plP nIdle)))).1 ∧
    ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (donM 5 (jS (fRecv plP nAct)))).1 ∧
    ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined aag s' ∧ PasRefined aag t'

theorem receiveIpc_sc_core_gen {L : Type} {aag : PASA L} {l : L} {Q : Auth → Prop} (A : WitAag aag l Q) (hs : Q .syncSend) :
    RecvScOutcome aag := by
  have hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (fRecv plP o) := fun o ho => fRecv_ok plP o (ntfn_ok ho)
  have Sw : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (donM 5 (jS (fRecv plP o))) := fun o ho =>
    donM_witSt (jS_witSt (hok o ho)) (k5_of _) (by decide)
  have Gw : ∀ o, (o = nIdle ∨ o = nAct) → Good Q (donM 5 (jS (fRecv plP o))) := fun o ho =>
    (jS_good (Q := Q) (f := fRecv plP o) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1)
      (tiF_snd plP rfl hs (fun h => by cases h))).donM (k5_of _) (by decide) (by decide)
  have Rw : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (donM 5 (jS (fRecv plP o))) := fun o ho => A.refined _ (Sw o ho) (Gw o ho)
  have post : ∀ o, (o = nIdle ∨ o = nAct) →
      WitSt (runSwStep (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5
        (tcbAt (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5)) ∧
      Good Q (runSwStep (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5
        (tcbAt (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5)) := fun o ho => by
    have hrest := (recv_facts_g (don_recv_head plP rfl o)).rest
    have hx5 : (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge).kheap 5 = some (.tcb { (fRecv plP o).t5 with tcbSchedContext := some 7 }) :=
      (hrest 5 (by decide) (by decide)).trans (d5k5 _)
    obtain ⟨S1, x1, hx1, w1⟩ := (Sw o ho).of_xfer (e := 2) (snd := 5) (rcv := 1) (d5k2 _) (d5k5 _) (d5k1 _) 5 plP.senderBadge
    exact ⟨S1.of_runSw (by decide) hx5 (witTcb_sc ((jS_witSt (hok o ho)).tcb _ _ (k5_of _)).2 (by decide)),
      ((Gw o ho).of_xfer (e := 2) (snd := 5) (rcv := 1) (d5k2 _) (d5k5 _) (d5k1 _) 5 plP.senderBadge).of_runSw hx5⟩
  have P := jS_pair_gen aag l A.lsub A.hidden (fRecv plP nIdle) pair_ne
  have D := donM_equiv P.1 P.2.1 5 (by rw [tcbAt_jS5, tcbAt_jS5])
  have ms := receiveIpc_sc_out (don_recv_sc_head nIdle) 0 rwF true
  have mt := receiveIpc_sc_out (don_recv_sc_head nAct) 0 rwF true
  have ms' : ((), runSwStep (rxStep (donM 5 (jS (fRecv plP nIdle))) 1 2 5 plP.senderBadge) 5
      (tcbAt (rxStep (donM 5 (jS (fRecv plP nIdle))) 1 2 5 plP.senderBadge) 5)) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (donM 5 (jS (fRecv plP nIdle)))).1 := by rw [ms]; rfl
  have mt' : ((), runSwStep (rxStep (donM 5 (jS (fRecv plP nAct))) 1 2 5 plP.senderBadge) 5
      (tcbAt (rxStep (donM 5 (jS (fRecv plP nAct))) 1 2 5 plP.senderBadge) 5)) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (donM 5 (jS (fRecv plP nAct)))).1 := by rw [mt]; rfl
  have k0 : ∀ o, (o = nIdle ∨ o = nAct) → (runSwStep (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5
      (tcbAt (rxStep (donM 5 (jS (fRecv plP o))) 1 2 5 plP.senderBadge) 5)).kheap 0 = some (.notification o) := fun o ho => by
    have hrest := (recv_facts_g (don_recv_head plP rfl o)).rest
    unfold runSwStep
    rw [swStep_kheap, updK_other (by decide), hrest 0 (by decide) (by decide), donM_kn (by decide) (by decide)]
    simp [jS_kheap, jK, fRecv, fBase]
  refine ⟨fun o ho => ⟨Rw o ho, (Sw o ho).invQ ((jS_witQ (fRecv_q plP o)).donM (k5_of _) (by simp [jS_kheap, jK]) (by decide)),
    epCapPre_donM A.cap4 (hok o ho) (fRecv_q plP o) (k5_of _) (by decide) (Or.inr rfl) (Rw o ho), don_recv_sc_head o⟩, D.1, ?_,
    _, _, ms', mt', (receiveIpc_sc_reads_respects _ l 1 2 5 7 plP A.rd5 0 rwF true _ _ D.1 D.2 (don_recv_sc_head nIdle)
      (don_recv_sc_head nAct) _ ms' _ mt').2.1, k0 nIdle (Or.inl rfl), k0 nAct (Or.inr rfl),
    A.refined _ (post nIdle (Or.inl rfl)).1 (post nIdle (Or.inl rfl)).2, A.refined _ (post nAct (Or.inr rfl)).1 (post nAct (Or.inr rfl)).2⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  rw [donM_kn (by decide) (by decide), donM_kn (by decide) (by decide)] at this
  simp [jS_kheap, jK, fRecv, fBase] at this
  exact pair_ne this

theorem receiveIpc_sc_outcome4 : RecvScOutcome aag4 := receiveIpc_sc_core_gen A4 rfl

/-! ### Item 3: Reply-linking donation steps -/

theorem WitSt.of_runSw' {σ : State Unit} (S : WitSt σ) {d : ObjRef} {x : Tcb} (hd : d ≠ 0) (w : WitTcb x) : WitSt (runSwStep σ d x) := by
  unfold runSwStep
  exact swStep_witSt (S.upd d (ko := .tcb { x with tcbState := .running }) (Or.inr (Or.inl ⟨_, rfl, hd, witTcb_run w⟩))) _ _

theorem donStep_witSt {σ : State Unit} (S : WitSt σ) {sc d f : ObjRef} {c : SchedContext} {n : Nat} {xf xd : Tcb}
    (hf : σ.kheap f = some (.tcb xf)) (hd : σ.kheap d = some (.tcb xd)) (hsc0 : sc ≠ 0) (hc : ∀ r ∈ c.scReplies, r ≠ 0)
    (hy : c.scYieldFrom = none) : WitSt (donStep σ sc d f c n xf xd) := by
  obtain ⟨hd0, wd⟩ := S.tcb d xd hd
  have S3 := (donMid_witSt S hf).upd sc (ko := .schedContext { c with scTcb := some d } n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, n, rfl, hsc0, fun t h => by cases h; exact hd0, hc, hy⟩))))))
  exact S3.upd d (ko := .tcb { xd with tcbSchedContext := some sc }) (Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_sc wd hsc0⟩))

theorem clearOld_witSt {σ : State Unit} (S : WitSt σ) {c : SchedContext}
    (hn : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, σ.kheap r0 = some (.reply y0)) : WitSt (clearOld σ c) := by
  unfold clearOld
  cases h : c.scReplies with
  | nil => exact S
  | cons r0 rs =>
    obtain ⟨y0, hy0⟩ := hn r0 rs h
    obtain ⟨h00, -, h0t⟩ := S.rep r0 y0 hy0
    dsimp only
    have e : replyAt σ r0 = y0 := by simp only [replyAt, hy0]
    rw [e]
    exact S.upd r0 (ko := .reply { y0 with replySc := none }) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, h00, (fun s h => nomatch h), h0t⟩))))

theorem WitSt.of_bind {σ : State Unit} (S : WitSt σ) {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply} (hsc0 : sc ≠ 0) (hr0 : r ≠ 0)
    (ht : ∀ t, c.scTcb = some t → t ≠ 0) (hyf : c.scYieldFrom = none) (hyt : ∀ t, y.replyTcb = some t → t ≠ 0)
    (hrs : ∀ r' ∈ c.scReplies, r' ≠ 0) (hn : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, σ.kheap r0 = some (.reply y0)) :
    WitSt (bindStep σ sc r c n y) :=
  ((clearOld_witSt S hn).upd sc (ko := .schedContext { c with scReplies := r :: c.scReplies } n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, n, rfl, hsc0, ht, fun r' hr' => by
      rcases List.mem_cons.1 hr' with rfl | h
      · exact hr0
      · exact hrs r' h, hyf⟩))))))).upd r (ko := .reply { y with replySc := some sc })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, (fun s h => by cases h; exact hsc0), hyt⟩))))

theorem replyDonStep_witSt {σ : State Unit} (S : WitSt σ) {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hd : σ.kheap d = some (.tcb xd)) (hy : σ.kheap r = some (.reply y))
    (hsc : σ.kheap sc = some (.schedContext c n)) (hk : StackOk r c σ) (pd : p ≠ d) :
    WitSt (replyDonStep σ p d r sc c n xp xd y) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have ps : p ≠ sc := fun e => by rw [e, hsc] at hp; cases hp
  have ds : d ≠ sc := fun e => by rw [e, hsc] at hd; cases hd
  obtain ⟨hsc0, ht, hrs, hyf⟩ := S.scObj hsc
  obtain ⟨hr0, -, hyt⟩ := S.rep _ _ hy
  obtain ⟨hp0, -⟩ := S.tcb _ _ hp
  obtain ⟨S1, hP, hPc⟩ := S.of_push hp hy pr
  have hn : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, (replyPushStep σ p r).kheap r0 = some (.reply y0) :=
    fun r0 rs h => (hk.pushed hp hy r0 rs h).2
  have S2 : WitSt (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) :=
    S1.of_bind hsc0 hr0 ht hyf (fun t h => by cases h; exact hp0) hrs hn
  have hf : (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }).kheap p =
      some (.tcb { xp with tcbState := .blockedOnReply r }) := by
    unfold bindStep
    rw [updK_other pr, updK_other ps, clearOld_kheap (fun r0 rs h e => by
      obtain ⟨y0, hy0⟩ := hn r0 rs h; rw [← e, hPc] at hy0; cases hy0)]
    exact hPc
  have hd' : (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }).kheap d = some (.tcb xd) := by
    unfold bindStep
    rw [updK_other dr, updK_other ds, clearOld_kheap (fun r0 rs h e => by
      obtain ⟨y0, hy0⟩ := hn r0 rs h; rw [← e, hP d (Ne.symm pd) dr, hd] at hy0; cases hy0), hP d (Ne.symm pd) dr]
    exact hd
  exact donStep_witSt S2 hf hd' hsc0 (fun r' hr' => by
    rcases List.mem_cons.1 hr' with rfl | h
    · exact hr0
    · exact hrs r' h) hyf

/-! ### Item 3: the donating Call and the receive of a donating Call (one-label policy) -/

theorem runSwStep_kheap_ne {σ : State Unit} {d y : ObjRef} {x : Tcb} (h : y ≠ d) : (runSwStep σ d x).kheap y = σ.kheap y := by
  unfold runSwStep; rw [swStep_kheap, updK_kheap, Function.update_of_ne h]

/-- A notification of `σ` is untouched by the donating Call (every write is to a thread, the endpoint, a Reply object or the context). -/
theorem callDon_notification {σ : State Unit} {p e d r sc x : ObjRef} {cg : Bool} {o : Notification} (h : DonCallHead p e d r cg sc σ)
    (badge : Badge) (hx : σ.kheap x = some (.notification o)) :
    (callDonStep σ p e d r badge sc).kheap x = some (.notification o) := by
  obtain ⟨c, n, xp, xd, y, hsc2, hcp, hsp, hks, hp2, hxp, hxf, hd2, hxd, hy2, es⟩ := callDon_facts h badge
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨-, xs, xr1, hks', hkr1, -⟩ := h.xfer
  obtain ⟨c0, n0, hsc0, -⟩ := h.ctx
  obtain ⟨y0, hy0, -⟩ := h.reply
  have xd' : x ≠ d := fun e' => by rw [e', hkr1] at hx; cases hx
  have xe : x ≠ e := fun e' => by rw [e', hq] at hx; cases hx
  have xr : x ≠ r := fun e' => by rw [e', hy0] at hx; cases hx
  have xp' : x ≠ p := fun e' => by rw [e', hks'] at hx; cases hx
  have xs : x ≠ sc := fun e' => by rw [e', hsc0] at hx; cases hx
  have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
  have hxU : (unlinkStep (xferStep σ p e d badge) d r).kheap x = some (.notification o) := by
    rw [unl_other xd' xr, ha.rest x xd' xe]; exact hx
  rw [es, runSwStep_kheap_ne xd', replyDonStep_other xp' xd' xr xs (fun r0 rs h0 e' => by
    obtain ⟨-, y1, hy1⟩ := hks r0 rs h0; rw [← e', hxU] at hy1; cases hy1)]
  exact hxU

theorem recvDon_notification {σ : State Unit} {p e d r sc x : ObjRef} {pl : SenderPayload} {o : Notification}
    (h : DonRecvCall p e d r pl sc σ) (hx : σ.kheap x = some (.notification o)) :
    (recvDonStep σ p e d r pl.senderBadge sc).kheap x = some (.notification o) := by
  obtain ⟨c, n, xd, xp, y, hsc1, hcp, hsp, hks, hxd, hxds, hxp, hxps, hy1, es⟩ := recvDon_facts h
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  obtain ⟨c0, n0, hsc0, -⟩ := h.ctx
  obtain ⟨y0, hy0, -⟩ := h.reply
  have f := recv_facts_g h.toSendHeadG
  obtain ⟨-, xs, -, hks', -⟩ := h.xfer
  have xp' : x ≠ p := fun e' => by rw [e', hkr] at hx; cases hx
  have xe : x ≠ e := fun e' => by rw [e', hq] at hx; cases hx
  have xr' : x ≠ r := fun e' => by rw [e', hy0] at hx; cases hx
  have xd' : x ≠ d := fun e' => by rw [e', hks'] at hx; cases hx
  have xs' : x ≠ sc := fun e' => by rw [e', hsc0] at hx; cases hx
  have hxU : (rxStep σ p e d pl.senderBadge).kheap x = some (.notification o) := by rw [f.rest x xp' xe]; exact hx
  rw [es, replyDonStep_other xd' xp' xr' xs' (fun r0 rs h0 e' => by
    obtain ⟨-, y1, hy1'⟩ := hks r0 rs h0; rw [← e', hxU] at hy1'; cases hy1')]
  exact hxU

theorem callDonStep_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    WitSt (callDonStep (donM 1 (jS (fSend (some 3) o))) 1 2 5 3 7 7) := by
  have Sw : WitSt (donM 1 (jS (fSend (some 3) o))) := donM_witSt (jS_witSt (fSend_ok (some 3)
    (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho))) (k1_of _) (by decide)
  obtain ⟨c, n, xp, xd, y, hsc2, hcp, hsp, hks, hp2, hxp, hxf, hd2, hxd, hy2, es⟩ := callDon_facts (don_call_head o) 7
  rw [es]
  obtain ⟨S1, x5, hx5, w5⟩ := Sw.of_xfer (e := 2) (snd := 1) (rcv := 5) (d1k2 _) (d1k1 _) (d1k5 _) 5 7
  have h3 : (xferStep (donM 1 (jS (fSend (some 3) o))) 1 2 5 7).kheap 3 = some (.reply (fSend (some 3) o).rp) := by
    rw [(prefix_facts (don_call_head o).toRecvHead 7).2.2.2.2.rest 3 (by decide) (by decide)]; exact d1k3 _
  obtain ⟨S2, hU, hUr, hUd⟩ := S1.of_unlink hx5 h3 (by decide)
  exact (replyDonStep_witSt S2 hp2 hd2 hy2 hsc2 hks (by decide)).of_runSw' (by decide)
    (witTcb_sc (S2.tcb _ _ hd2).2 (S2.scObj hsc2).1)

theorem recvDonStep_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    WitSt (recvDonStep (donM 5 (jS (fRecv clP o))) 1 2 5 3 clP.senderBadge 7) := by
  have Sw : WitSt (donM 5 (jS (fRecv clP o))) := donM_witSt (jS_witSt (fRecv_ok clP o (ntfn_ok ho))) (k5_of _) (by decide)
  obtain ⟨c, n, xd, xp, y, hsc1, hcp, hsp, hks, hxd, hxds, hxp, hxps, hy1, es⟩ := recvDon_facts (don_recv_call_head o)
  rw [es]
  obtain ⟨S1, x1, hx1, w1⟩ := Sw.of_xfer (e := 2) (snd := 5) (rcv := 1) (d5k2 _) (d5k5 _) (d5k1 _) 5 clP.senderBadge
  exact replyDonStep_witSt S1 hxd hxp hy1 hsc1 hks (by decide)

/-- The statement of the donating-Call witness (one-label policy). -/
def CallDonOutcome : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (donM 1 (jS (fSend (some 3) o))) ∧
    AcInvQcapA (donM 1 (jS (fSend (some 3) o))) ∧ EpCapPre (wAag gF ExL.lo) 1 2 rwF (donM 1 (jS (fSend (some 3) o))) ∧
    DonCallHead 1 2 5 3 false 7 (donM 1 (jS (fSend (some 3) o)))) ∧
  ReadsEquiv (wAag gF ExL.lo) (donM 1 (jS (fSend (some 3) nIdle))) (donM 1 (jS (fSend (some 3) nAct))) ∧
  donM 1 (jS (fSend (some 3) nIdle)) ≠ donM 1 (jS (fSend (some 3) nAct)) ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (sendIpc (Z := Unit) true true 7 false true true 1 2 (donM 1 (jS (fSend (some 3) nIdle)))).1 ∧
    ((), t') ∈ (sendIpc (Z := Unit) true true 7 false true true 1 2 (donM 1 (jS (fSend (some 3) nAct)))).1 ∧
    ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t'

/-- The statement of the receive-of-a-donating-Call witness (one-label policy). -/
def RecvCallDonOutcome : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (donM 5 (jS (fRecv clP o))) ∧
    AcInvQcapA (donM 5 (jS (fRecv clP o))) ∧ EpCapPre (wAag gF ExL.lo) 1 2 rwF (donM 5 (jS (fRecv clP o))) ∧
    DonRecvCall 1 2 5 3 clP 7 (donM 5 (jS (fRecv clP o)))) ∧
  ReadsEquiv (wAag gF ExL.lo) (donM 5 (jS (fRecv clP nIdle))) (donM 5 (jS (fRecv clP nAct))) ∧
  donM 5 (jS (fRecv clP nIdle)) ≠ donM 5 (jS (fRecv clP nAct)) ∧
  ∃ s' t' : State Unit,
    ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (donM 5 (jS (fRecv clP nIdle)))).1 ∧
    ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (donM 5 (jS (fRecv clP nAct)))).1 ∧
    ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t'

theorem sendIpc_calldon_outcome : CallDonOutcome := by
  have hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (fSend (some 3) o) := fun o ho => fSend_ok (some 3)
    (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho)
  have Sw : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (donM 1 (jS (fSend (some 3) o))) := fun o ho =>
    donM_witSt (jS_witSt (hok o ho)) (k1_of _) (by decide)
  have Rw : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (donM 1 (jS (fSend (some 3) o))) := fun o ho => wit_refined (Sw o ho)
  have P := jS_pair (fSend (some 3) nIdle) pair_ne
  have D := donM_equiv P.1 P.2.1 1 (by rw [tcbAt_jS1, tcbAt_jS1])
  have ms : ((), callDonStep (donM 1 (jS (fSend (some 3) nIdle))) 1 2 5 3 7 7) ∈
      (sendIpc (Z := Unit) true true 7 false true true 1 2 (donM 1 (jS (fSend (some 3) nIdle)))).1 := by
    rw [sendIpc_calldon_out (don_call_head nIdle) true (Or.inr rfl) true 7]; rfl
  have mt : ((), callDonStep (donM 1 (jS (fSend (some 3) nAct))) 1 2 5 3 7 7) ∈
      (sendIpc (Z := Unit) true true 7 false true true 1 2 (donM 1 (jS (fSend (some 3) nAct)))).1 := by
    rw [sendIpc_calldon_out (don_call_head nAct) true (Or.inr rfl) true 7]; rfl
  have k0 : ∀ o, (callDonStep (donM 1 (jS (fSend (some 3) o))) 1 2 5 3 7 7).kheap 0 = some (.notification o) := fun o => by
    exact callDon_notification (don_call_head o) 7 (by rw [donM_kn (by decide) (by decide)]; simp [jS_kheap, jK, fSend, fBase])
  refine ⟨fun o ho => ⟨Rw o ho, (Sw o ho).invQ ((jS_witQ (fSend_q (some 3) o)).donM (k1_of _) (by simp [jS_kheap, jK]) (by decide)),
    epCapPre_donM (by simp [wAag]) (hok o ho) (fSend_q (some 3) o) (k1_of _) (by decide) (Or.inl rfl) (Rw o ho), don_call_head o⟩,
    D.1, ?_, _, _, ms, mt, (sendIpc_calldon_reads_respects _ ExL.lo 1 2 5 3 7 (gF_canRead (by decide)) (gF_canRead (by decide)) (gF_canRead (by decide)) true 7
      false true (Or.inr rfl) _ _ D.1 D.2 (don_call_head nIdle) (don_call_head nAct) _ ms _ mt).2.1, k0 nIdle, k0 nAct,
    wit_refined (callDonStep_witSt nIdle (Or.inl rfl)), wit_refined (callDonStep_witSt nAct (Or.inr rfl))⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  rw [donM_kn (by decide) (by decide), donM_kn (by decide) (by decide)] at this
  simp [jS_kheap, jK, fSend, fBase] at this
  exact pair_ne this

theorem receiveIpc_calldon_outcome : RecvCallDonOutcome := by
  have hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (fRecv clP o) := fun o ho => fRecv_ok clP o (ntfn_ok ho)
  have Sw : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (donM 5 (jS (fRecv clP o))) := fun o ho =>
    donM_witSt (jS_witSt (hok o ho)) (k5_of _) (by decide)
  have Rw : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined (wAag gF ExL.lo) (donM 5 (jS (fRecv clP o))) := fun o ho => wit_refined (Sw o ho)
  have P := jS_pair (fRecv clP nIdle) pair_ne
  have D := donM_equiv P.1 P.2.1 5 (by rw [tcbAt_jS5, tcbAt_jS5])
  have ms : ((), recvDonStep (donM 5 (jS (fRecv clP nIdle))) 1 2 5 3 clP.senderBadge 7) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (donM 5 (jS (fRecv clP nIdle)))).1 := by
    rw [receiveIpc_calldon_out (don_recv_call_head nIdle) 0 rwF {} true]; rfl
  have mt : ((), recvDonStep (donM 5 (jS (fRecv clP nAct))) 1 2 5 3 clP.senderBadge 7) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (donM 5 (jS (fRecv clP nAct)))).1 := by
    rw [receiveIpc_calldon_out (don_recv_call_head nAct) 0 rwF {} true]; rfl
  have k0 : ∀ o, (recvDonStep (donM 5 (jS (fRecv clP o))) 1 2 5 3 clP.senderBadge 7).kheap 0 = some (.notification o) := fun o => by
    exact recvDon_notification (don_recv_call_head o) (by rw [donM_kn (by decide) (by decide)]; simp [jS_kheap, jK, fRecv, fBase])
  refine ⟨fun o ho => ⟨Rw o ho, (Sw o ho).invQ ((jS_witQ (fRecv_q clP o)).donM (k5_of _) (by simp [jS_kheap, jK]) (by decide)),
    epCapPre_donM (by simp [wAag]) (hok o ho) (fRecv_q clP o) (k5_of _) (by decide) (Or.inr rfl) (Rw o ho), don_recv_call_head o⟩,
    D.1, ?_, _, _, ms, mt, (receiveIpc_calldon_reads_respects _ ExL.lo 1 2 5 3 7 clP (gF_canRead (by decide)) (gF_canRead (by decide)) 0 rwF {} true
      _ _ D.1 D.2 (don_recv_call_head nIdle) (don_recv_call_head nAct) _ ms _ mt).2.1, k0 nIdle, k0 nAct,
    wit_refined (recvDonStep_witSt nIdle (Or.inl rfl)), wit_refined (recvDonStep_witSt nAct (Or.inr rfl))⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  rw [donM_kn (by decide) (by decide), donM_kn (by decide) (by decide)] at this
  simp [jS_kheap, jK, fRecv, fBase] at this
  exact pair_ne this

/-- **The donating tops' preconditions are satisfiable**, in states of the family with a scheduling context (`PasRefined`, `AcInvQcapA`
and `EpCapPre` come with them, `sendIpc_donate_outcome` and its siblings): a donating Send, a donating Call, a receive of a sender
that owns a context, a receive of a donating Call. -/
theorem tops_don_wit (o : Notification) :
    SendDonPre (wAag gF ExL.lo) 1 2 true false false false (donM 1 (jS (fSend none o))) ∧
    SendDonPre (wAag gF ExL.lo) 1 2 true true false true (donM 1 (jS (fSend (some 3) o))) ∧
    RecvPreD (wAag gF ExL.lo) 1 2 true (donM 5 (jS (fRecv plP o))) ∧
    RecvReplyPreD (wAag gF ExL.lo) 1 2 3 (donM 5 (jS (fRecv clP o))) := by
  have p5 := gF_peer 5 (by decide)
  have a : PartDon (wAag gF ExL.lo) 1 2 false (donM 1 (jS (fSend none o))) := ⟨(5, 7), don_head o, p5⟩
  have b : PartCallDon (wAag gF ExL.lo) 1 2 false (donM 1 (jS (fSend (some 3) o))) := ⟨(5, 3, 7), don_call_head o, p5, gF_canRead (by decide)⟩
  exact ⟨Or.inl a, Or.inl b, Or.inl (Or.inl (Or.inr ⟨(5, plP, 7), don_recv_sc_head o, p5⟩)),
    Or.inl (Or.inl (Or.inr ⟨(5, clP, 7), don_recv_call_head o, p5, gF_canRead (by decide)⟩))⟩

end

end Fl4ProofsA64.P4
