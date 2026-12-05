/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`Recv` with a sender waiting, at the record**: `handle_recv` on an endpoint holding waiting senders whose head sender has no fault and transfers no extra caps.
The message (or, for a faulted sender, the fault message) is transferred to the receiver. A non-call sender without a
fault runs and may become the pending switch target; a call or faulted sender, without a reply object to push, becomes
`Inactive` and no switch target. P1's facts come from
`receive_ipc.rpw`.

* `BodyOKA.ofEntrySwA`: `BodyOKA.ofEntry` allowing a pending switch to a `schedulable` thread and a release queue
  that only shrinks.
* `JStage3A.ntfnWait_recvSA`: the notification waiters across `receive_from_sender_fpA`'s write set.
* **`JSyscallA.recvSendA`**: `HRecvPostA`.

[S] the endpoint holds waiting senders; its head sender has no fault and transfers no extra caps, or has a fault in
`FaultOKA`, or has any timeout fault (`hsnd`; `tmoSelA` splits it by the sender's SC; a call or a non-call sender); `can_reply` with an unlinked reply object named by the REPLY register (`hrp`, `hrcap`) or without one; a call or faulted sender then cannot grant (`hng`: it becomes `Inactive`, nothing is pushed; the push is `recvPushA`); no bound notification, or one that is not active and (when blocking) whose SC is not the
receiver's (`BndOKA`); `numNodes = 1`. The receiver needs no SC (a passive replier): no reply push happens here.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
import Fl4ProofsA64.P3.Stage3SendNarrowA
import Fl4ProofsA64.P3.Stage3RecvSendQA
import Fl4ProofsA64.P3.Stage3RecvSendFpA
import Fl4ProofsA64.P3.Stage3RecvSendFrA
import Fl4ProofsA64.P3.Stage3RecvSendSwA
import Fl4ProofsA64.P3.Stage3RecvSendCscA
import Fl4ProofsA64.P3.Stage3RecvTmoFpA
import Fl4ProofsA64.P3.Stage3RecvReplyPinA
import Fl4ProofsA64.P3.Stage3RecvTmoSelA
import Fl4ProofsA64.P3.Stage3RecvFrontA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 J7 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **`BodyOKA.ofEntry` with a pending switch to a `schedulable` thread** (module docstring). -/
theorem BodyOKA.ofEntrySwA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hact : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread ∨
      ∃ u, σ'.schedulerAction = .switchThread u ∧ schedulable u σ' = true)
    (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : ∀ y ∈ σ'.releaseQueue, y ∈ σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart) :
    BodyOKA σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk _ _ => ?_, fun h x hx => ?_⟩, fun t e => ?_, fun h => ?_, fun y' k hk _ _ _ o ho => ?_⟩
  · have := J.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hsc] at hk
    obtain ⟨y, hy, e1, e2, -⟩ := hobj y' k hk
    constructor
    · intro z j hz
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact J.offReady y k hy
    · intro hpos z j hz hactive
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hpos
      refine J.offOK hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hsc ▸ h)
  · rcases hrun h x (hthr ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases hact with h | h | ⟨u, h, hu⟩
    · rw [h, J.act] at e; cases e
    · rw [h] at e; cases e
    · rw [h] at e; cases e; exact hu
  · rw [hsc] at h ⊢; exact J.curScNotIdle h
  · rw [hsc] at hk
    obtain ⟨y, hy, -, -, e3⟩ := hobj y' k hk
    obtain ⟨x, hx, hxs, -⟩ := J.curInv.tcb
    obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ x _ hx hxs
    rw [hy] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [e3, hzt] at ho
    exact fun hm => J.curInv.notRel (by have h := hrel _ hm; rwa [← Option.some.inj ho] at h)

variable (J0 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m) in
include J0 in
/-- **`NtfnWaitKeepA`** across `receive_from_sender_fpA`'s write set: the threads waiting on a notification are not on
the endpoint (the sender is), so no `Ep` link or block word of theirs is written; the receiver's registers are below
its links and block word. -/
theorem JStage3A.ntfnWait_recvSA {t e sd : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hsd : sd ∈ Z.T)
    (hsb : L.mem s (Notif.tBlockA sd) = e)
    (w : WritesIn st s s' (RecvSFpA st Z.T Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e sd)) :
    NtfnWaitKeepA Z.T N (L.mem s) (L.mem s') := by
  intro y hy hN
  have hP := J0.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have notE : ∀ u ∈ Z.T, L.mem s (Notif.tBlockA u) = e → u ≠ y := fun u _ hu c => by
    subst c
    rw [hu] at hN
    have := hP.ne e hN e he
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
      have := J0.sr.place.apart u y .tcb .tcb ((J0.sr.thT u).2 hu) ((J0.sr.thT y).2 hy) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    refine w.mem_eq hal ?_
    rintro (c | c | c)
    · rcases c with c | ⟨u, hu, hub, c⟩ | ⟨r, c⟩ | c
      · have := hP.e.et e he y hy; unfold EW at c; omega
      · have := apart u hu (notE u hu hub)
        have := (hP.e.tcb u hu).fits
        unfold TL at c; omega
      · have hft := (hP.e.tcb t ht).fits
        have h1 := regIdxA_lt r
        rw [Endp.regA_val (hP.e.tcb t ht) h1] at c
        by_cases ety : t = y
        · subst ety; omega
        · have := apart t ht ety; omega
      · have := hP.e.bt _ c y hy; omega
    · have h1 : b.val = sd.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb sd hsd)
      have := apart sd hsd (notE sd hsd hsb)
      omega
    · rw [hb] at c
      exact J0.tcbWord_offMwrA hy (by omega) (by omega) c
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1


set_option maxHeartbeats 4000000 in
/-- **The front of `handle_recv` for either reply argument**: a `Null` reply register (no REPLY lookup), or the unlinked
reply object looked up (`recvFrontA`), from the receive core. -/
theorem RecvPreA.recvFrontRpA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p badge : U64} {send grant grantReply blk canReply : Bool} {rc : capability.Cap} {Out : State Unit → Prop}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (core : RecvCoreA st AR ar nA n Z.Cs s a m (.Endpoint p badge send true grant grantReply) blk rc
      (absCapA (.Endpoint p badge send true grant grantReply)) (absCapA rc) σ Out) :
    HRecvPostA st AR ar nA n Z.Cs s a m blk canReply σ Out := by
  rcases hrp with ⟨rfl, rfl⟩ | ⟨rfl, r0, g, rfl, -, -, hl⟩
  · have htZ : L.curW s ∈ Z.T := J.sr.curT
    set t := L.curW s with ht_def
    have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
    obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
    have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
    obtain ⟨s2, σ2, hipc, hrecv, hout, hrel, hcur, hbody⟩ := core
    have hSt := J.j.1.st
    have hV := J.j.1.cv
    have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [← r.regs cap_register, regIdxA_capA]; rfl
    refine ⟨s2, a, σ2, ?_, ?_, hout, hrel, hcur, hbody⟩
    · unfold syscall.handle_recv
      rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
      rw [show L.curW s = t from rfl, hcap]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact hipc
    · have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
          ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
        unfold NonDet.liftM
        rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
        rfl
      have hc0 : (lookupCap (Z := Unit) (specPtr t)
          (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
          ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := by
        have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
          (L.mem s (regWA t layout.reg.CAP))) hcap
        obtain ⟨e, he, hrel⟩ := l
        cases e with
        | error _ => exact hrel.elim
        | ok ac =>
          obtain rfl : ac = absCapA (.Endpoint p badge send true grant grantReply) :=
            (show absCapA (.Endpoint p badge send true grant grantReply) = ac from hrel.2).symm
          exact he
      rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
      apply mem_bindA.2
      refine ⟨(.ok (), σ2), ?_, rfl⟩
      have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
          ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
      rw [run_bind_okA hc1]
      dsimp only [absCapA]
      rw [if_pos (by simp [AllowRecv, rightsOfA])]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_bind_okA (run_returnOkA _ _)]
      unfold NonDetE.liftE
      rw [ExceptT.run_lift]
      exact mem_bindA.2 ⟨((), σ2), hrecv, rfl⟩
  · exact RecvPreA.recvFrontA J hcap hl core

set_option maxHeartbeats 4000000 in
/-- **`Recv` with a sender waiting, with or without a reply object** (module docstring). -/
theorem RecvPreA.recvSendA_core
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rv : U64} {send grant grantReply blk : Bool} {rc : capability.Cap}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hra : ReplyArgA Rp (L.mem s) rc (absCapA rc) rv) (hrcA : ReplyCapA Rp rc (absCapA rc) rv)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
    (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
    (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
    RecvCoreA st AR ar hPl.ipa n Z.Cs s a m (.Endpoint p badge send true grant grantReply) blk rc
      (absCapA (.Endpoint p badge send true grant grantReply)) (absCapA rc) σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (optRef rv) (specPtr sd :: q) σ).1) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hbnd := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩
  -- the sender
  obtain ⟨hst1, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
  have hsdx : sd ∈ xs0 := by
    have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd hsdx).1
  have hsb : L.mem s (Notif.tBlockA sd) = p := (hB sd hsdx).2
  obtain ⟨xs, hks, rs⟩ := J.ep.tcb sd hsdT
  obtain ⟨e', dd, hsst⟩ := tsCode_four (rs.st.symm.trans hs4)
  have hsnd' : (xs.tcbFault = none ∧ ∀ e' dd, xs.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      (∃ f, xs.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f) ∨
      ∃ b, xs.tcbFault = some (.timeout b) ∧ xs.tcbSchedContext ≠ none :=
    (hsnd xs xt hks hkc).imp_right fun ⟨_, hf, hok⟩ => J.toJStage3A.sndFaultSelA hsdT hks _ hf hok
  have hX : XferCaseA xs dd.senderCanGrant := by
    rcases hsnd' with g | ⟨f, hf, -⟩ | ⟨b, hf, -⟩
    · exact Or.inl ⟨g.1, g.2 e' dd hsst⟩
    · exact Or.inr ⟨f, hf⟩
    · exact Or.inr ⟨_, hf⟩
  have hrdat : ∀ r' g', rc = .Reply r' g' → r' ∈ Rp ∧ L.mem s (Endp.rTcbA r') = 0#u64 := fun r' g' c => by
    rcases hra with ⟨h0, -⟩ | ⟨b', r2, h', -, hr, h0⟩
    · rw [h0] at c; cases c
    · rw [h'] at c; cases c; exact ⟨hr, h0⟩
  have hpl : ∀ b, rc = .Reply rv b → L.mem s (Endp.rTcbA rv) = 0#u64 ∨ L.mem s (Endp.rTcbA rv) = t :=
    fun b h => Or.inl (hrdat rv b h).2
  have hrnp : ∀ e'' dd', xs.tcbState = .blockedOnSend e'' dd' → (dd'.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      rv = 0#u64 ∨ (dd'.senderCanGrant = false ∧ dd'.senderCanGrantReply = false) := fun e'' dd' h hcf => by
    by_cases h0 : rv = 0#u64
    · exact Or.inl h0
    · exact Or.inr (hng h0 xs hks e'' dd' h hcf)
  have hcfOf : ∀ dd' : SenderPayload, ¬ (dd'.senderIsCall = false ∧ xs.tcbFault = none) →
      (dd'.senderIsCall = true ∨ xs.tcbFault ≠ none) := fun dd' hr => by
    cases hc : dd'.senderIsCall
    · exact Or.inr fun c => hr ⟨hc, c⟩
    · exact Or.inl rfl
  -- no reply push happens, so the receiver needs no SC (a passive replier)
  have hsct : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) →
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) → optRef rv ≠ none →
      ¬ (xs.tcbFault.elim false isTimeoutFault = true) →
      xt.tcbSchedContext ≠ none := fun hcf hg hne _ => by
    rcases hrnp e' dd hsst hcf with h0 | h0
    · exact absurd (by rw [h0]; exact optRef_zero) hne
    · rcases hg with c | c
      · rw [h0.1] at c; cases c
      · rw [h0.2] at c; cases c
  have hts : specPtr t ≠ specPtr sd := fun h => by
    rw [h, hks] at hkt
    cases hkt
    rcases hrunS with e | e <;> rw [e] at hsst <;> cases hsst
  have hsdi : specPtr sd ≠ σ.idleThread := by
    obtain ⟨x, hx, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hks] at hx
    cases hx
    rw [hsst] at hs
    cases hs
  have hsdth : Z.th sd = some .tcb := (J.sr.thT sd).2 hsdT
  have hon : L.mem s (affA sd) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff sd hsdT)
    have y := hCs _ J.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnb : tsCode xt.tcbState ≠ 4 := by rcases hrunS with e | e <;> rw [e] <;> simp [tsCode]
  have hu := J.toJStage3A.bufFrameA htZ hkt true
  have hal := J.toJStage3A.bufAlign0A htZ hkt true
  have hoff := J.toJStage3A.slotOffEwA
  -- FL4 and the spec: `receive_from_sender`
  have both : endpoint.receive_from_sender st ar s a t p rv ⦃ r =>
      (r.2 = a ∧ ¬ (specRecvSendA (specPtr t) (specPtr p) (optRef rv) (specPtr sd :: q) σ).2 ∧
        ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr p) (optRef rv) (specPtr sd :: q) σ).1 ∧
          EpStateRel Z.T E Rp Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
          FpA st Z.T E Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ s r.1) ∧
      WritesIn st s r.1 (RecvSFpA st Z.T Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t p sd) ⦄ := by
    by_cases htm : ∃ b, xs.tcbFault = some (.timeout b) ∧ xs.tcbSchedContext ≠ none
    · -- a timeout fault of a sender with an SC: `update_consumed` writes the SC
      obtain ⟨bd, hf, hsc⟩ := htm
      have hTO : TimeoutScOpA st ar Z.T E Rp Bf (IpcSchedRelA st Z m κ)
          (fun u => ∀ c < fl4A64Platform.numNodes, specPtr u ≠ m.idleThreadOf c) :=
        (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.2.1
      have hni := J.toJStage3A.idleNoFault.notIdle hks hf
      obtain ⟨x0, hx0, hp0⟩ := J.sr.sch.tcb sd hsdT
      have hscT : xs.tcbSchedContext = optScA m (L.mem s (scA sd)) :=
        (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hks.symm.trans hx0)))).trans hp0
      have hsc0 : L.mem s (scA sd) ≠ 0#u64 := fun h => hsc (by rw [hscT, h, optScA, if_pos rfl])
      have hname := J.sr.scName_of_notIdle hsdT hsc0 hni
      have hsc' : xs.tcbSchedContext = some (specPtr (L.mem s (scA sd))) := by
        rw [hscT, optScA, if_neg hsc0]
        exact congrArg some hname
      obtain ⟨y, k, hy, -⟩ := J.sr.inv.back _ xs _ hks hsc'
      have hscW : ∀ b : U64, (L.mem s (scA sd)).val ≤ b.val ∧
          b.val < (L.mem s (scA sd)).val + 2 ^ (k + minSchedContextBits) → MWrA (st := st) Z m σ s b :=
        fun b hb => Or.inl ⟨_, J.sr.rest.scMem sd hsdT hsc0, y, k, by rw [hname]; exact hy, hb⟩
      exact WP.spec_mono (receive_from_sender_tmoScA (ar := ar) hO hF hTO J.iplaced.e J.sr.place s a σ J.ep hSR
        J.j.1.st J.bufCover J.bufNative hoff htZ hthT hkt hnb hp hk hsdth hks hf rv
        (fun e'' dd' h => hrnp e'' dd' h (Or.inr (by rw [hf]; exact fun c => by cases c))) hni hsc0 hsc' hy hscW)
        fun _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
    have hcaseF : ∀ e'' dd', xs.tcbState = .blockedOnSend e'' dd' →
        (xs.tcbFault = none ∧ (dd'.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
          unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
        ∃ f, xs.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f := fun e'' dd' h => by
      rcases hsnd' with g | g | g
      · exact Or.inl ⟨g.1, g.2 e'' dd' h⟩
      · exact Or.inr g
      · exact absurd g htm
    have body := receive_from_senderA (ar := ar) hO hF J.iplaced.e J.sr.place s a σ J.ep hSR J.j.1.st J.j.1.cv J.bufCover
      J.bufNative hoff htZ hthT hkt hnb hp hk hsdth hks hu rv rfl hcaseF
      (fun e'' dd' h => by
        by_cases hr : dd'.senderIsCall = false ∧ xs.tcbFault = none
        · exact Or.inl ⟨hr.1, hr.2, hon⟩
        · have hcf := hcfOf dd' hr
          refine Or.inr ⟨hcf, ?_⟩
          rcases hrnp e'' dd' h hcf with h0 | h0
          · exact Or.inr (by rw [h0]; exact optRef_zero)
          · exact Or.inl h0)
    have narrow := receive_from_sender_fpA (ar := ar) hO hF J.iplaced.e J.sr.place s a σ J.ep hSR J.j.1.st J.j.1.cv J.bufCover
      J.bufNative hoff htZ hthT hkt hnb hp hk hsdth hks hu rv hcaseF
      (fun e'' dd' h => by
        by_cases hr : dd'.senderIsCall = false ∧ xs.tcbFault = none
        · exact Or.inl ⟨hr.1, hr.2, hon⟩
        · have hcf := hcfOf dd' hr
          exact Or.inr ⟨hcf, hrnp e'' dd' h hcf⟩)
    exact WP.spec_and body narrow
  obtain ⟨⟨s2, a2⟩, eb, ⟨ha2, -, σ2, hmem, E2, ⟨Q, Rl, sr2⟩, w⟩, wn⟩ := exists_of_specA both
  simp only at ha2 eb E2 sr2 w wn
  subst ha2
  -- FL4: `receive_ipc`, `handle_recv`
  have hdisp : rcvDispA st ar s a2 t p blk rv ⦃ q' => q' = (s2, a2) ⦄ := by
    unfold rcvDispA
    step with obj.Ep.state.spec as ⟨st0, hst0⟩
    rw [epState_eq, hst1] at hst0
    subst hst0
    rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.2]; decide)]
    rw [eb]
    exact (WP.spec_ok _).2 rfl
  have hipc : endpoint.receive_ipc st ar s a2 t (.Endpoint p badge send true grant grantReply) blk rc =
      ok (s2, a2) := by
    have h : endpoint.receive_ipc st ar s a2 t (.Endpoint p badge send true grant grantReply) blk rc ⦃ q =>
        q = (s2, a2) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) hrcA hpl) ?_
      rintro q rfl
      exact rcv_body_dispFlA J.ntfn J.ep htZ hkt hbnd hdisp
    obtain ⟨q', hq', e⟩ := spec_existsA h
    rw [hq', e]
  -- the spec: `handle_recv`
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have hrecv : ((), σ2) ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) blk (absCapA rc) σ).1 := by
    obtain ⟨hsr, -⟩ := replyArg_specA J.iplaced.e J.ep hra
    have hsr' : SpecReplyPlainA σ (specPtr t) (absCapA rc) (optRef rv) := by
      rcases hsr with h | ⟨r1, rr, xr, h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨r1, rr, xr, h1, h2, h3, Or.inl h4⟩
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ blk hsr', bndOK_specA hkt hk J.ntfn hbnd (optRef rv)]
    exact hmem
  -- P1's walk
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have hext : ∀ z ∈ (Aeneas.Std.Array.repeat 3#usize 0#u64).val, z ≠ 0#u64 → z ∈ OS := fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot hext
  have Pz := J.toJStage3A.sysPlace hext hslot hcov
  have hH : H p = some .ep := J.utIpc.ep p hp
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_ipc.rpw (st := st) (ar := ar) hA a2 t
      (.Endpoint p badge send true grant grantReply) blk rc p I J.core0 J.ko Pz (SW.start J.sys.sysl J.symL h)
      D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hH
      (fun k hk' => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun r' g' c => by
        obtain ⟨hr', -⟩ := hrdat r' g' c
        obtain ⟨rslot, hrs, hc'⟩ := hrcap r' g' c
        exact ⟨J.utIpc.reply r' hr', rslot, hrs, g', hc'⟩)
      (J.tcbs ▸ J.runVcpu) hnvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ2
  -- the spec outcome's facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr sd with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr sd ∧ dd.senderIsCall = false ∧ xs.tcbFault = none with hNdef
  have K : SIKA σ.idleThread M Nq false σ σ2 :=
    recvSend_run_sikA (M := M) (N := Nq) J.sr.place s hSt hV hthT hk hkt hks hal (optRef rv) hsst hsct hX
      (Or.inl rfl) (Or.inr rfl) (fun h h' => ⟨rfl, h, h'⟩) _ hmem
  have Qr : QBlkRA (specPtr '' E) (specPtr '' N) σ σ2 ∧ QStepA (optRef rv) none σ σ2 :=
    recvSend_run_qbRA (i := σ.idleThread) (M := M) (N := Nq) J.sr.place s hSt hV hthT hk hkt hks hal
      (optRef rv) hsst hsct hX (Or.inl rfl) (Or.inr rfl) (fun h h' => ⟨rfl, h, h'⟩) J.ipcSorted _ hmem
  obtain ⟨U2, run, run''⟩ := recvSend_run_frA J.sr.place s hSt hV hthT hkt hks hal (optRef rv) hsst hsct hX _ hmem
  have run' : ¬ (dd.senderIsCall = false ∧ xs.tcbFault = none) → ∀ z, σ2.kheap (specPtr sd) = some (.tcb z) →
      z.tcbState = .inactive := fun hr => by
    refine (run'' (hcfOf dd hr)).2 (fun h => ?_)
    rcases hrnp e' dd hsst (hcfOf dd hr) with h0 | h0
    · exact h.2 (by rw [h0]; exact optRef_zero)
    · rcases h.1 with c | c
      · rw [h0.1] at c; cases c
      · rw [h0.2] at c; cases c

  have sv : SchedValidA σ2 :=
    recvSend_run_schedValidA J.sr.place s hSt hV hthT hk hkt hks hal (optRef rv) hsst hsct
      (fun hcf hg hne => by
        rcases hrnp e' dd hsst hcf with h0 | h0
        · exact absurd (by rw [h0]; exact optRef_zero) hne
        · rcases hg with c | c
          · rw [h0.1] at c; cases c
          · rw [h0.2] at c; cases c) (J.boundActive) hts hX J.schedValid J.toJStage3A.rqDomPrioA _ hmem
  obtain ⟨sw2, lmt2⟩ := recvSend_run_swA J.sr.place s hSt hV hthT hk hkt hks hal (optRef rv) hsst hsct hX J.schedValid
    J.toJStage3A.rqDomPrioA J.body.sw (fun u hu => ⟨J.swCur u hu, J.swBlocked hks (by rw [hsst]; rfl) u hu⟩) _ hmem
  have C2 : CscKA σ σ2 := recvSend_run_cscA J.sr.place s hSt hV hthT hkt hks hal _ hsst hX _ hmem
  have hrt : ∀ r' ∈ Rp, DeadA st OS .reply s r' → ∀ y, σ2.kheap (specPtr r') = some (.reply y) → y.replyTcb = none := by
    intro r' hr' hd y hy
    obtain ⟨x, hx, keep⟩ := Qr.2.rt (specPtr r') y hy
    refine keep (fun h => ?_) (J.deadExt.replyTcb r' hr' hd x hx)
    have hne : rv ≠ 0#u64 := fun h0 => by rw [h0, optRef_zero] at h; cases h
    obtain ⟨g, hrc⟩ := hrv.resolve_left (fun hh => hne hh.2)
    obtain ⟨rslot, hrs, hc'⟩ := hrcap rv g hrc
    have e : r' = rv := specPtr_inj (Option.some.inj (h.trans (optRef_ne hne)))
    exact hd rslot hrs (e ▸ ⟨g, hc'⟩)
  -- the receiver's state word is kept
  have hst2 : L.mem s2 (stA t) = L.mem s (stA t) := by
    have hta := J.sr.core.tcbs t htZ
    refine wn.mem_eq (a_st hta).1 ?_
    have hv := Endp.val_st hta
    have apart : ∀ u ∈ Z.T, u ≠ t → u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := fun u hu ne => by
      have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT t).2 htZ) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    rintro (c | c | c)
    · rcases c with c | ⟨u, hu, -, c⟩ | ⟨r', c⟩ | c
      · have := J.iplaced.e.et p hp t htZ; unfold Endp.EW at c; omega
      · have := (J.iplaced.e.tcb u hu).fits
        unfold TL at c
        by_cases e : u = t
        · subst e; omega
        · have := apart u hu e; omega
      · rw [Endp.regA_val (J.iplaced.e.tcb t htZ) (regIdxA_lt r')] at c
        have := regIdxA_lt r'
        omega
      · have := J.iplaced.e.bt _ c t htZ; omega
    · have h' := congrArg (fun w : U64 => w.val) c
      simp only [hv, Endp.val_st (J.iplaced.e.tcb sd hsdT)] at h'
      exact hts (congrArg specPtr (UScalar.eq_of_val_eq (by omega)))
    · rw [stA_eq] at c
      exact J.toJStage3A.tcbWord_offMwrA htZ (by simp) (by simp) c
  have hxst : ∀ x, σ2.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .restart := by
    intro x hx
    obtain ⟨y, hy, r2⟩ := E2.tcb t htZ
    rw [hx] at hy
    cases hy
    have h2 : tsCode x.tcbState = tsCode xt.tcbState := by rw [← r2.st, hst2, r.st]
    rcases hrunS with e | e <;> rw [e] at h2 <;>
      (rcases hs : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rw [hs] at h2 <;>
        simp [tsCode] at h2 ⊢)
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ2.kheap (specPtr u) = some (.tcb x) →
      epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [specPtr_inj h] at hx
      rcases hxst x hx with e | e <;> rw [e] <;> exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx
      by_cases hr : dd.senderIsCall = false ∧ xs.tcbFault = none
      · rw [run hr.1 hr.2 x hx]; exact ⟨rfl, fun _ h => by cases h⟩
      · rw [run' hr x hx]; exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s2) := J.toJStage3A.ntfnWait_recvSA htZ hp hsdT hsb wn
  have wI : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := WritesIn.mono w fun _ => Or.inl
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    w.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkt] at hy; cases hy; rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
    · rw [h, hks] at hy; cases hy; rw [hsst] at hs; cases hs
  have sinv : SInvXA σ2 m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => h.elim (J.swCur u hu) (J.swBlocked hks (by rw [hsst]; rfl) u hu)) notM (fun h => h.elim (fun h => hidle h.symm) fun h => hsdi h.symm) ?_ ?_ ?_
      (fun y hy hr => by
        rcases hy with rfl | rfl
        · exact J.notRel (by rw [ct]; exact hr)
        · obtain ⟨x, hx, hrn⟩ := J.sinv.rlsRun _ hr; rw [hks] at hx; cases hx; rw [hsst] at hrn; cases hrn)
      (J.sidle.rdyA J.sinv)
      (fun q hq x y hx hy hf => by
        rcases hq with rfl | rfl
        · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
          rw [hkt] at hx0; cases hx0
          exact absurd (g.fault.trans (FaultStOkA.none J.sinv.faultSt hkt (by
            rcases hrunS with e | e <;> rw [e] <;> rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf
        · by_cases hr : dd.senderIsCall = false ∧ xs.tcbFault = none
          · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
            rw [hks] at hx0; cases hx0
            exact absurd (g.fault.trans hr.2) hf
          · rw [run' hr y hy]; exact Or.inr (Or.inr rfl))
    · intro y hy dm pr hm
      rcases hy with rfl | rfl
      · exact J.noQ dm pr (by rw [ct]; exact hm)
      · obtain ⟨x, hx, hr⟩ := J.sinv.rq dm pr _ hm
        rw [hks] at hx; cases hx; rw [hsst] at hr; cases hr
    · intro y hy
      obtain ⟨rfl, hcl, hfn⟩ := hy
      exact ⟨fun h => hts (h.trans ct).symm, hsdi, fun c hc' h => notM c hc' (Or.inr h),
        fun z hz => by rw [run hcl hfn z hz]; rfl⟩
    · intro y hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨xs, hks⟩
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · exact hnvm h
    · rw [h] at hs4; revert hs4; unfold sched.TS_RUNNING_VM; decide
  have ntfn := J.toJStage3A.ntfn_ipcA wI K E2 wk (fun u hu hm x hx p' h => by
    rcases hm with hm | hm
    · rw [hm, hkt] at hx; cases hx; rcases hrunS with e | e <;> rw [e] at h <;> cases h
    · rw [hm, hks] at hx; cases hx; rw [hsst] at h; cases h) (fun u hu hm x hx => (after u hu hm x hx).2)
  have J2 := J.toJStage3A.of_ipcStepURSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN U2.1 U2.2.1
    Qr.1 hrt (J.toJStage3A.specZero_of_recvBufA htZ hkt U2.2.2) (fun _ _ => rfl) bxi sysl symL userOK j7 sr2 E2 ntfn
    (J.toJStage3A.reply_ipcA (WritesIn.mono w fun _ h => h) K) J.deadExt.reply K.ipcKeep (J.toJStage3A.tw_ipcA wI) sinv
    (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.toJStage3A.runVcpu_ipcA wI K E2 hMv) (J.toJStage3A.blkQ_ipcA K E2 wk after) sv
  have hcur : σ2.curThread = σ.curThread := by rw [K.frame]
  refine ⟨s2, σ2, hipc, hrecv, by rw [ct]; exact hmem, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 hcur, ?bo⟩
  refine J.body.step (σ' := σ2) sw2 (by rw [K.frame]) lmt2 hcur (by rw [K.frame]) (by rw [K.frame]) (fun _ _ _ _ _ h => K.rls _ h)
    (fun y' k hz => ?_) (fun _ z hz => ?_)
  · obtain ⟨y, hy, e1, e2⟩ := C2.sc y' k hz
    refine ⟨y, hy, e1, e2, Or.inl ?_⟩
    have o := K.obj σ.curSc
    rw [hy, hz] at o
    cases o with
    | same => rfl
    | sc _ _ _ g => exact g.th.resolve_right (fun c => by cases c.1)
  · rw [ct] at hz
    exact hxst z hz

set_option maxHeartbeats 1000000 in
/-- **`Recv` with a sender waiting, with or without a reply object** (module docstring). -/
theorem RecvPreA.recvSendA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rv : U64} {send grant grantReply blk canReply : Bool} {rc : capability.Cap}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
    (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
    (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk canReply σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (optRef rv) (specPtr sd :: q) σ).1) := by
  obtain ⟨hra, hrcA, -, -⟩ := RecvReplyPinA.data hrp hrv
  exact RecvPreA.recvFrontRpA J hcap hrp
    (RecvPreA.recvSendA_core hA hPl J hCs h1 hmb hmax htu hslot hcov hsc hra hrcA hrv hrcap hp hk hbn hsnd hng)

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvSendA` at a syscall entry.** -/
theorem JSyscallA.recvSendA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rv : U64} {send grant grantReply blk canReply : Bool} {rc : capability.Cap}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
    (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
    (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk canReply σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (optRef rv) (specPtr sd :: q) σ).1) :=
  RecvPreA.recvSendA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hrp hrv hrcap hp hk hbn hsnd hng

end

end

end Fl4ProofsA64.P3
