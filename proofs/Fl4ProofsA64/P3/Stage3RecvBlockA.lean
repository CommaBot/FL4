/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **blocking `Recv` without a reply object, at the record**: `handle_recv` with
`blocking = true`, `can_reply = false` on an endpoint that is idle or holds waiting receivers. The receiver is
inserted by priority into the endpoint's queue (`blkRecvA`). P1's facts come from `receive_ipc.rpw`.

* `JStage3A.ntfnWait_rcvA`, `JStage3A.blkQ_recvA`: the notification waiters and `BlkQueuedA` across it.
* **`JSyscallA.recvBlockA`**: `HRecvPostA`.

Every spec datum is pinned by the lookup equation, the invoked slot's cap and the spec heap at the entry state.

[S] the endpoint's state (idle or `RecvEP`); `can_reply = false`; no bound notification, or one that is not active and
whose SC is not the receiver's (`BndOKA`: `maybe_return_sc` is a no-op); `numNodes = 1`.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3SendBlkA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3RecvBlkSpecA
import Fl4ProofsA64.P3.Stage3RecvBlockKeepA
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
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- The write set of a blocking receive without a reply object (`wait_for_sender_block_narrowA`). -/
def BlkRecvFpA (Wr : State Unit → S → U64 → Prop) (σ : State Unit) (s : S) (t e : U64) (xs : List U64) (b : U64) :
    Prop :=
  (b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 3360) ∨ Wr σ s b ∨ EW e b ∨ ∃ w ∈ t :: xs, TL w b

/-- **`NtfnWaitKeepMA`** across the blocking receive's write set. -/
theorem JStage3A.ntfnWait_rcvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E) {xs : List U64} (hxs : ∀ y ∈ xs, y ∈ Z.T)
    (hB : ∀ y ∈ xs, L.mem s (Notif.tBlockA y) = e)
    (w : WritesIn st s s' (BlkRecvFpA (fun σ s => MWrA (st := st) Z m σ s) σ s t e xs)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have hyx : y ∉ xs := fun h => by
    have := hP.ne _ hN e he
    rw [hB y h] at this
    omega
  have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
    have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hfy := hya.fits
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq hal ?_
    rintro (c | c | c | ⟨v, hv, c⟩)
    · have := apart t ht hyt.symm
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · have := hP.e.et e he y hy; unfold Endp.EW at c; omega
    · have hvT : v ∈ Z.T := by
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [ht, hxs v hv]
      have hvy : v ≠ y := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hyt.symm
        · exact fun h => hyx (h ▸ hv)
      have := apart v hvT hvy
      have := (hP.e.tcb v hvT).fits
      unfold TL at c
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

/-- **`BlkQueuedA`** across the blocking receive: the receiver is queued on the endpoint it blocks on. -/
theorem JStage3A.blkQ_recvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E) {x : Endpoint} {xt : Tcb} {σb : State Unit}
    (B : RcvStepA σb σ' (specPtr t) (specPtr e) x xt) {i : ObjRef} {Nq : ObjRef → Prop} {don : Bool}
    (K : SIKA i (fun o => o = specPtr t) Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s')) :
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have kept : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → specPtr u ≠ specPtr t →
      ∃ z, σ.kheap (specPtr u) = some (.tcb z) ∧ z.tcbState = y.tcbState := fun u _ y hy hM => by
    obtain ⟨z, hz, g⟩ := K.tcbB hy
    exact ⟨z, hz, (g.st.resolve_right fun c => hM c.1).symm⟩
  refine ⟨fun u hu y hy p hb => ?_, fun u hu y hy p hp => ?_⟩
  · by_cases hM : specPtr u = specPtr t
    · have eu : u = t := specPtr_inj hM
      subst eu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hy] at hy1; cases hy1
      have hb' := r'.blk p hb
      rw [B.atT] at hy; cases hy
      simp only [rcvTcbA, epBlocked, Option.some.injEq] at hb
      subst hb
      have eq : L.mem s' (Notif.tBlockA u) = e := specPtr_inj hb'
      exact ⟨by rw [eq]; exact he, _, B.atE, mem_specInsA.2 (Or.inl rfl)⟩
    · obtain ⟨z, hz, es⟩ := kept u hu y hy hM
      obtain ⟨hE, q, hq, hm⟩ := J.blkQ.ep u hu z hz p (es ▸ hb)
      obtain ⟨q', hq', hmem⟩ := K.epF hq
      obtain ⟨x1, hx1, r⟩ := J.ep.tcb u hu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hz] at hx1; cases hx1
      rw [hy] at hy1; cases hy1
      have eq : L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) :=
        specPtr_inj ((r'.blk p hb).trans (r.blk p (es ▸ hb)).symm)
      exact ⟨by rw [eq]; exact hE, q', hq', hmem _ hm hM⟩
  · have hM : specPtr u ≠ specPtr t := fun c => by
      rw [c, B.atT] at hy
      cases hy
      cases hp
    obtain ⟨z, hz, es⟩ := kept u hu y hy hM
    obtain ⟨hN, z', q, hq, ho, hm⟩ := J.blkQ.ntfn u hu z hz p (es.trans hp)
    exact ⟨by rw [(wk u hu hM hN).1]; exact hN, z', q, K.ntfnF hq, ho, hm⟩

set_option maxHeartbeats 4000000 in
/-- **Blocking `Recv` without a reply object** (module docstring). -/
theorem RecvPreA.recvBlockA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y true) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = blkRecvA σ σ.curThread (specPtr p) x y) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hbnd := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hr : runnable xt.tcbState = true := by rcases hrunS with e | e <;> rw [e] <;> rfl
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have hRun : SndRunA σ (specPtr t) xt := J.sndRun hkt
  have hsca : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc := fun sc hs => J.scAct xt sc hkc hs
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩
  have hx := J.ep.at_ep hp hk
  have hsort := prioSorted_of_specA J.iplaced.e.tcb J.ep hx (J.ipcSorted.1 (specPtr p) ⟨p, hp, rfl⟩ x hk)
  obtain ⟨xs, hQ, hxs, hbq⟩ := hx.queue
  have hxsT : ∀ y ∈ xs, y ∈ Z.T := fun y hy => hQ.mem y hy
  have hxsB : ∀ y ∈ xs, L.mem s (Notif.tBlockA y) = p := fun y hy => (hbq y hy).1
  have hq : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y) := by
    intro a ha
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := J.ep.tcb u (hxsT u hu)
    exact ⟨y, hy⟩
  have hmq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y := fun y hy => by
    obtain ⟨z, hz⟩ := hq y hy
    refine ⟨z, hz, ?_⟩
    simp [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, hz]
  have htq : specPtr t ∉ x.epQueue := not_queued_codeA J.ep htZ hkt (runnable_codeA hr) p hp x hk
  have hte : specPtr t ≠ specPtr p := fun h => by rw [h, hk] at hkt; cases hkt
  -- FL4 and spec: `wait_for_sender`
  have body := wait_for_sender_blockA (st := st) hO hF J.iplaced.e s σ J.ep hSR htZ hkt hRun hp hk hcb hsort 0#u64
    (rep := optRef 0#u64) rfl (fun h => absurd optRef_zero h)
  have narrow := wait_for_sender_block_narrowA (st := st) hO hF J.iplaced.e s σ J.ep hSR htZ hkt hRun hp hk hQ
  obtain ⟨s2, ew, ⟨σ2, hspec, E2, ⟨Q, Rl, sr2⟩, -⟩, w⟩ := exists_of_specA (WP.spec_and body narrow)
  rw [optRef_zero, blkRecv_specA hk hkt htq hcb hmq] at hspec
  have eσ : σ2 = blkRecvA σ (specPtr t) (specPtr p) x xt := by
    have h : ((), σ2) ∈ ({((), blkRecvA σ (specPtr t) (specPtr p) x xt)} : Set (Unit × State Unit)) := by
      rw [(Prod.mk.inj hspec).1]; exact Set.mem_singleton _
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
  subst eσ
  generalize hσ' : blkRecvA σ (specPtr t) (specPtr p) x xt = σ' at E2 sr2
  have B : RcvStepA σ σ' (specPtr t) (specPtr p) x xt := hσ' ▸ blkRecvA_step hte
  -- FL4: `receive_ipc`, `handle_recv`
  have hdisp : rcvDispA st ar s a t p true 0#u64 ⦃ q => q = (s2, a) ⦄ := by
    have hwait : (do
        let s3 ← endpoint.wait_for_sender st s t p true 0#u64
        ok (s3, a)) ⦃ q => q = (s2, a) ⦄ := by
      rw [ew, bind_ok]
      exact (WP.spec_ok _).2 rfl
    unfold rcvDispA
    step with obj.Ep.state.spec as ⟨st0, hst0⟩
    rw [epState_eq] at hst0
    cases x with
    | idleEP =>
      rw [hx.1] at hst0
      subst hst0
      rw [if_pos ep_state_vals.1.symm]
      exact hwait
    | recvEP q =>
      rw [hx.1] at hst0
      subst hst0
      rw [if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.2.symm]
      exact hwait
    | sendEP q => simp [CanBlockA] at hcb
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true .Null =
      ok (s2, a) := by
    have h : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true .Null ⦃ q =>
        q = (s2, a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .nullCap)
        (Or.inl ⟨rfl, rfl, rfl⟩ : ReplyCapA Rp .Null .nullCap 0#u64) (fun _ h => by cases h)) ?_
      rintro q rfl
      exact rcv_body_dispFlA J.ntfn J.ep htZ hkt hbnd hdisp
    obtain ⟨q, hq', e⟩ := spec_existsA h
    rw [hq', e]
  have hfl : syscall.handle_recv st ar s a true false = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact hipc
  -- the spec: `handle_recv`
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have hrecv : ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) true .nullCap σ).1 := by
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ true (Or.inl ⟨rfl, rfl⟩ : SpecReplyPlainA σ (specPtr t) .nullCap none),
      bndOK_specA hkt hk J.ntfn hbnd none, specDisp_waitA hcb, blkRecv_specA hk hkt htq hcb hmq, hσ']
    exact Set.mem_singleton _
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) true false σ).1 := by
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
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
    refine ⟨(.ok (), σ'), ?_, rfl⟩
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
    exact mem_bindA.2 ⟨((), σ'), hrecv, rfl⟩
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
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_ipc.rpw (st := st) (ar := ar) hA a t
      (.Endpoint p badge send true grant grantReply) true .Null p I J.core0 J.ko Pz (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hH
      (fun k hk' => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun _ _ c => by cases c)
      (J.tcbs ▸ J.runVcpu) hnvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ'
  -- the record
  have wI : WritesIn st s s2 (IpcFpA st Z E Rp Bf m σ s) := w.mono fun b h => by
    have hta := J.iplaced.e.tcb t htZ
    have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk' =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨t, htZ, Or.inl (twf_ofA k hv hk')⟩)))
    rcases h with (c | c | c) | c | c | ⟨v, hv, c⟩
    · exact tw 3328 c (by unfold TWOffN; omega)
    · exact tw 3336 c (by unfold TWOffN; omega)
    · exact tw 3360 c (by unfold TWOffN; omega)
    · exact Or.inr c
    · exact Or.inl (Or.inl ⟨p, hp, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [htZ, hxsT v hv]
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have wI' : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI.mono fun _ => Or.inl
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K : SIKA σ.idleThread M (fun _ => False) false σ σ' := B.sika hkt hk rfl
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have sinv : SInvXA σ' m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => J.swCur u hu h) notM (fun h => hRun.2.2.2 h.symm) ?_ (fun _ h => h.elim) (fun _ h => h.elim)
      (fun y hy => by rw [show y = specPtr t from hy]; exact hRun.2.1.2) (J.sidle.rdyA J.sinv)
      (K.mfA J.sinv fun q hq x hx => by
        rw [show q = specPtr t from hq, hkt] at hx; cases hx
        exact fun hf => by have h0 := FaultStA.notRun hf; rw [hRun.1] at h0; cases h0)
    intro y hy dm pr
    rw [show y = specPtr t from hy]
    exact hRun.2.1.1 dm pr
  have wk := J.toJStage3A.ntfnWait_rcvA (s' := s2) htZ hp hxsT hxsB w
  have ntfn := J.toJStage3A.ntfn_ipcMA wI' K E2 wk (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at h <;> cases h) (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, B.atT] at hy
    cases hy
    cases h)
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := fun u _ hu => by
    rw [specPtr_inj (show specPtr u = specPtr t from hu)]; exact hnvm
  have ssz : SSzA σ σ' := fun q y k h => by
    rcases B.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
    · cases c
    · cases c
    · exact ⟨y, c⟩
  have J2 := J.toJStage3A.of_ipcStepUSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN
    (B.specSched hkt hk) ssz (B.qblk J.ipcSorted hkt hk hq) (fun _ _ => by rw [B.machine]) (fun _ _ => rfl) bxi sysl
    symL userOK j7 sr2 E2 ntfn (J.toJStage3A.reply_ipcA wI K) J.deadExt.reply K.ipcKeep (J.toJStage3A.tw_ipcA wI') sinv
    (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.toJStage3A.runVcpu_ipcA wI' K E2 hMv) (J.toJStage3A.blkQ_recvA htZ hp B K E2 wk)
    (B.schedValid J.schedValid hkt hk hsca)
  refine ⟨s2, a, σ', hfl, hmem, ⟨xt, hkc, by rw [ct, hσ']⟩, A64RelS3.ofJ J2 ?bo,
    curW_keptA J.toJStage3A J2 B.curThread, ?bo⟩
  refine J.body.stepEq (σ' := σ') (K.swA J.body.sw (fun u hu h => J.swCur u hu h) (fun c => by cases c) (fun _ h _ => h.elim)) (by rw [B.frame]) (by rw [B.machine]) B.curThread (by rw [B.frame])
    (by rw [B.frame]) B.releaseQueue (fun y' k' hz => ?_) (fun h => ?_)
  · rcases B.cases hz with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, c⟩
    · cases c
    · cases c
    · exact ⟨y', c, rfl, rfl, rfl⟩
  · exact absurd ct.symm (B.cur h)

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvBlockA` at a syscall entry.** -/
theorem JSyscallA.recvBlockA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y true) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = blkRecvA σ σ.curThread (specPtr p) x y) :=
  RecvPreA.recvBlockA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hcb hbn

end

end

end Fl4ProofsA64.P3
