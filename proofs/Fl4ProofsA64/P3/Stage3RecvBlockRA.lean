/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **blocking `Recv` with a reply object, at the record**: `handle_recv` with
`blocking = true`, `can_reply = true` on an endpoint that is idle or holds waiting receivers, the REPLY register
naming a reply object linked to no thread. The receiver is inserted by priority into the endpoint's queue and the
reply is linked to it (`blkRecvRA`). P1's facts come from `receive_ipc.rpw`.

* **`JSyscallA.recvBlockRA`**: `HRecvPostA`.

[S] the endpoint's state (idle or `RecvEP`); `can_reply = true`; the REPLY register names a reply object `rr` linked to
no thread (`hcapR`, `hunl`); no bound notification, or one that is not active and whose SC is not the receiver's
(`BndOKA`); `numNodes = 1`.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockKeepRA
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

set_option maxHeartbeats 4000000 in
/-- **Blocking `Recv` with a reply object** (module docstring). -/
theorem RecvPreA.recvBlockRA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hunl : L.mem s (Endp.rTcbA rr) = 0#u64)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y true) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true true σ
      (fun σ' => ∃ y xr, σ.kheap σ.curThread = some (.tcb y) ∧ σ.kheap (specPtr rr) = some (.reply xr) ∧
        σ' = blkRecvRA σ σ.curThread (specPtr p) (specPtr rr) x xr y) := by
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
  have hr0 : rr ≠ 0#u64 := fun eq => (J.iplaced.e.rep rr hrr).2.1 (by rw [eq]; rfl)
  obtain ⟨xr, hkr, hxr⟩ := J.ep.reply rr hrr
  have hrt : specPtr rr ≠ specPtr t := kheap_ne hkr hkt (fun _ h1 h2 => by subst h1; cases h2)
  have hre : specPtr rr ≠ specPtr p := kheap_ne hkr hk (fun _ h1 h2 => by subst h1; cases h2)
  -- FL4 and spec: `wait_for_sender`
  have body := wait_for_sender_blockA (st := st) hO hF J.iplaced.e s σ J.ep hSR htZ hkt hRun hp hk hcb hsort rr
    (rep := some (specPtr rr)) (optRef_ne hr0) (fun _ => hrr)
  have narrow := wait_for_sender_block_narrowRA (st := st) hO hF J.iplaced.e s σ J.ep hSR htZ hkt hRun hp hk hQ hrr
  obtain ⟨s2, ew, ⟨σ2, hspec, E2, ⟨Q, Rl, sr2⟩, -⟩, w⟩ := exists_of_specA (WP.spec_and body narrow)
  rw [blkRecvR_specA hk hkt hkr htq hcb hmq] at hspec
  have eσ : σ2 = blkRecvRA σ (specPtr t) (specPtr p) (specPtr rr) x xr xt := by
    have h : ((), σ2) ∈ ({((), blkRecvRA σ (specPtr t) (specPtr p) (specPtr rr) x xr xt)} : Set (Unit × State Unit)) := by
      rw [(Prod.mk.inj hspec).1]; exact Set.mem_singleton _
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
  subst eσ
  generalize hσ' : blkRecvRA σ (specPtr t) (specPtr p) (specPtr rr) x xr xt = σ' at E2 sr2
  have B : RcvStepRA σ σ' (specPtr t) (specPtr p) (specPtr rr) x xr xt := hσ' ▸ blkRecvRA_step hte hrt hre
  -- FL4: `receive_ipc`, `handle_recv`
  have hdisp : rcvDispA st ar s a t p true rr ⦃ q => q = (s2, a) ⦄ := by
    have hwait : (do
        let s3 ← endpoint.wait_for_sender st s t p true rr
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
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true (.Reply rr rg) =
      ok (s2, a) := by
    have h : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true (.Reply rr rg) ⦃ q =>
        q = (s2, a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .replyCap (specPtr rr) (replyRightsA rg))
        (Or.inr ⟨rg, _, rfl, rfl, hrr⟩ : ReplyCapA Rp (.Reply rr rg) (.replyCap (specPtr rr) (replyRightsA rg)) rr)
        (fun _ _ => Or.inl hunl)) ?_
      rintro q rfl
      exact rcv_body_dispFlA J.ntfn J.ep htZ hkt hbnd hdisp
    obtain ⟨q, hq', e⟩ := spec_existsA h
    rw [hq', e]
  have hfl : syscall.handle_recv st ar s a true true = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    rw [tcb_reg_eqA, bind_ok, hcapR]
    simp only [bind_ok]
    exact hipc
  -- the spec: `handle_recv`
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have hxr0 : xr.replyTcb = none := by rw [hxr, hunl, optRef_zero]
  have hrecv : ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) true (.replyCap (specPtr rr) (replyRightsA rg)) σ).1 := by
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ true (Or.inr ⟨specPtr rr, _, xr, rfl, rfl, hkr, Or.inl hxr0⟩ :
        SpecReplyPlainA σ (specPtr t) (.replyCap (specPtr rr) (replyRightsA rg)) (some (specPtr rr))),
      bndOK_specA hkt hk J.ntfn hbnd (some (specPtr rr)), specDisp_waitA hcb,
      blkRecvR_specA hk hkt hkr htq hcb hmq, hσ']
    exact Set.mem_singleton _
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) true true σ).1 := by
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
    have replyReg : (L.mem s (regWA t layout.reg.REPLY)).bv = xt.tcbArch.tcbContext.userRegs replyRegister := by
      rw [← r.regs replyRegister, regIdxA_replyA]; rfl
    have replyRead : getCapReg (Z := Unit) replyRegister σ =
        ({(toBl (L.mem s (regWA t layout.reg.REPLY)).bv, σ)}, False) := by
      unfold getCapReg NonDet.liftM
      rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← replyReg]
      rfl
    have hcR : (lookupCap (Z := Unit) (specPtr t)
        (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)).run σ =
        ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
        (L.mem s (regWA t layout.reg.REPLY))) hcapR
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : ac = .replyCap (specPtr rr) (replyRightsA rg) :=
          (show absCapA (.Reply rr rg) = ac from hrel.2).symm
        exact he
    have hlr : (lookupReply (Z := Unit)).run σ = ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
      have gt : (NonDet.gets fun s : State Unit => s.curThread) σ = ({(specPtr t, σ)}, False) := by
        change ({(σ.curThread, σ)}, False) = _
        rw [ct]
      have hc2 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.REPLY)).bv))).run σ =
          ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := run_handleE_okA hcR
      unfold lookupReply
      rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA gt), run_bind_okA hc2]
      rw [if_pos (by rfl)]
      exact run_returnOkA _ _
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ'), ?_, rfl⟩
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    simp only [↓reduceIte]
    rw [run_bind_okA hlr]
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
      (.Endpoint p badge send true grant grantReply) true (.Reply rr rg) p I J.core0 J.ko Pz (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hH
      (fun k hk' => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun _ _ c => by cases c; exact ⟨J.utIpc.reply rr hrr, rslot, hrslot, rg, hrsc⟩)
      (J.tcbs ▸ J.runVcpu) hnvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ'
  -- the record
  have wI : WritesIn st s s2 (IpcFpA st Z E Rp Bf m σ s) := w.mono fun b h => by
    have hta := J.iplaced.e.tcb t htZ
    have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk' =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨t, htZ, Or.inl (twf_ofA k hv hk')⟩)))
    rcases h with (((c | c | c) | c | c | ⟨v, hv, c⟩) | c)
    · exact tw 3328 c (by unfold TWOffN; omega)
    · exact tw 3336 c (by unfold TWOffN; omega)
    · exact tw 3360 c (by unfold TWOffN; omega)
    · exact Or.inr c
    · exact Or.inl (Or.inl ⟨p, hp, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [htZ, hxsT v hv]
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨rr, hrr, by rw [c, Endp.rTcbA_val]⟩))
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have wI' : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI.mono fun _ => Or.inl
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K : SIKA σ.idleThread M (fun _ => False) false σ σ' := B.sika hkt hk hkr rfl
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
  have wk := J.toJStage3A.ntfnWait_rcvRA (s' := s2) htZ hp hrr hxsT hxsB w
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
    rcases B.cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, -, c⟩
    · cases c
    · cases c
    · cases c
    · exact ⟨y, c⟩
  have hrt' : ∀ r' ∈ Rp, DeadA st OS .reply s r' → ∀ y, σ'.kheap (specPtr r') = some (.reply y) →
      y.replyTcb = none := by
    intro r' hr' hd y hy
    by_cases hrr' : r' = rr
    · subst hrr'
      exact absurd (⟨rslot, hrslot, rg, hrsc⟩ : ∃ x ∈ OS, ∃ g, capA st s x = .Reply r' g) (fun ⟨x, hx, g, hg⟩ => hd x hx ⟨g, hg⟩)
    · have hne : specPtr r' ≠ specPtr rr := fun h => hrr' (specPtr_inj h)
      have hnt : specPtr r' ≠ specPtr t := fun h => by rw [h, B.atT] at hy; cases hy
      have hnp : specPtr r' ≠ specPtr p := fun h => by rw [h, B.atE] at hy; cases hy
      rw [B.far _ hnt hne hnp] at hy
      exact J.deadExt.replyTcb r' hr' hd y hy
  have J2 := J.toJStage3A.of_ipcStepURSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN
    (B.specSched hkt hk hkr) ssz (B.qblkR J.ipcSorted hkt hk hkr hq) hrt' (fun _ _ => by rw [B.machine])
    (fun _ _ => rfl) bxi sysl
    symL userOK j7 sr2 E2 ntfn (J.toJStage3A.reply_ipcA wI K) J.deadExt.reply K.ipcKeep (J.toJStage3A.tw_ipcA wI') sinv
    (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.toJStage3A.runVcpu_ipcA wI' K E2 hMv) (J.toJStage3A.blkQ_recvRA htZ hp B K E2 wk)
    (B.schedValid J.schedValid hkt hk hkr hsca)
  refine ⟨s2, a, σ', hfl, hmem, ⟨xt, xr, hkc, hkr, by rw [ct, hσ']⟩, A64RelS3.ofJ J2 ?bo,
    curW_keptA J.toJStage3A J2 B.curThread, ?bo⟩
  refine J.body.stepEq (σ' := σ') (K.swA J.body.sw (fun u hu h => J.swCur u hu h) (fun c => by cases c) (fun _ h _ => h.elim)) (by rw [B.frame]) (by rw [B.machine]) B.curThread (by rw [B.frame])
    (by rw [B.frame]) B.releaseQueue (fun y' k' hz => ?_) (fun h => ?_)
  · rcases B.cases hz with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, -, c⟩
    · cases c
    · cases c
    · cases c
    · exact ⟨y', c, rfl, rfl, rfl⟩
  · exact absurd ct.symm (B.cur h)

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvBlockRA` at a syscall entry.** -/
theorem JSyscallA.recvBlockRA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hunl : L.mem s (Endp.rTcbA rr) = 0#u64)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y true) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true true σ
      (fun σ' => ∃ y xr, σ.kheap σ.curThread = some (.tcb y) ∧ σ.kheap (specPtr rr) = some (.reply xr) ∧
        σ' = blkRecvRA σ σ.curThread (specPtr p) (specPtr rr) x xr y) :=
  RecvPreA.recvBlockRA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hunl hp hk hcb hbn

end

end

end Fl4ProofsA64.P3
