/-
P3 (aarch64, A64-P3 Stage 3, RecvPreA line): **`Recv` on an endpoint with an active bound notification, by a passive
caller**: `complete_signal`'s tail may donate the notification's SC to the caller (`complete_tail_frameA`); the record
by `JStage3A.of_recvDonA`. The twin of `waitActiveDonA`.

* **`completeTail_curKeepA`**: across the spec's complete tail the budget scalars and the current SC's object are kept,
  when the current SC is not the notification's.
* **`RecvPreA.recvBoundActiveDonA`** (any `blocking`, `can_reply = false`): the post-state is that of `specCompleteTail`.

Hypotheses beyond `recvBoundActiveA`'s: `hpas`, [S] `hne` (a scope selector: `ntfnSc = curSc` is reachable and belongs
to the scope table), `hdl` (`DonLocalA`), as `waitActiveDonA`; they replace `hown`.
[P] as `recvBoundActiveA`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvWaitDonA
import Fl4ProofsA64.P3.Stage3RecvBoundA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3

/-- **The complete tail keeps the scalars and the current SC's object** (module docstring). -/
theorem completeTail_curKeepA (t np : ObjRef) {σ σ' : State Unit} {y : Notification}
    (hkn : σ.kheap np = some (.notification y)) {y0 : SchedContext} {n0 : Nat}
    (hc : σ.kheap σ.curSc = some (.schedContext y0 n0)) (hne : ∀ q, y.ntfnSc = some q → q ≠ σ.curSc)
    (hr : ((), σ') ∈ (specCompleteTailA t np σ).1) : BScalA σ σ' ∧ σ'.kheap σ.curSc = σ.kheap σ.curSc := by
  unfold specCompleteTailA at hr
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have D := maybeDonateSc_keepScA t np σ.curSc hkn hne hc hu
  obtain ⟨o, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have e : u.2.curSc = σ.curSc := D.1.csc
  have refl : ((), σ') = ((), u.2) → BScalA σ σ' ∧ σ'.kheap σ.curSc = σ.kheap σ.curSc := fun h => by
    cases h; exact D
  unfold completeSpecBodyA at hr
  cases o with
  | none => exact refl hr
  | some p =>
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = u.2 := (getSchedContext_mem h1).1
    rw [e1] at hr
    unfold NonDet.when at hr
    split at hr
    · obtain ⟨q, -, hr⟩ := eqPres_mem (by unfold getNtfnObjRef getSkObjRef; eqpres) hr
      rw [nd_gets_bindSc] at hr
      split at hr
      · rename_i c
        have K := refillUnblockCheck_onlyA u.2 _ hr
        rw [← e]
        refine ⟨D.1.trans K.toBScalA, (K.other _ (Ne.symm c.2)).trans ?_⟩
        rw [e]; exact D.2
      · exact refl hr
    · exact refl hr

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The two ports of the complete tail are one program (as `specRecvTail_eqA`). -/
theorem specCompleteTail_eqA : specCompleteTail = specCompleteTailA := rfl

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`Recv` with an active bound notification, the caller passive** (module docstring). -/
theorem RecvPreA.recvBoundActiveDonA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {pe badge slot : U64} {send grant grantReply blk : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint pe badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint pe badge send true grant grantReply)
    (hpe : pe ∈ E) {xe : Endpoint} (hke : σ.kheap (specPtr pe) = some (.endpoint xe))
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {b0 : Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr p))
    (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
    (hne : x.ntfnSc ≠ some σ.curSc) (hdl : DonLocalA (st := st) Z.C s p) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        ((), σ') ∈ (specCompleteTail σ.curThread (specPtr p) (rsPreσA σ σ.curThread (specPtr p) y x b0)).1) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hP := J.iplaced
  have hx := J.ntfn.at_ntfn hp hk
  have hnbd := hbn xt hkc
  obtain ⟨hp0, hpw⟩ := optRef_some (r.bound.symm.trans hnbd)
  have hbound : L.mem s (tBoundA t) = p := specPtr_inj hpw
  have hpn0 : p ≠ 0#u64 := hbound ▸ hp0
  set v := L.mem s (nBadgeA p) with hv
  have hb0 : v.bv = b0 := by
    have := hx.obj; rw [hact] at this; exact this.2.2
  set s1 := L.wr s (Endp.regA t layout.reg.BADGE) v with hs1
  set s2 := rsPreA st s t p with hs2
  set σ1 := updK σ (specPtr t) (.tcb (setReg xt badge_register b0)) with hσ1
  set σ2 := rsPreσA σ (specPtr t) (specPtr p) xt x b0 with hσ2
  have hta := J.sr.core.tcbs t htZ
  have hbn' : badgeRegA t = Endp.regA t layout.reg.BADGE := by
    apply UScalar.eq_of_val_eq
    have := hta.fits
    have h0 : (layout.reg.BADGE).val = 0 := by simp [layout.reg.BADGE, layout.reg.X0]
    rw [badgeRegA_eq, Endp.regA_val (hP.e.tcb t htZ) (by rw [h0]; decide), h0, wa_valm,
      Nat.mod_eq_of_lt (by simp; omega)]
    simp
  obtain ⟨e1, e2, hR2, hW2, -⟩ := recv_active_prefix (st := st) hP.n J.ntfn htZ hp hk hact hkt
  -- the FL4 writes
  have hs2' : s2 = L.wr s1 (epTSA p) ((L.mem s1 (epTSA p) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) := by
    rw [hs2, rsPreA, hbn']
  have hset : obj.Ntfn.set_state st p s1 obj.NTFN_IDLE = ok s2 := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Ntfn.set_state.spec (st := st) s1 p obj.NTFN_IDLE)
    rw [hq, e, ← hs2']
  have hbv : (Endp.regA t layout.reg.BADGE).val = t.val + 256 := by
    have h0 : (layout.reg.BADGE).val = 0 := by simp [layout.reg.BADGE, layout.reg.X0]
    rw [Endp.regA_val (hP.e.tcb t htZ) (by rw [h0]; decide), h0]
  have hbal : Aligned (Endp.regA t layout.reg.BADGE) := by
    have e : Endp.regA t layout.reg.BADGE = wa t 256#u64 := by
      rw [← hbn', badgeRegA_eq]
    rw [e]; exact field_aligned hta (by simp) (by simp)
  have htsal : Aligned (epTSA p) := (foot_ts hP.n hp).1
  have htsv : p.val ≤ (epTSA p).val ∧ (epTSA p).val < p.val + 40 := by
    rw [epTSA_eq, nfield_val (hP.n.ntfn p hp) (by simp)]
    simp
  have w1 : WritesIn st s s1 (fun b => b = Endp.regA t layout.reg.BADGE) := writesIn_wr hbal
  have w2 : WritesIn st s1 s2 (fun b => b = epTSA p) := by
    rw [hs2']; exact writesIn_wr htsal
  have w : WritesIn st s s2 (fun b => b = Endp.regA t layout.reg.BADGE ∨ b = epTSA p) :=
    w1.trans w2
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have hH : H p = some .ntfn := J.utIpc.ntfn p hp
  -- the spec objects
  have tp : specPtr t ≠ specPtr p := fun e => by rw [e, hk] at hkt; cases hkt
  obtain ⟨y, k, hy⟩ := J.sinv.curSc
  have sct : σ.curSc ≠ specPtr t := fun e => by rw [e, hkt] at hy; cases hy
  have scp : σ.curSc ≠ specPtr p := fun e => by rw [e, hk] at hy; cases hy
  have hy2 : σ2.kheap σ.curSc = some (.schedContext y k) := by
    show Function.update (Function.update σ.kheap _ _) _ _ σ.curSc = _
    rw [Function.update_of_ne scp, Function.update_of_ne sct]; exact hy
  have ht2 : σ2.kheap (specPtr t) = some (.tcb (setReg xt badge_register b0)) := by
    show Function.update (Function.update σ.kheap _ _) _ _ (specPtr t) = _
    rw [Function.update_of_ne tp, Function.update_self]
  have hk2 : σ2.kheap (specPtr p) = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) x)) := by
    show Function.update (Function.update σ.kheap _ _) _ _ (specPtr p) = _
    rw [Function.update_self]
  -- the record at the badge write, and across the notification write
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  obtain ⟨Q, Rl, J1⟩ := J.toJStage3A.of_badgeSwA hA hPl rfl hc hmb hmax htu J.body.sw J.noSelf htZ hkt v
  rw [hb0, ← hs1] at J1
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    show Function.update σ.kheap _ _ (specPtr p) = _
    rw [Function.update_of_ne (Ne.symm tp)]; exact hk
  have rv : RunVcpuInv st Z.T s2 := fun u hu hne => by
    have keep : ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → L.mem s2 (wa u O) = L.mem s1 (wa u O) := fun O h1 h2 => by
      have hua := J.sr.core.tcbs u hu
      have := hua.fits
      refine w2.mem_eq (field_aligned hua h1 h2) fun c => ?_
      have e := congrArg (fun w : U64 => w.val) c
      have ev : (wa u O).val = u.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have := hP.n.disj p hp u hu
      simp only [ev] at e
      omega
    have e1' : L.mem s2 (runVcpuA u) = L.mem s1 (runVcpuA u) := keep _ (by simp) (by simp)
    have e2' : L.mem s2 (stA u) = L.mem s1 (stA u) := by rw [stA_eq]; exact keep _ (by simp) (by simp)
    rw [e2']
    exact J1.runVcpu u hu (e1' ▸ hne)
  have R' : NtfnStateRel N Z.T (L.mem s2) σ2 := by
    rw [hs2', hs1, ← hbn']; exact hR2
  have wp : WritesIn st s1 s2 (NObjW p) :=
    w2.mono fun b c => by subst c; exact ⟨htsv.1, by have := htsv.2; unfold NObjW at *; omega⟩
  obtain ⟨⟨Q1, Rl1, sr2u⟩, -, -, -, ep2, -, -, -, sinv2, sidle2, -, sv2⟩ :=
    J1.ntfnObj_factsA hc hmb hmax htu hp hk1 (fun q c => by rw [hact] at c; cases c)
      (x' := ntfnObjUpdate (fun _ => .idleNtfn) x) rfl rfl rfl wp R'
  -- FL4's tail
  have sr2 : SchedSRA st { { Z with Q := Q, R := Rl } with Q := Q1, R := Rl1 } m κ s2 σ2 := sr2u
  have c2 : σ2.curThread = specPtr t := ct
  have hcw : L.curW s2 = t := specPtr_inj (sr2.sch.curThread.symm.trans c2)
  have hon : L.mem s2 (affA t) = L.cpu s2 := by
    have := sr2.curOn; rwa [hcw] at this
  have hrun2 : ∀ z, σ2.kheap (specPtr t) = some (.tcb z) → runnable z.tcbState = true := fun z hz => by
    cases KernelObject.tcb.inj (Option.some.inj (ht2.symm.trans hz))
    rw [setReg_state]
    rcases J.state hkt with e | e <;> rw [e] <;> rfl
  have vS : (nScSc p).val = p.val + 32 := by
    show (Notif.nScA p).val = _
    rw [nScA_eq, nfield_val (hP.n.ntfn p hp) (by simp)]; simp
  have hnw : L.mem s2 (nScSc p) = L.mem s (nScSc p) := by
    refine w.mem_eq (foot_sc hP.n hp).1 fun c => ?_
    rcases c with c | c
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, hbv] at e
      have := hP.n.disj p hp t htZ
      omega
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, epTSA_eq, nfield_val (hP.n.ntfn p hp) (K := 8#u64) (by simp)] at e
      simp at e
  have T := complete_tail_frameA (st := st) (ar := ar) sr2 a (hmb a) (t := t) (n := p) htZ hon
    (notifScWord hp R' sr2.inv hc) (fun u hu z hz => (ep2.at_tcb hu hz).st)
    (fun d pr => by rw [← ct]; exact J.noQ d pr) (by rw [← ct]; exact J.notRel) hrun2
    (J.sr.donLocalKeepA sr2 rfl hnw hdl) (by unfold Aligned; rw [vS]; have := (hP.n.ntfn p hp).align; omega)
      (fun h => by
        have e := sr2.scp.th_out h (J.ipcPlace.notification p hp)
        change (nScSc p).val < p.val ∨ p.val + 64 ≤ (nScSc p).val at e
        omega)
      (fun u hu => by have := hP.n.disj p hp u hu; omega)
      (by
        have hN := J.ipcPlace.notification p hp
        have e := sr2.place.ks p (.other 64) hN (fun h => by cases sr2.place.irqK hN h)
        change p.val + 64 ≤ (L.ksb s2).val ∨ (L.ksb s2).val + ksSizeA ≤ p.val at e
        omega)
  obtain ⟨⟨s3, a3⟩, hq3, ha3, σ3, R3, htail, sr3, F3⟩ := spec_existsA T
  dsimp only at ha3 sr3 F3
  subst a3
  have ht0 : t ≠ 0#u64 := fun e => (hP.n.tcb t htZ).ne0 (by rw [e]; rfl)
  have hcs : notification.complete_signal st ar s a p t = ok (s3, a) := by
    have h : notification.complete_signal st ar s a p t = rustCompleteTailA st ar s2 a t p := by
      have hsa : stOf (L.mem s) p = obj.NTFN_ACTIVE := stOf_active hx.obj hact
      unfold notification.complete_signal
      obtain ⟨bn, en, hbn0⟩ := spec_existsA (obj.Tcb.is_null.spec t)
      rw [en, bind_ok, hbn0]
      simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨st0, e0, hst0⟩ := spec_existsA (obj.Ntfn.state.spec (st := st) s p)
      rw [epState_eq, hsa] at hst0
      rw [e0, bind_ok, hst0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b, eb, hb⟩ := spec_existsA (obj.Ntfn.badge.spec (st := st) s p)
      obtain ⟨q, eq1, hq1⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s t layout.reg.BADGE b)
      rw [eb, bind_ok, eq1, bind_ok, hq1, hb, ← hv, ← hs1, hset, bind_ok]
      rfl
    rw [h, hq3]
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint pe badge send true grant grantReply) blk .Null =
      ok (s3, a) := by
    have h : endpoint.receive_ipc st ar s a t (.Endpoint pe badge send true grant grantReply) blk .Null ⦃ q =>
        q = (s3, a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .nullCap)
        (Or.inl ⟨rfl, rfl, rfl⟩ : ReplyCapA Rp .Null .nullCap 0#u64) (fun _ h => by cases h)) ?_
      rintro q rfl
      refine rcv_body_actA hpn0 hbound (stOf_active hx.obj hact) ?_
      rw [hcs]; exact (WP.spec_ok _).2 rfl
    obtain ⟨q, hq, e⟩ := spec_existsA h
    rw [hq, e]
  have hfl : syscall.handle_recv st ar s a blk false = ok (s3, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact hipc
  -- the spec
  have hm3 : ((), σ3) ∈ (specCompleteTailA (specPtr t) (specPtr p) σ2).1 := by
    rw [htail]
    exact Set.mem_singleton _
  have hcomp : completeSignal (Z := Unit) (specPtr p) (specPtr t) σ = ({((), σ3)}, False) := by
    unfold completeSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hact]
    rw [nd_bind_one e1, nd_bind_one e2]
    exact htail
  have hrecv : ((), σ3) ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint pe badge send true grant grantReply)) blk .nullCap σ).1 := by
    rw [show absCapA (.Endpoint pe badge send true grant grantReply) =
      .endpointCap (specPtr pe) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ blk (Or.inl ⟨rfl, rfl⟩ : SpecReplyPlainA σ (specPtr t) .nullCap none),
      specBody_actA hkt hke blk none hnbd hk hact, hcomp]
    exact Set.mem_singleton _
  have hmem : ((), σ3) ∈ (handleRecv (Z := Unit) blk false σ).1 := by
    have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [← r.regs cap_register, regIdxA_capA]; rfl
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 : (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
        ({(.ok (absCapA (.Endpoint pe badge send true grant grantReply)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ J.j.1.st J.j.1.cv t hthT _) hcap
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : absCapA (.Endpoint pe badge send true grant grantReply) = ac := hrel.2
        exact he
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Endpoint pe badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ3), ?_, rfl⟩
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_okA (run_returnOkA _ _)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ3), hrecv, rfl⟩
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
  have hHe : H pe = some .ep := J.utIpc.ep pe hpe
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s3 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_ipc.rpw (st := st) (ar := ar) hA a t
      (.Endpoint pe badge send true grant grantReply) blk .Null pe I J.core0 J.ko Pz
      (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hHe
      (fun k hk' => by
        rw [hHe] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun _ _ c => by cases c)
      (J.tcbs ▸ J.runVcpu) J.nvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ3
  -- the spec invariants and the record at the end
  have eT : donTailA (specPtr t) (specPtr p) (fun o => completeSpecBodyA o (specPtr p)) =
      specCompleteTailA (specPtr t) (specPtr p) := rfl
  have hm3' : ((), σ3) ∈ (donTailA (specPtr t) (specPtr p)
      (fun o => completeSpecBodyA o (specPtr p)) σ2).1 := by rw [eT]; exact hm3
  have hnt : specPtr t ≠ σ.idleThread := J.notIdle
  have hnr2 : specPtr t ∉ σ2.releaseQueue := by rw [← ct]; exact J.notRel
  have sact2 : SActA σ2 := by
    refine ⟨fun u e => ⟨fun h => J.noSelf (h ▸ e), fun h => ?_⟩,
      ⟨_, by rw [show σ2.curThread = specPtr t from c2]; exact ht2, ?_⟩⟩
    · have e' : σ.schedulerAction = .switchThread u := e
      obtain ⟨-, -, x0, e0, hr0⟩ := schedulable_actA (J.body.sw u e')
      obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
      rw [show u = σ.idleThread from h, hz] at e0
      cases e0
      rw [hs] at hr0
      cases hr0
    · rcases J.state hkt with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  have hkT : ∀ o, PresR RefK (completeSpecBodyA o (specPtr p)) := fun o => completeSpecBodyA_refK o _
  have hkP : ∀ o, TPres (completeSpecBodyA o (specPtr p)) := fun o => by
    unfold completeSpecBodyA getNtfnObjRef getSkObjRef
    cases o <;> simp only [NonDet.maybeM] <;> tpres
  have L2 : LoopInvA σ2 m n := ⟨sinv2, sidle2, sact2⟩
  have hnt2 : specPtr t ≠ σ2.idleThread := hnt
  have hn2 : ∀ sc, x.ntfnSc = some sc → sc ≠ idleScPtr := fun sc h e => by subst e; exact J.sr.inv.ntfnIdle (specPtr p) x hk h
  have hs2 : x.ntfnSc = some σ2.curSc → ∀ y k, σ2.kheap σ2.curSc = some (.schedContext y k) → scActive y = true → refillSufficient 0 (refillHd y) = true := fun h => absurd h hne
  have hL : LoopInvA σ3 m n := donTail_loopA (σ := σ2) (specPtr t) (specPtr p) hkT L2 hnt2 hk2 hn2 hnr2 hs2 hm3'
  have rq2 : RqDomPrio σ2 := fun f d pr z hz hm => by
    have h0 := J.toJStage3A.rqDomPrio
    change Function.update (Function.update σ.kheap (specPtr t) _) (specPtr p) _ f = _ at hz
    by_cases e1 : f = specPtr p
    · rw [e1, Function.update_self] at hz; cases hz
    rw [Function.update_of_ne e1] at hz
    by_cases e2 : f = specPtr t
    · rw [e2, Function.update_self] at hz
      cases hz
      exact h0 f d pr xt (by rw [e2]; exact hkt) hm
    · rw [Function.update_of_ne e2] at hz
      exact h0 f d pr z hz hm
  have hts : BlockedTsA xt.tcbState = false := by
    rcases J.state hkt with e | e <;> rw [e] <;> rfl
  have F2 : FIA σ2 := SchedValidA.toFIA sv2
  have hst2 : StIs (specPtr t) xt.tcbState σ2 :=
    fun z hz => by cases KernelObject.tcb.inj (Option.some.inj (ht2.symm.trans hz)); rfl
  have fia : FIA σ3 := donTail_fiaA (σ := σ2) (σ' := σ3) (specPtr t) (specPtr p) hkP F2 rq2 hts hst2 hm3'
  have sv3 : SchedValidA σ3 := SchedValidB.toA fia.1 fia.2
  have SF : SchedFrameA σ2 σ3 := by
    have P : PresR SchedFrameA (specCompleteTailA (specPtr t) (specPtr p)) := by
      unfold specCompleteTailA; spres
    exact P σ2 _ hm3
  have Qk : QKeepA σ2 σ3 := by
    have P : PresR QKeepA (specCompleteTailA (specPtr t) (specPtr p)) := by
      unfold specCompleteTailA; qpres
    exact P σ2 _ hm3
  have Wk : WkKeepA σ2 σ3 := by
    have P : PresR WkKeepA (specCompleteTailA (specPtr t) (specPtr p)) := by
      unfold specCompleteTailA; wkpres
    exact P σ2 _ hm3
  have J3 := J1.of_recvDonA hc hmb hmax htu hp hk1 (fun q c => by rw [hact] at c; cases c)
    (x' := ntfnObjUpdate (fun _ => .idleNtfn) x) rfl rfl rfl wp R' F3 sr3 SF Qk Wk hL sv3 rv bxi sysl symL
    userOK j7
  -- the body end
  have hpas2 := J.passive_noResumeA hpas
  have B2 : BodyOKA σ2 m := by
    refine J.body.stepEq (σ' := σ2) ((J.swBadgeA hkt b0).updOther (p := specPtr p)
        (by rw [updK_kheap, Function.update_of_ne (Ne.symm tp)]; exact hk) (fun _ c => by cases c)
        (fun _ _ c => by cases c)) rfl rfl rfl rfl rfl rfl (fun y' k' hz => ?_) (fun h => absurd h hpas2)
    rw [hy2] at hz
    cases hz
    exact ⟨y, hy, rfl, rfl, rfl⟩
  have swn : SwN (specPtr t) σ2 := fun u e => by
    refine ⟨B2.sw u e, fun h => J.noSelf ?_⟩
    rw [ct, ← h]; exact e
  have keep := completeTail_curKeepA (specPtr t) (specPtr p) hk2 (y0 := y) (n0 := k) hy2
    (fun q h e => hne (h.trans (congrArg some e))) hm3
  have hown : ∀ y0 k0, σ.kheap σ.curSc = some (.schedContext y0 k0) → ∀ o, y0.scTcb = some o → o ≠ specPtr t := by
    intro y0 k0 h0 o ho e
    have hcs : σ.curSc = scRenA m (L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) := by
      rw [← J.sr.sch.csc, J.sr.sch.core]; exact J.sr.sch.curScOfW _ J.sr.sch.cpuCs
    obtain ⟨z, hz, hzs⟩ := J.toJStage3A.scBoundA J.sr.cscC (y := y0) (k := k0) (o := o) (by rw [← hcs]; exact h0) ho
    rw [hpas z (by rw [ct, ← e]; exact hz)] at hzs
    cases hzs
  have B3 : BodyOKA σ3 m := by
    refine B2.step (σ' := σ3) (donTail_swA (specPtr t) (specPtr p) hkP swn hm3') keep.1.time
      (by rw [keep.1.ms]) keep.1.ct keep.1.csc keep.1.used (fun y0 k0 h0 o ho hm => ?_) (fun y' k' hz => ?_)
      (fun h => absurd (keep.1.act h) hpas2) (fun h => absurd (keep.1.act h) hpas2)
    · have h0' : σ.kheap σ.curSc = some (.schedContext y0 k0) := by
        rw [show σ2.curSc = σ.curSc from rfl, hy2] at h0
        rw [hy]; exact h0
      by_contra c
      exact donTail_notRelA (c := o) (t := specPtr t) (Ne.symm (hown y0 k0 h0' o ho)) (specPtr p) hkP c hm3' hm
    · have k2 : σ3.kheap σ.curSc = σ2.kheap σ.curSc := keep.2
      rw [show σ2.curSc = σ.curSc from rfl] at hz ⊢
      rw [k2] at hz
      exact ⟨y', hz, rfl, rfl, Or.inl rfl⟩
  have hOut : ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
      ((), σ3) ∈ (specCompleteTail σ.curThread (specPtr p) (rsPreσA σ σ.curThread (specPtr p) y x b0)).1 := by
    have e : rsPreσA σ σ.curThread (specPtr p) xt x b0 = σ2 := by rw [ct]
    refine ⟨xt, hkc, ?_⟩
    rw [e, ct, specCompleteTail_eqA]
    exact hm3
  have hRel := A64RelS3.ofJ J3 B3
  have hcw := curW_keptA J.toJStage3A J3 keep.1.ct
  exact ⟨s3, a, σ3, hfl, hmem, hOut, hRel, hcw, B3⟩

end

end

end Fl4ProofsA64.P3
