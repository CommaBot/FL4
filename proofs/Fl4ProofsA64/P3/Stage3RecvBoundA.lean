/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`Recv` on an endpoint when the receiver's bound notification is active**, at
the record: `handle_recv` with `can_reply = false` on an Endpoint cap, where `receive_ipc` completes the signal of the
bound notification (`complete_signal`) and never looks at the endpoint. The caller gets the badge and the
notification becomes idle. The caller already has an SC, which is the current SC, so FL4's donation and sporadic
unblock check do nothing, and neither does the spec's tail (the twin of `waitActiveA`).

* `completeTail_curScA`: the spec's tail of `complete_signal` does nothing for a thread whose SC is the current SC.
* `completeBodyA_curScA`: FL4's body after the donation does nothing for such a thread.
* **`JSyscallA.recvBoundActiveA`** (any `blocking`): `HRecvPostA`.

[S] the Endpoint cap is a receive cap, the thread's bound notification is active (`hbn`, `hact`), `can_reply = false`.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvActiveA
import Fl4ProofsA64.P3.EpRecvBndA
import Fl4ProofsA64.P3.ScRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec's tail of `complete_signal` does nothing for a thread whose SC is the current SC. -/
theorem completeTail_curScA {τ : State Unit} {t p : ObjRef} {x : Tcb} {z : Notification}
    (hk : τ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = some τ.curSc)
    {y : SchedContext} {k : Nat} (hy : τ.kheap τ.curSc = some (.schedContext y k))
    (hz : τ.kheap p = some (.notification z)) :
    specCompleteTailA t p τ = ({((), τ)}, False) := by
  unfold specCompleteTailA maybeDonateSc
  have g := getTcbObjRef_eq (Z := Unit) Tcb.tcbSchedContext hk
  rw [hsc] at g
  have d : (do
      let scOpt ← getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t
      NonDet.when (scOpt = none) <|
        NonDet.bind (getNtfnObjRef Notification.ntfnSc p) <| NonDet.maybeM fun scPtr => do
          let scTcb ← getScObjRef SchedContext.scTcb scPtr
          NonDet.when (scTcb = none) do
            schedContextDonate scPtr t
            schedContextResume scPtr) τ = ({((), τ)}, False) := by
    rw [nd_bind_one g]
    show NonDet.when _ _ τ = _
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl
  have hif : ifCondRefillUnblockCheck (Z := Unit) (some τ.curSc) (some false) (some false) τ =
      ({((), τ)}, False) := by
    unfold ifCondRefillUnblockCheck NonDet.maybeM
    dsimp only
    rw [nd_bind_one (Endp.getSchedContext_eqA hy), nd_gets_bindSc, nd_pure_bind']
    unfold NonDet.when
    split
    · rename_i h
      exact absurd rfl (h.2 rfl)
    · rfl
  rw [nd_bind_one d, nd_bind_one g,
    complete_spec_eqA hz (some τ.curSc) (fun q e => ⟨y, k, by cases e; exact hy⟩)]
  split_ifs
  · exact hif
  · rfl

/-- The spec's complete tail does nothing for a passive thread on a notification without an SC. -/
theorem completeTail_nullA {τ : State Unit} {t p : ObjRef} {x : Tcb} {z : Notification}
    (hk : τ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = none)
    (hz : τ.kheap p = some (.notification z)) (hzn : z.ntfnSc = none) :
    specCompleteTailA t p τ = ({((), τ)}, False) := by
  unfold specCompleteTailA
  have g := getTcbObjRef_eq (Z := Unit) Tcb.tcbSchedContext hk
  rw [hsc] at g
  rw [nd_bind_one (maybeDonateSc_nullA hk hsc hz hzn), nd_bind_one g,
    complete_spec_eqA hz none (fun q e => by cases e)]
  split_ifs <;> rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

/-- FL4's `complete_signal` body does nothing for a thread without an SC. -/
theorem completeBodyA_nullA {s : S} {a : A} {t p : U64} (h : L.mem s (scA t) = 0#u64) :
    completeBodyA st s a t p = ok (s, a) := by
  unfold completeBodyA
  rw [eq_of_spec_fd (obj.Tcb.sc.spec s t), bind_ok, h, sc_sporadic_eq]
  simp

/-- FL4's `complete_signal` body after the donation does nothing for a thread whose SC is the current SC. -/
theorem completeBodyA_curScA {s : S} {a : A} {t p : U64} (hcsc : L.mem s (L.nodeA s layout.node.CUR_SC) = L.mem s (scA t)) :
    completeBodyA st s a t p = ok (s, a) := by
  rw [complete_body_eqA]
  split_ifs with h
  · unfold notification.unblock_sporadic
    rw [eq_of_spec_fd (obj.Tcb.sc.spec s t), eq_of_spec_fd (sched.cur_sc.spec s)]
    simp only [bind_ok, sc_ne_eqA, sc_sporadic_eq]
    simp [hcsc]
  · rfl

end

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`Recv` on an endpoint with an active bound notification** (module docstring). -/
theorem RecvPreA.recvBoundActiveA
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
    (hown : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) ∨
      (x.ntfnSc = none ∧ ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = rsPreσA σ σ.curThread (specPtr p) y x b0) := by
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
  have hfit := hta.fits
  have htv : ∀ O : U64, O.val < 4096 → (wa t O).val = t.val + O.val := fun O hO => by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have tcbKeep : ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → O.val ≠ 256 → L.mem s2 (wa t O) = L.mem s (wa t O) := by
    intro O h1 h2 h3
    refine w.mem_eq (field_aligned hta h1 h2) fun c => ?_
    rcases c with c | c <;> have := congrArg (fun w : U64 => w.val) c <;> simp only [htv O h1] at this
    · rw [hbv] at this; omega
    · have := hP.n.disj p hp t htZ; omega
  have hsc0 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact tcbKeep _ (by simp) (by simp) (by simp)
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have hH : H p = some .ntfn := J.utIpc.ntfn p hp
  have hnsc2 : x.ntfnSc = none → L.mem s2 (Notif.nScA p) = 0#u64 := fun h => by
    have h0 : L.mem s (Notif.nScA p) = 0#u64 := by
      have e := hx.sc.symm.trans h
      unfold optRef at e
      split_ifs at e with c
      exact c
    rw [← h0]
    refine w.mem_eq (foot_sc hP.n hp).1 fun c => ?_
    have vS : (Notif.nScA p).val = p.val + 32 := by
      rw [nScA_eq, nfield_val (hP.n.ntfn p hp) (by simp)]; simp
    rcases c with c | c
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, hbv] at e
      have := hP.n.disj p hp t htZ
      omega
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, epTSA_eq, nfield_val (hP.n.ntfn p hp) (K := 8#u64) (by simp)] at e
      simp at e
  have hcsc : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) →
      L.mem s2 (L.nodeA s2 layout.node.CUR_SC) = L.mem s (scA t) := fun hown => by
    have ow := J.ownWords hown
    have hcpu : L.cpu s2 = L.cpu s := w.2.1
    have hk2 : L.ksb s2 = L.ksb s := w.1
    have en : L.nodeA s2 layout.node.CUR_SC = L.nodeA s layout.node.CUR_SC := by
      unfold LawfulStore.nodeA; rw [hcpu, nodeAt_of_ksb hk2]
    rw [en, ← ow.2]
    have hcl : (L.cpu s).val < 128 := by
      obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
      have := (hcs (L.cpu s)).1 J.sr.sch.cpuCs
      omega
    have ho : (layout.node.CUR_SC).val < 4288 := by simp [layout.node.CUR_SC]
    have hnv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
    have hr : (L.ksb s).val + 223488 ≤ (L.nodeA s layout.node.CUR_SC).val ∧
        (L.nodeA s layout.node.CUR_SC).val < (L.ksb s).val + 772352 := by
      unfold LawfulStore.nodeA; rw [hnv]; omega
    have al : Aligned (L.nodeA s layout.node.CUR_SC) := by
      unfold LawfulStore.nodeA
      exact nodeAt_aligned (J.sq.nodes _ J.sq.cur) ho (by simp [layout.node.CUR_SC])
    unfold LawfulStore.cscW
    refine w.mem_eq al fun c => ?_
    rcases c with c | c
    · refine J.heap_offNodesA (p := t) (b := Endp.regA t layout.reg.BADGE) htH (by omega) (by
        rw [hbv]; simp [HKind.bits]) (c ▸ hr)
    · refine J.heap_offNodesA (p := p) (b := epTSA p) hH htsv.1 (by
        have := htsv.2; simp [HKind.bits]; omega) (c ▸ hr)
  -- the notification's `complete_signal`
  have ht0 : t ≠ 0#u64 := fun e => (hP.n.tcb t htZ).ne0 (by rw [e]; rfl)
  have hbody : completeBodyA st s2 a t p = ok (s2, a) := by
    rcases hown with hown | ⟨-, hpas⟩
    · exact completeBodyA_curScA (a := a) (by rw [hcsc hown, hsc0])
    · exact completeBodyA_nullA (a := a) (by rw [hsc0]; exact J.passiveWordA hpas)
  have hcs : notification.complete_signal st ar s a p t = ok (s2, a) := by
    have h : notification.complete_signal st ar s a p t ⦃ q => q = (s2, a) ⦄ := by
      have hsa : stOf (L.mem s) p = obj.NTFN_ACTIVE := stOf_active hx.obj hact
      unfold notification.complete_signal
      step with obj.Tcb.is_null.spec as ⟨bn, hbn0⟩
      rw [hbn0]
      simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with obj.Ntfn.state.spec as ⟨st0, hst0⟩
      rw [epState_eq, hsa] at hst0
      subst hst0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step with obj.Ntfn.badge.spec as ⟨b, hb⟩
      refine WP.spec_bind (obj.Tcb.set_reg.spec s t _ _) ?_
      rintro q rfl
      rw [hb, ← hv, ← hs1, hset, bind_ok]
      have don : notification.maybe_donate_sched_context st ar s2 a t p = ok (s2, a) := by
        rcases hown with hown | ⟨hnsc, hpas⟩
        · unfold notification.maybe_donate_sched_context
          obtain ⟨i, hi, ei⟩ := spec_existsA (obj.Tcb.sc.spec (st := st) s2 t)
          rw [hi, bind_ok, ei, hsc0, if_neg (J.ownWords hown).1]
        · exact maybeDonate_nullA (by rw [hsc0]; exact J.passiveWordA hpas) (hnsc2 hnsc)
      rw [don, bind_ok]
      exact (by rw [hbody]; exact (WP.spec_ok _).2 rfl : completeBodyA st s2 a t p ⦃ q => q = (s2, a) ⦄)
    obtain ⟨q, hq, e⟩ := spec_existsA h
    rw [hq, e]
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint pe badge send true grant grantReply) blk .Null =
      ok (s2, a) := by
    have h : endpoint.receive_ipc st ar s a t (.Endpoint pe badge send true grant grantReply) blk .Null ⦃ q =>
        q = (s2, a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .nullCap)
        (Or.inl ⟨rfl, rfl, rfl⟩ : ReplyCapA Rp .Null .nullCap 0#u64) (fun _ h => by cases h)) ?_
      rintro q rfl
      refine rcv_body_actA hpn0 hbound (stOf_active hx.obj hact) ?_
      rw [hcs]; exact (WP.spec_ok _).2 rfl
    obtain ⟨q, hq, e⟩ := spec_existsA h
    rw [hq, e]
  have hfl : syscall.handle_recv st ar s a blk false = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact hipc
  -- the spec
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
  have hn2 : σ2.kheap (specPtr p) = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) x)) := by
    show Function.update (Function.update σ.kheap _ _) _ _ (specPtr p) = _
    rw [Function.update_self]
  have hcomp : completeSignal (Z := Unit) (specPtr p) (specPtr t) σ = ({((), σ2)}, False) := by
    unfold completeSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hact]
    rw [nd_bind_one e1, nd_bind_one e2]
    rcases hown with hown | ⟨hnsc, hpas⟩
    · exact completeTail_curScA ht2 (hown xt hkc) hy2 hn2
    · exact completeTail_nullA ht2 (hpas xt hkc) hn2 hnsc
  have hrecv : ((), σ2) ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint pe badge send true grant grantReply)) blk .nullCap σ).1 := by
    rw [show absCapA (.Endpoint pe badge send true grant grantReply) =
      .endpointCap (specPtr pe) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ blk (Or.inl ⟨rfl, rfl⟩ : SpecReplyPlainA σ (specPtr t) .nullCap none),
      specBody_actA hkt hke blk none hnbd hk hact, hcomp]
    exact Set.mem_singleton _
  have hmem : ((), σ2) ∈ (handleRecv (Z := Unit) blk false σ).1 := by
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
    refine ⟨(.ok (), σ2), ?_, rfl⟩
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_okA (run_returnOkA _ _)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ2), hrecv, rfl⟩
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
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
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
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ2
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
  obtain ⟨Q2, Rl2, J2⟩ := J1.of_ntfnObjA hc hmb hmax htu hp hk1 (fun q c => by rw [hact] at c; cases c)
    (x' := ntfnObjUpdate (fun _ => .idleNtfn) x) rfl rfl rfl
    (w2.mono fun b c => by subst c; exact ⟨htsv.1, by have := htsv.2; unfold NObjW at *; omega⟩)
    R' bxi rv sysl symL userOK j7
  refine ⟨s2, a, σ2, hfl, hmem, ⟨xt, hkc, by rw [ct]⟩, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 rfl, ?bo⟩
  refine J.body.stepEq (σ' := σ2) ((J.swBadgeA hkt b0).updOther (p := specPtr p)
      (by rw [updK_kheap, Function.update_of_ne (Ne.symm tp)]; exact hk) (fun _ c => by cases c) (fun _ _ c => by cases c)) rfl rfl rfl rfl rfl rfl (fun y' k' hz => ?_) (fun _ z hz => ?_)
  · rw [hy2] at hz
    cases hz
    exact ⟨y, hy, rfl, rfl, rfl⟩
  · change σ2.kheap σ.curThread = some (.tcb z) at hz
    rw [ct, ht2] at hz
    cases hz
    show xt.tcbState = .running ∨ xt.tcbState = .restart
    exact J.state hkt

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvBoundActiveA` at a syscall entry.** -/
theorem JSyscallA.recvBoundActiveA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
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
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr p)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk false σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = rsPreσA σ σ.curThread (specPtr p) y x b0) :=
  RecvPreA.recvBoundActiveA hA hPl J.toRecvPreA hCs hmb hmax htu hcap hslot hcov hsc hpe hke hp hk hact hbn (Or.inl fun x hx => by obtain ⟨y, hy, e, -⟩ := J.curInv.tcb; rw [hx] at hy; cases hy; exact e)

end

end Fl4ProofsA64.P3
