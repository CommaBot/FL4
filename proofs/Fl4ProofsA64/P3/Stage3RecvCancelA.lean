/-
P3 (aarch64, A64-P3 Stage 3, line e5): **`take_reply`'s cancel case of the reply-object receive arms**, case (A): the
reply object `rr` is still linked to another thread `i` that is blocked on a receive (`cancel_ipc i` of a receiver).

* **`JStage3A.takeReply_rpA`**: P1's walk bundle across `take_reply` (`take_reply.sw`, any reply cap naming a heap reply)
  as the `RpPost` the record's `finRpA` takes. This is the mid-state P1 fact that `receive_ipc.rpw` consumed internally and
  did not export.
* **`JStage3A.takeReplyCancelRecvA`**: `take_reply` of a reply linked to a receive-blocked thread `i ≠ t` at the record:
  the spec outcome `cancel_ipc i`, `JStage3A` at the successor (fresh queue ghosts), the write set and the frames.

[S] `i` is receive-blocked (the reply's thread is not otherwise constrained by the record: l4v's `valid_replies` is not a
record field). [P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvFootA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3SigBoundRecA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3RecvPreA
import Fl4ProofsA64.P3.Stage3NBSignalWakeA
import Fl4ProofsA64.P3.Stage3SigSwA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **P1's walk bundle across `take_reply`** (module docstring). -/
theorem JStage3A.takeReply_rpA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (t : U64) {rr : U64} {rg : Bool} (hrr : rr ∈ H.replies) :
    endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      RpPost st H Z.Cs OS Z.V ia ie Ac s r.2.1 ⦄ := by
  subst hnA
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  refine WP.spec_mono (take_reply.sw (ar := ar) a t (.Reply rr rg) I J.core0 J.ko
    (SW.start J.sys.sysl J.symL h) (fun p g e => ?_)) ?_
  · cases e; exact hrr
  · rintro ⟨r, s1, a1⟩ ⟨W1, -⟩
    exact W1.1.post

set_option maxHeartbeats 8000000 in
/-- **`take_reply` of a reply linked to a receive-blocked thread `i ≠ t`, at the record** (module docstring). -/
theorem JStage3A.takeReplyCancelRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (t : U64) {rr : U64} {rg : Bool} (hrr : rr ∈ H.replies)
    {i : U64} (hi : L.mem s (Endp.rTcbA rr) = i) (hi0 : i ≠ 0#u64) (hit : i ≠ t)
    (hiT : i ∈ Z.T) {xi : Tcb} (hki : σ.kheap (specPtr i) = some (.tcb xi))
    {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload} (hs : xi.tcbState = .blockedOnReceive e' ro d) :
    endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      r.1 = rr ∧ r.2.2 = a ∧ ∃ σ1 x1 Q Rl,
        cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 a σ1 m ∧
        WritesIn st s r.2.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ1 ∧ QKeepA σ σ1 ∧ σ1.kheap (specPtr i) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧
        σ1.curThread = σ.curThread ∧ σ1.idleThread = σ.idleThread ∧ σ1.curSc = σ.curSc ⦄ := by
  have body : endpoint.take_reply st ar s a t (.Reply rr rg) ⦃ r =>
      r.1 = rr ∧ r.2.2 = a ∧ ∃ σ1 x1 Q Rl,
        cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 a σ1 m ∧
        WritesIn st s r.2.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ1 ∧ QKeepA σ σ1 ∧ σ1.kheap (specPtr i) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧
        σ1.curThread = σ.curThread ∧ σ1.idleThread = σ.idleThread ∧ σ1.curSc = σ.curSc ⦄ := by
    subst hi
    simp only [endpoint.take_reply]
    step with obj.Reply.tcb.spec as ⟨i', hi'⟩
    step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
    subst hi'
    simp only [hbn, hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [tcb_ne_eqA]
    apply spec_ok_bindA
    simp only [hit, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine WP.spec_bind (JStage3A.toBA J |>.cancelRecvAny_recA hA hiT hki hs hCs hmb hmax htu) ?_
    rintro ⟨s1, a1⟩ ⟨ha1, σ1, x1, Q, R, hcan, J1, -, w1, -, F1, Qk1, hk1, hin, -, hoth, hct, hid, hcs⟩
    dsimp only at ha1 J1 w1 ⊢
    exact (WP.spec_ok _).2 ⟨rfl, ha1, σ1, x1, Q, R, hcan, J1, w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩
  refine WP.spec_mono (WP.spec_and (J.takeReply_rpA hA hPl hnA t hrr) body) ?_
  rintro ⟨rv, s1, a1⟩ ⟨regs, hrv, ha, σ1, x1, Q, Rl, hcan, J1, w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩
  dsimp only at regs hrv ha J1 w1 ⊢
  have hmem : ((), σ1) ∈ (cancelIpc (Z := Unit) (specPtr i) σ).1 := by rw [hcan]; exact Set.mem_singleton _
  have SV : SchedValidA σ1 := by
    have hI := SchedValidA.toFIA J.schedValid
    have hBA : BAs [specPtr i] σ := fun u hu y sc e hsc => by
      have hu' : u = specPtr i := List.mem_singleton.1 hu
      subst hu'
      rw [hki] at e
      obtain rfl := KernelObject.tcb.inj (Option.some.inj e)
      obtain ⟨y', k, ey, ea⟩ := hI.1.blk (specPtr i) xi sc hki (by rw [hs]; rfl) hsc
      exact ⟨xi, sc, hki, hsc, y', k, ey, ea⟩
    have hrecv : RecvSt (specPtr i) σ := fun y hy => by
      rw [hki] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨e', ro, d, hs⟩
    have hC := cancelIpcRecv_fia (specPtr i) σ σ ⟨hI, J.rqDomPrio, ⟨KI.refl _ σ, hBA⟩, hrecv⟩ ((), σ1) hmem
    exact SchedValidB.toA hC.1.1 hC.1.2
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.finRpA hA hPl hnA regs σ1
  exact ⟨hrv, ha, σ1, x1, Q, Rl, hcan,
    J.of_stepFinA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) w1 F1.1 F1.2.1 Qk1 F1.2.2
      (fun _ _ => rfl) bxi sysl symL userOK j7 J1.sr J1.ep J1.ntfn J1.reply J1.bufCover J1.bufAl
      J1.idleNoFault J1.mcp J1.yieldRel J1.sinv J1.sidle J1.runVcpu J1.blkQ SV,
    w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩

theorem stsAct_neA {σ : State Unit} {t : ObjRef} (h : t ≠ σ.curThread) : stsAct σ t = σ := by
  unfold stsAct
  rw [if_neg (fun h' => h h'.1)]

/-- **`cancel_ipc` of a receiver blocked with a reply object, from another current thread, only rewrites the heap**
(all scalars, the queues and the scheduler action are kept). -/
theorem cancelRecvR_frameA {σ : State Unit} {t e r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hne : t ≠ σ.curThread) {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue)
    {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e (some r) d)
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t)
    {σ1 : State Unit} (h : cancelIpc (Z := Unit) t σ = ({((), σ1)}, False)) :
    σ1 = { σ with kheap := σ1.kheap } := by
  have het : e ≠ t := by intro h'; rw [h', hk] at hkz; cases hkz
  have hrt : r ≠ t := by intro h'; rw [h', hk] at hkr; cases hkr
  have hre : r ≠ e := by intro h'; rw [h', hkz] at hkr; cases hkr
  let σa := updK σ t (.tcb { x with tcbFault := none })
  have hkz1 : σa.kheap e = some (.endpoint z) := by
    simp only [σa, updK_kheap, Function.update_of_ne het]; exact hkz
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  let σ2 := updK σa e (.endpoint (epDeq z t))
  have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ2, σa, updK_kheap, Function.update_of_ne het.symm, Function.update_self]
  have hkr2 : σ2.kheap r = some (.reply xr) := by
    simp only [σ2, σa, updK_kheap, Function.update_of_ne hre, Function.update_of_ne hrt]; exact hkr
  have hst2 : ({ x with tcbFault := none } : Tcb).tcbState = .blockedOnReceive e (some r) d := hs
  have hun := replyUnlinkTcb_eq hkr2 hback hk2 hst2
  let σ3 := updK (updK σ2 r (.reply { xr with replyTcb := none })) t
    (.tcb { ({ x with tcbFault := none } : Tcb) with tcbState := .inactive })
  have hs3 : stsAct σ3 t = σ3 := stsAct_neA hne
  rw [hs3] at hun
  have hk4 : σ3.kheap t = some (.tcb { ({ x with tcbFault := none } : Tcb) with tcbState := .inactive }) := by
    simp only [σ3, updK_kheap, Function.update_self]
  have hbc := bci_reply (ts := x.tcbState) (by rw [hs]; rfl) hdq hun hk4
  have hc := cancelIpc_blocked hk (some r) (Or.inr ⟨e, d, hs⟩) hbc
  have e1 := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h.symm.trans hc)))
  simp only at e1
  unfold stsAct at e1
  rw [if_neg (fun h' => hne h'.1)] at e1
  rw [e1]
  rfl

set_option maxHeartbeats 8000000 in
/-- **`take_reply`'s cancel of a receiver, at `RecvPreA`**: the record, the body-end facts and the current thread's
facts at the state after the cancel (module docstring); [S] the reply's thread `i` is receive-blocked on this reply. -/
theorem RecvPreA.takeReplyCancelA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {rr : U64} {rg : Bool} (hrr : rr ∈ H.replies)
    {i : U64} (hi : L.mem s (Endp.rTcbA rr) = i) (hi0 : i ≠ 0#u64) (hit : i ≠ L.curW s)
    (hiT : i ∈ Z.T) {xi : Tcb} (hki : σ.kheap (specPtr i) = some (.tcb xi))
    {e' : ObjRef} {d : ReceiverPayload} (hs : xi.tcbState = .blockedOnReceive e' (some (specPtr rr)) d) :
    endpoint.take_reply st ar s a (L.curW s) (.Reply rr rg) ⦃ r =>
      r.1 = rr ∧ r.2.2 = a ∧ ∃ σ1 x1 Q Rl,
        cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
        RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 a σ1 m ∧ L.curW r.2.1 = L.curW s ∧
        σ1.kheap (specPtr i) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧ σ1 = { σ with kheap := σ1.kheap } ⦄ := by
  refine WP.spec_mono (J.toJStage3A.takeReplyCancelRecvA hA hPl hnA hCs hmb hmax htu (L.curW s) hrr hi hi0 hit hiT
    hki hs) ?_
  rintro ⟨rv, s1, a1⟩ ⟨hrv, ha, σ1, x1, Q, Rl, hcan, J2, w1, F1, Qk1, hk1, hin, hoth, hct, hid, hcs⟩
  dsimp only at hrv ha J2 w1 ⊢
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hne : specPtr i ≠ σ.curThread := by rw [ct]; exact fun h => hit (specPtr_inj h)
  obtain ⟨-, z, hkz, hq⟩ := J.blkQ.ep i hiT xi hki e' (by rw [hs]; rfl)
  obtain ⟨xr, hkr, hback⟩ := J.toJStage3A.repOKA hiT xi hki e' (specPtr rr) d hs
  have hfr := cancelRecvR_frameA hki hne hkz hq hs hkr hback hcan
  have hmem : ((), σ1) ∈ (cancelIpc (Z := Unit) (specPtr i) σ).1 := by rw [hcan]; exact Set.mem_singleton _
  have f_act : σ1.schedulerAction = σ.schedulerAction := by
    have h := congrArg (fun τ : State Unit => τ.schedulerAction) hfr
    exact h
  have f_time : σ1.curTime = σ.curTime := by
    have h := congrArg (fun τ : State Unit => τ.curTime) hfr
    exact h
  have f_cons : σ1.consumedTime = σ.consumedTime := by
    have h := congrArg (fun τ : State Unit => τ.consumedTime) hfr
    exact h
  have f_rel : σ1.releaseQueue = σ.releaseQueue := by
    have h := congrArg (fun τ : State Unit => τ.releaseQueue) hfr
    exact h
  have f_last : σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
    have h := congrArg (fun τ : State Unit => τ.machineState.lastMachineTime) hfr
    exact h
  have hcw : L.curW s1 = L.curW s := curW_keptA J.toJStage3A J2 hct
  have hcT : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
  have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
  have hnei : specPtr (L.curW s) ≠ specPtr i := fun h => hit (specPtr_inj h.symm)
  have hk1c : σ1.kheap (specPtr (L.curW s)) = some (.tcb xc) := by
    rw [hoth _ hnei (fun z c => by rw [hk0] at c; cases c) (fun y c => by rw [hk0] at c; cases c)]; exact hk0
  have hrecv : RecvSt (specPtr i) σ := fun y hy => by
    rw [hki] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    exact ⟨e', _, d, hs⟩
  have hsw : SwA σ1 := by
    have hSwN : SwN (specPtr i) σ := fun u e => ⟨J.body.sw u e, fun h => by
      subst h
      obtain ⟨-, -, x, hx, hr⟩ := schedulable_actA (J.body.sw _ e)
      rw [hki] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      rw [hs] at hr
      simp [runnable] at hr⟩
    exact (cancelIpcRecv_swn (specPtr i) σ ⟨hSwN, hrecv⟩ ((), σ1) hmem).swa
  have off := cancelIpcRecv_offq σ.curThread (specPtr i) σ
    ⟨⟨J.noQ, J.notRel, fun u e h => by subst h; exact J.noSelf e⟩, hrecv⟩ ((), σ1) hmem
  have body : BodyOKA σ1 m := by
    refine J.body.stepEq hsw f_time f_last hct hcs f_cons f_rel (fun y' k hy' => ?_) (fun _ x hx => ?_)
      (fun h => by rw [f_act] at h; exact h)
    · obtain ⟨y0, n0, hy0⟩ := J.sinv.curSc
      have ne : σ.curSc ≠ specPtr i := fun e => by rw [e, hki] at hy0; cases hy0
      rw [hoth _ ne (fun z c => by rw [hy0] at c; cases c) (fun y c => by rw [hy0] at c; cases c), hy0] at hy'
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hy').symm
      exact ⟨_, hy0, rfl, rfl, rfl⟩
    · rw [hoth _ (fun e => hne e.symm) (fun z c => by rw [hkc] at c; cases c)
        (fun y c => by rw [hkc] at c; cases c), hkc] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      exact J.state hk0
  have rn : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING ∨ L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by
    rcases J.state hk0 with e | e
    · left
      refine UScalar.eq_of_val_eq ?_
      have h1 := (J2.ep.at_tcb hcT hk1c).st
      rw [e] at h1
      exact h1.trans (by unfold sched.TS_RUNNING; rfl)
    · right
      refine UScalar.eq_of_val_eq ?_
      have h1 := (J2.ep.at_tcb hcT hk1c).st
      rw [e] at h1
      exact h1.trans (by unfold sched.TS_RESTART; rfl)
  have run' : L.mem s1 (stA (L.curW s1)) = sched.TS_RUNNING ∨ L.mem s1 (stA (L.curW s1)) = sched.TS_RESTART := by
    rw [hcw]; exact rn
  have noQ' : ∀ d p, σ1.curThread ∉ σ1.readyQueues d p := fun d p => by rw [hct]; exact off.1 d p
  have notRel' : σ1.curThread ∉ σ1.releaseQueue := by rw [hct]; exact off.2.1
  have noSelf' : σ1.schedulerAction ≠ .switchThread σ1.curThread := fun e => off.2.2 _ e hct
  have scA : ∀ x sc, σ1.kheap σ1.curThread = some (.tcb x) → x.tcbSchedContext = some sc →
      ScActiveAtA σ1 sc := by
    intro x sc hx hxs
    rw [hct, hoth _ (fun e => hne e.symm) (fun z c => by rw [hkc] at c; cases c)
      (fun y c => by rw [hkc] at c; cases c), hkc] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    obtain ⟨y, k, hy, ha'⟩ := J.scAct _ sc hkc hxs
    have ne : sc ≠ specPtr i := fun e => by rw [e, hki] at hy; cases hy
    exact ⟨y, k, by rw [hoth _ ne (fun z c => by rw [hy] at c; cases c) (fun y' c => by rw [hy] at c; cases c)]; exact hy, ha'⟩
  exact ⟨hrv, ha, σ1, x1, Q, Rl, hcan, ⟨J2, body, run', noQ', notRel', scA, noSelf'⟩, hcw, hk1, hin, hoth, hfr⟩

end

end

end Fl4ProofsA64.P3
