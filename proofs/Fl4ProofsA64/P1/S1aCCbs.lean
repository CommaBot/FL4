/-
P1 (aarch64, A64-P1 completion, stage 1 (a7)): **CNode CancelBadgedSends keeps every capability**
(endpoint.rs `cancel_badged_sends`).

* **`endpoint.cancel_badged_sends_loop.lv`**: the loop writes `STATE` words only (liveness-wise), keeps
  `ValidReplies` and makes no thread active, no thread newly blocked (`StBM`).
* **`endpoint.cancel_badged_sends.dmE`**: no object becomes live.
* **`syscall.decode_invocation.cbs_armS`**: the caller's restart, then the walk when the badge is not zero. The
  endpoint is typed by the destination slot's `SlotTy`.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCDm2
import Fl4ProofsA64.P1.MdbArmDm
import Fl4ProofsA64.P1.MdbLiveE
import Fl4ProofsA64.P1.MdbCnDelArm
import Fl4ProofsA64.P1.QueueCbs

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 4000000 in
/-- **The badged walk**: `BlkOK`, the footprint, `STATE` words only, `ValidReplies`, `StBM`. -/
theorem endpoint.cancel_badged_sends_loop.lv (s : S) (ep badge t fuel : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hH : H ep = some .ep)
    (ht : CbsAt st H.tcbs ep s t) (VR : ValidReplies st H s) :
    endpoint.cancel_badged_sends_loop st s ep badge t fuel ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits {ep} s s' ∧
        LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.sts s s' ∧ ValidReplies st H s' ∧
        StBM st H.tcbs H.replies s s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  unfold endpoint.cancel_badged_sends_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x.1 ∧
      K8.Foot st H.tcbs Cs H.frame H.scs H.scBits {ep} s x.1 ∧ CbsAt st H.tcbs ep x.1 x.2.1 ∧
      LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.sts s x.1 ∧ ValidReplies st H x.1 ∧
      StBM st H.tcbs H.replies s x.1)
  · rintro ⟨s1, y, f1⟩ ⟨hb1, hf1, ht1, hg1, hv1, hm1⟩
    simp only at hb1 hf1 ht1 hg1 hv1 hm1
    unfold endpoint.cancel_badged_sends_loop.body
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 ⟨hb1, hf1, hg1, hv1, hm1⟩
    rename_i hb
    have hy0 : y ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hdT, hbe, hsend⟩ := ht1 hy0
    split
    swap
    · exact (WP.spec_ok _).2 ⟨hb1, hf1, hg1, hv1, hm1⟩
    rename_i hfuel
    step as ⟨fuel1, efuel⟩
    have C1 := LvC.of_blk hb1
    have hRI := hb1.2.2.1.2.1
    obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := hb1
    have hT := h0.tcbs
    have hta := hT y hdT
    obtain ⟨E, EQ, w1, w2, w5, w3, w4, ty⟩ := h0.eps
    have hbl : Blocked (L.mem s1 (stA y)) := by rw [hsend]; exact Or.inl rfl
    obtain ⟨heE, hyQ⟩ := w4 y hdT (by simp) hbl
    rw [hbe] at heE hyQ
    obtain ⟨hE, -, hq⟩ := w1 ep heE
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨next, enext⟩
    have hnext : next = 0#u64 ∨ (next ∈ EQ ep ∧ next ≠ y) := by
      rw [enext]; exact seg_next hq.seg hq.nodup hyQ
    have hN1 : CbsAt st H.tcbs ep s1 next := fun hn0 => by
      rcases hnext with e | ⟨hm, -⟩
      · exact absurd e hn0
      obtain ⟨-, hbn, -⟩ := w3 ep heE next hm
      exact ⟨hq.mem next hm, hbn, by rw [ty.2.2.2.1 ep heE next hm y hyQ, hsend]⟩
    step with P0.obj.Tcb.block_badge.p0 st y s1 hST as ⟨i⟩
    split
    swap
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩, hf1, hN1, hg1, hv1, hm1, by simp only; omega⟩
    have hnrun := not_runnable_of_blocked hbl
    obtain ⟨-, -, da⟩ := blocked_out h0 hdT hnrun
    have hnQ : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → y ∉ Q c p := fun c hc p hp htq => hnrun (h0.runQ c hc p hp y htq)
    have hnR : ∀ c ∈ Cs, y ∉ R c := fun c hc htr => hnrun (h0.runR c hc y htr)
    have hdq := endpoint.ep_dequeue.inv s1 y Q R h0 hdT (by simp) hbl
    rw [hbe] at hdq
    refine WP.spec_bind (WP.spec_and hdq (endpoint.ep_dequeue.foot s1 ep y _ hT hE hq hyQ)) ?_
    rintro s2 ⟨⟨h2, f2, o2, n2, k2, c2, nc2⟩, w2'⟩
    have tm2 : TmFr st H.tcbs Cs H.ntfns s1 s2 := TmFr.mk0 ⟨k2, fun y hy K a b c => f2 y hy K (by omega) c (by omega)
      (by omega), fun c hc o ho => nc2 c hc o (by omega) (by omega), fun n' hn' => o2 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩
    obtain ⟨hB2, hX2, hS2, hSg2, ea2, -, -⟩ := frame_bx h0 hB hX hS hSg f2 o2 n2 k2 tm2
    have g2 := LvF.of_dq C1 k2 c2 n2 nc2 f2 o2
    have C2 := C1.of_lv g2
    have fw2 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits {ep} s1 s2 := K8.Foot.of w2' fun b hb => hb.kw8 hq.mem rfl
    have st2 : L.mem s2 (stA y) = L.mem s1 (stA y) := by
      rw [stA_eq]; exact f2 y hdT _ (by simp) (by simp) (by simp) (by simp)
    have da2 : L.actionW s2 ≠ y := by rw [ea2]; exact da
    have hyA2 : L.mem s2 (scA y) ≠ 0#u64 → L.mem s2 (scA y) ∈ Ac := by
      have esc2 : L.mem s2 (scA y) = L.mem s1 (scA y) := by
        rw [scA_eq]; exact f2 y hdT _ (by simp) (by simp) (by simp) (by simp)
      rw [esc2]; exact hB.sact y hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbl))))))
    have cg1 : ∀ z ∈ {z : U64 | z ∈ (∅ : Set U64) ∨ z = y}, z = y := fun z hz => by simpa using hz
    obtain ⟨-, -, r3, r4, -⟩ := ts_vals
    have nrp : sched.TS_BLOCKED_ON_SEND ≠ sched.TS_BLOCKED_ON_REPLY := by
      rw [r4]; unfold sched.TS_BLOCKED_ON_REPLY; decide
    have nrc : sched.TS_BLOCKED_ON_SEND ≠ sched.TS_BLOCKED_ON_RECV := by rw [r4, r3]; decide
    have hsend2 : L.mem s2 (stA y) = sched.TS_BLOCKED_ON_SEND := by rw [st2, hsend]
    have noref := hX2.noref hta (by rw [hsend2]; exact nrp) (by rw [hsend2]; exact nrc)
    refine WP.spec_bind (WP.spec_and
      (K8.endpoint.restart_thread_if_no_fault.blk s2 y h2 cg1 hB2 hX2 hS2 hSg2 hdT (Or.inl (Or.inr rfl))
        noref hnQ hnR da2 hyA2)
      (endpoint.restart_thread_if_no_fault.lv s2 y C2 h2 cg1 hB2 hX2 hS2 hSg2 hdT (Or.inl (Or.inr rfl))
        noref hnQ hnR da2 hyA2)) ?_
    rintro s3 ⟨⟨h3, fw3⟩, -, g3, nb3, b3⟩
    have g13 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc y 3328) s1 s3 :=
      (g2.trans g3).mono ⟨fun _ _ h => h.elim False.elim id, fun _ _ h => h.elim False.elim id,
        fun _ _ h => h.elim False.elim id, fun _ _ h => h.elim False.elim id⟩
    have hnr : L.mem s1 (stA y) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [hsend]; exact nrp
    have kst : ∀ z ∈ H.tcbs, z ≠ y → L.mem s3 (stA z) = L.mem s1 (stA z) := fun z hz hzy => by
      rw [stA_eq]; exact g13.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzy e.1
    have m13 : StBM st H.tcbs H.replies s1 s3 := by
      refine ⟨fun z hz h => ?_, fun z hz hb => ?_, fun r hr r0 h => ?_⟩
      · by_cases e : z = y
        · subst e; exact blocked_ne_inactive hbl
        · rwa [kst z hz e] at h
      · have hzy : z ≠ y := fun e => by subst e; exact nb3 hb
        refine ⟨kst z hz hzy, ?_⟩
        rw [b3 z hz hzy, blockA_eq]; exact f2 z hz _ (by simp) (by simp) (by simp) (by simp)
      · have e : L.mem s3 (rTcbA r) = L.mem s1 (rTcbA r) :=
          g13.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e
        rwa [e] at h
    refine (WP.spec_ok _).2 ⟨h3, hf1.trans (fw2.trans (fw3.mono (Set.empty_subset _))), fun hn0 => ?_,
      (hg1.trans g13).mono ⟨fun _ _ h => h.elim id And.right, fun _ _ h => h.elim id id,
        fun _ _ h => h.elim id id, fun _ _ h => h.elim id id⟩,
      hv1.rnd hRI (g13.mono (RndX.le_tc s1 y)) hdT hnr, hm1.trans m13, by simp only; omega⟩
    obtain ⟨hnT, hnb, hns⟩ := hN1 hn0
    have hny : next ≠ y := by
      rcases hnext with e | ⟨-, hne⟩
      · exact absurd e hn0
      · exact hne
    refine ⟨hnT, ?_, ?_⟩
    · rw [b3 next hnT hny, blockA_eq, f2 next hnT _ (by simp) (by simp) (by simp) (by simp), ← blockA_eq]; exact hnb
    · rw [kst next hnT hny]; exact hns
  · exact ⟨h, K8.Foot.refl _, ht, LvF.refl _ _ |>.mono (LvF.none_le _), VR, StBM.refl s⟩

set_option maxHeartbeats 1000000 in
/-- **`cancel_badged_sends ep`** makes no object live. -/
theorem endpoint.cancel_badged_sends.dmE {s : S} (ep badge : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hH : H ep = some .ep)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    endpoint.cancel_badged_sends st s ep badge ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' ∧ DME st H Cs (fun _ => False) s s' ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have done : ∀ s' : S, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' →
      K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' →
      LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.sts s s' → ValidReplies st H s' →
      (∀ y ∈ H.tcbs, L.mem s' (stA y) ≠ sched.TS_INACTIVE → L.mem s (stA y) ≠ sched.TS_INACTIVE) →
      (∀ r ∈ H.replies, r ≠ 0#u64 → L.mem s' (rTcbA r) ≠ 0#u64 → L.mem s (rTcbA r) ≠ 0#u64) →
      EpM st H s s' →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' ∧ DME st H Cs (fun _ => False) s s' := by
    intro s' h' f g V' msta mr M
    have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g
      (fun y k hk => by have e : k = 3328 := hk; subst e; decide) (fun c k hk => hk.elim)
    have D' := Y.dbg.lv hz g fun y k hk => by
      have e : k = 3328 := hk
      subst e; decide
    have Ys : SymL st H Cs s' := ⟨D', Y'⟩
    have M1 := M.1
    have M2 := M.2
    have fl : ∀ y ∈ H.tcbs, ∀ o : U64, LvO o.val → o.val ≠ 3328 → L.mem s' (wa y o) = L.mem s (wa y o) :=
      fun y hy o hO hne => g.t y hy o hO hne
    have nzx : NzX st H Cs (fun _ => False) s s' := by
      refine ⟨fun y hy _ hs => msta y hy hs, fun y hy _ => ⟨NzW.eq (fl y hy 3464#u64 (by unfold LvO; simp) (by simp)),
          NzW.eq (fl y hy 3368#u64 (by unfold LvO; simp) (by simp)),
          NzW.eq (fl y hy 3472#u64 (by unfold LvO; simp) (by simp)),
          NzW.eq (fl y hy 3528#u64 (by unfold LvO; simp) (by simp)),
          NzW.eq (fl y hy 3576#u64 (by unfold LvO; simp) (by simp)),
          NzW.eq (fl y hy 3584#u64 (by unfold LvO; simp) (by simp))⟩,
        fun c hc _ => ⟨NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) (fun h => h)),
          NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) (fun h => h)),
          NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) (fun h => h)),
          NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) (fun h => h)),
          NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) (fun h => h))⟩,
        fun e he _ => M1 e he, fun n hn _ => M2 n hn,
        fun n hn _ => ⟨NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) (fun h => h)),
          NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) (fun h => h))⟩,
        fun r hr _ => mr r hr (ne0_of_heap h0 hr),
        fun c hc q _ _ e => Or.inr ⟨c, hc, (g.hd c hc).symm.trans e⟩⟩
    refine ⟨h', f, K8.Foot.d f, LvM.ofNzX nzx Y Ys hz h0, g.idle, ?_, V', Ys⟩
    rw [g.idle]
    exact fl _ hI 3464#u64 (by unfold LvO; simp) (by simp)
  unfold endpoint.cancel_badged_sends
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · exact (WP.spec_ok _).2 (done s h (K8.Foot.refl _) ((LvF.refl _ _).mono (LvF.none_le _)) VR
      (fun _ _ h => h) (fun _ _ _ h => h) ⟨fun _ _ h => h, fun _ _ h => h⟩)
  rename_i hsend
  have hst : L.epState s ep = 1#u64 := by
    rw [← hv]; apply UScalar.eq_of_val_eq; simpa [obj.EP_SEND] using hsend
  step with endpoint.get_queue.spec as ⟨q, eq⟩
  subst eq
  obtain ⟨hd, hbe, hs1, -⟩ := ep_head h.1.choose_spec.choose_spec hH (w := 1#u64) (Or.inl rfl) hst
  refine WP.spec_bind (endpoint.cancel_badged_sends_loop.lv s ep badge _ _ h hH (fun _ => ⟨hd, hbe, hs1 rfl⟩) VR) ?_
  rintro s1 ⟨h1, f1, g1, v1, m1⟩
  have hb1 := h1
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
  refine WP.spec_mono (WP.spec_and (sched.reschedule_required.schX (Sg := H.frame) s1 Q1 R1 q1 hB1 hSg1)
    (K8.sched.reschedule_required.blk s1 ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩)) ?_
  rintro s2 ⟨⟨-, -, f2, -⟩, h2, fw2⟩
  have g2 := LvF.of_fr (C.of_lv g1) f2 (Rp := H.replies) (Nt := H.ntfns)
  have g12 : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.sts s s2 :=
    (g1.trans g2).mono ⟨fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim,
      fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim⟩
  have hsub : ({ep} : Set U64) ⊆ EH H := fun e he => by
    rw [Set.mem_singleton_iff.1 he]; exact Or.inl hH
  obtain ⟨M1, M2⟩ := epS_mono h hb1 m1.blk
  have ek : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s2 (epTSA e) = L.mem s1 (epTSA e) :=
    ep_kept_kw hb1 fw2
  have er : ∀ r ∈ H.replies, L.mem s2 (rTcbA r) = L.mem s1 (rTcbA r) := fun r hr =>
    g2.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e
  refine done s2 h2 ((f1.mono hsub).trans (fw2.mono (Set.empty_subset _))) g12
    (v1.lv hX1.2.1 g2 (fun _ _ h => h.elim) (fun _ _ h => h) (BorK.of_lv g2 fun _ _ h => h.elim))
    (fun y hy hs => m1.sta y hy (by rwa [f2.st y hy] at hs))
    (fun r hr r0 hs => m1.rtcb r hr r0 (by rwa [er r hr] at hs))
    ⟨fun e he hs => M1 e he ?_, fun n hn hs => M2 n hn ?_⟩
  · unfold LawfulStore.epState at hs ⊢; rwa [ek e (Or.inl he)] at hs
  · unfold LawfulStore.epState at hs ⊢; rwa [ek n (Or.inr hn)] at hs

set_option maxHeartbeats 2000000 in
/-- **`cnode.decode` at CancelBadgedSends**: `SysL ∧ SymL`, `BlkOK` and the `DmW` frame. -/
theorem cnode.decode.cbsLK {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok cap) (a : A)
    {lbl len buf : U64} (hl : lbl = fl4_abi.label.CNodeCancelBadgedSends) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r => DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E0 : DmPost st H Cs OS ia ie Ac s s := DmPost.mk' ⟨B, Y⟩ D.bxi.blk (WritesIn.refl _ _)
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have hh : Held st OS s cap := ⟨slot, P.src, okinj ((capA_eq s slot).symm.trans hcap)⟩
  subst hl
  unfold cnode.decode
  simp only [error.illegal, error.truncated, bind_ok]
  split
  · exact (WP.spec_ok _).2 E0
  split
  · exact (WP.spec_ok _).2 E0
  split
  · exact (WP.spec_ok _).2 E0
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dep _ => ?_
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn cap hc hh idx dep) fun r hr => ?_
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 E0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hv, -, -, -⟩ := hr v rfl
  have hep : ∀ p b x y z w, capA st s v = .Endpoint p b x y z w → H p = some .ep := fun p b x y z w e => by
    have d : capability.Cap.decode (L.mem s v) (L.mem s (wa v 8#u64)) = ok (capA st s v) := by
      rw [← DPF.slot_cap_dec]; exact capA_eq s v
    exact ((P.ty v hv).1 _ d).1.1.1 p b x y z w e
  repeat (first
    | (refine spec_ite (fun hc => ?_) fun hc => ?_ <;>
        try (exfalso; revert hc; first
          | decide
          | (simp only [fl4_abi.label.CNodeRevoke, fl4_abi.label.CNodeDelete, fl4_abi.label.CNodeCopy,
              fl4_abi.label.CNodeMutate, fl4_abi.label.CNodeCancelBadgedSends, fl4_abi.label.CNodeRotate]; decide)
          | (simp only [fl4_abi.label.CNodeRevoke, fl4_abi.label.CNodeDelete, fl4_abi.label.CNodeCopy,
              fl4_abi.label.CNodeMutate, fl4_abi.label.CNodeCancelBadgedSends, fl4_abi.label.CNodeRotate]; done))))
  refine WP.spec_bind (Pₘ := fun r : (core.result.Result Unit error.Exc) × S =>
    DmPost st H Cs OS ia ie Ac s r.2) ?_ ?_
  swap
  · rintro ⟨r, s2⟩ hr
    exact (WP.spec_ok _).2 hr
  unfold cnode.decode_cancel_badged_sends
  rw [capA_eq s v, bind_ok]
  refine WP.spec_bind (Pₘ := fun o => ∀ x, o = some x → H x.1 = some .ep) ?_ fun o ho => ?_
  · revert hep
    generalize capA st s v = c
    intro hep
    unfold cnode.full_endpoint
    cases c
    all_goals first
      | exact (WP.spec_ok _).2 fun x e => by cases e
      | skip
    case Endpoint p b x y z w =>
      cases x <;> cases y <;> cases z <;> cases w
      all_goals (refine (WP.spec_ok _).2 fun x e => ?_; cases e)
      all_goals (show H p = some .ep; exact hep p b _ _ _ _ rfl)
  rcases o with _ | ⟨ptr, badge⟩
  · simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 E0
  have hp : H ptr = some .ep := ho (ptr, badge) rfl
  dsimp only
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  have hst := tcb.restart_caller.restartRK D P B Y (Stalled.refl0 D) (DF.refl s)
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  rw [er] at hst
  refine WP.spec_bind hst fun s1 ⟨R, d1⟩ => ?_
  split
  · refine WP.spec_bind (endpoint.cancel_badged_sends.dmE ptr badge R.blk hp B.ly.h0 R.sys.vr R.sym)
      fun s2 ⟨h2, f2, d2⟩ => ?_
    exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfE R.pl.heap R.pl.os R.blk.bxi.blk hSA (fun _ _ e => e.elim) R.sys d2)
      h2 (DmW.trans (DmW.ofDF d1) (WritesIn.mono f2 fun _ hb => Or.inr hb)))
  · exact (WP.spec_ok _).2 (DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      R.blk (DmW.ofDF d1))

/-- **CNode CancelBadgedSends** keeps every capability. -/
theorem syscall.decode_invocation.cbs_armS {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.CNodeCancelBadgedSends) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ :=
  syscall.decode_invocation.cnodeG (P := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧
      ArmVsK st H OS Vc s x ∧ OSKeep st OS s x)
    ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩
    a len slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.cbsLK D P B Y hSA hcap a hl) fun r d => by
      obtain ⟨_, s', _⟩ := r
      have x := ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk
      exact ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩)

end Fl4ProofsA64.P1.W7.R.ST
