/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c4 part 1): **the blocking receive's wait** (`wait_for_sender`).

* **`wait_for_sender.lvw`**: `wait_for_sender t e true reply` in three segments, each by an existing frame: the
  thread's fields and `schedule_tcb` (MdbSendB's `SBW.frame` / `SBW.kw8` at `r0 = 0`), the reply's `TCB` word
  (MdbLiveF's `LvF.wrR`; a frame word, so a `K8` word), `ep_append` (`SBW.frame` again at its own start). Its post: the
  liveness frame (the thread's `STATE`, the reply's `TCB`), the `K8` footprint, every other endpoint / notification state
  kept.
* **`wait_for_sender.dmE`**: with QueueBlock's `wait_for_sender.inv`, a `DME {e, reply}` step to a `BlkOK` state (the
  thread live before; the reply in no reply stack, its caller being `0` or the running thread).
* **`RpW.dmeK`** / **`SW.dme`**: a `DME E` step keeps the walk bundles when every object of `E` is named (S1aCDm2's
  `SysL.dfE`).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCYield

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A `DME E` step keeps the Reply-walk bundle** (`RpW.dmdK` with S1aCDm2's `SysL.dfE`). -/
theorem RpW.dmeK {Vc' Ub' Pt' : Set U64} {E : U64 → Prop} {s0 s s' : S} (R : RpW st H Cs OS Vc ia ie Ac s0 s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt') (hks : HeapKsOff H (L.ksb s0))
    (hp : ∀ q k, E q → H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (d : DME st H Cs E s s') (b : BK s') : RpW st H Cs OS Vc ia ie Ac s0 s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := R.blk.1
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt' := by rw [R.ksb]; exact hvr
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  obtain ⟨k, t, v⟩ := FootD.oskTabV (Vc := Vc) hH hO hSA hvr' hks' R.sys.ly.ksw hc0 q R.blk.2.2.2.2.sub
    (fun e he => he) d.w
  obtain ⟨S', Y'⟩ := SysL.dfE (Xq := ∅) hH hO R.blk hSA hp R.sys d
  exact ⟨⟨S', Y', b, R.xc.trans (XC.keep k t), R.xv.trans (XV.keep v k), R.xs.keep fun z hz => k.capA hz⟩, k⟩

/-- **A `DME E` step keeps the walk bundle `SW`.** -/
theorem SW.dme {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64} {E : U64 → Prop} {s0 s s' : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ q k, E q → H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (d : DME st H Cs E s s') (b : BK s') : SW st H Cs OS Vc ia ie Ac s0 s' :=
  have R := W.1.dmeK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  have h := W.1.blk
  ⟨R.1, W.2.1.trans' R.2, W.2.2.trans (VKeep.of_kwd8 I.del.os I.del.vc I.del.sca h.1.choose_spec.choose_spec
    h.2.2.1.1 h.2.2.2.2.sub (fun _ he => he) (I.vty.keep W.2.2) d.w)⟩

/-- The liveness words `wait_for_sender` may write: the thread's `STATE`, the reply's `TCB`. -/
def WfX (t r : U64) : LvX := (LvX.tc t 3328).u (LvX.rp r 0)

set_option maxHeartbeats 16000000 in
/-- **`wait_for_sender`'s frames** (module docstring). -/
theorem wait_for_sender.lvw {s : S} (t e reply : U64) (h : BK s) (hc : CanBlock st H.tcbs Ac s t)
    (hH : H e = some .ep) (hr : reply ≠ 0#u64 → reply ∈ H.replies) :
    endpoint.wait_for_sender st s t e true reply ⦃ s' =>
      LvF st H.tcbs Cs H.replies H.scs H.ntfns (WfX t reply) s s' ∧
      K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' ∧
      ∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → e' ≠ e → L.mem s' (epTSA e') = L.mem s (epTSA e') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have C := LvC.of_blk h
  have ht := hc.mem
  have hta := q.tcbs t ht
  have hN := q.nodes _ q.cur
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 e heE
  have hn : t ∉ EQ e := fun hm => hc.nb (hEW.2.2.2.1 e heE t hm).2.2
  have hW : ∀ w ∈ t :: EQ e, w ∈ H.tcbs := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact hq.mem w hw
  have hrΩ : reply ≠ 0#u64 → rTcbA reply ∈ H.omega := fun h0 => hSg.sub _ (hX.1.tcbW (hr h0))
  unfold endpoint.wait_for_sender
  simp only [↓reduceIte]
  step with obj.Tcb.set_state.spec as ⟨s1, e1⟩
  step with obj.Tcb.set_block_obj.wr as ⟨s2, e2⟩
  step with obj.Tcb.set_reply_obj.wr as ⟨s3, e3⟩
  have h1 : SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s1 Q R := by
    rw [e1]; exact blk_set_state q hc
  have h2 : SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s2 Q R := by
    rw [e2]; exact inv_wr_fieldX (K := 3336#u64) h1 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h3 : SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s3 Q R := by
    rw [e3]; exact inv_wr_fieldX (K := 3360#u64) h2 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  rw [stA_eq] at e1
  have w3 : ∀ r0 : U64, WritesIn st s s3 (BlkFoot st s t r0) := fun r0 => by
    rw [e3, e2, e1]
    exact blk_wr_field (K := 3360#u64) hta (blk_wr_field hta (blk_wr_field hta (WritesIn.refl _ _) (by simp))
      (by simp)) (by simp)
  have v3 : L.mem s3 (stA t) = sched.TS_BLOCKED_ON_RECV := by
    rw [e3, fld_wr_ne' (K := 3360#u64) (a := replyA t) hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp)
      (by simp), e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1,
      stA_eq]
    exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  have a3 : L.actionW s3 = L.actionW s := by
    rw [e3, act_wr_field (K := 3360#u64) (a := replyA t) (h2.nodes _ h2.cur) ht hta rfl (by simp) (by simp),
      e2, act_wr_field (h1.nodes _ h1.cur) ht hta (blockA_eq t) (by simp) (by simp),
      e1, act_wr_field hN ht hta rfl (by simp) (by simp)]
  refine WP.spec_bind (sched.schedule_tcb.blk s3 t h3 (by rw [v3]; exact blocked_not_runnable (Or.inr (Or.inl rfl))))
    ?_
  rintro s4 ⟨h4, e4, -⟩
  have w4 : ∀ r0 : U64, WritesIn st s s4 (BlkFoot st s t r0) := fun r0 => (blk_sched h3 ht (w3 r0) a3 e4).1
  -- the first segment
  obtain ⟨g1, k1⟩ := SBW.frame (W := []) q C ht (fun _ h => (List.not_mem_nil h).elim) hH
    ((w4 0#u64).mono fun _ hb => Or.inl hb)
  have f1 := SBW.kw8 (W := []) q ht (fun _ h => (List.not_mem_nil h).elim) hH ((w4 0#u64).mono fun _ hb => Or.inl hb)
  -- the last segment, from a state `s6` after the first or the reply's word
  have tail : ∀ s6 : S, SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s6 Q R →
      WritesIn st s s6 (BlkFoot st s t reply) →
      LvF st H.tcbs Cs H.replies H.scs H.ntfns (WfX t reply) s s6 →
      K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s6 →
      (∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → e' ≠ e → L.mem s6 (epTSA e') = L.mem s (epTSA e')) →
      endpoint.ep_append st s6 e t obj.EP_RECV ⦃ s' =>
        LvF st H.tcbs Cs H.replies H.scs H.ntfns (WfX t reply) s s' ∧
        K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' ∧
        ∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → e' ≠ e → L.mem s' (epTSA e') = L.mem s (epTSA e') ⦄ := by
    intro s6 h6 w6 g6 f6 k6
    obtain ⟨kf, -, -, ke⟩ := blkfoot_keep q hEW ht hrΩ w6
    have hqe : L.epQ s6 e = L.epQ s e := by simp only [LawfulStore.epQ, (ke e heE).1, (ke e heE).2]
    have hq6 : QueueRel (L.mem s6) H.tcbs .Ep (L.epQ s6 e) (EQ e) :=
      ⟨hq.nodup, hq.mem, by rw [hqe]; exact hq.head, by rw [hqe]; exact hq.last, hq.seg.congr fun y hy =>
        ⟨kf y (hq.mem y hy) (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]) (fun _ => by simp [prevOff]),
         kf y (hq.mem y hy) (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff]) (fun _ => by simp [nextOff])⟩⟩
    have C6 := C.of_ksb g6.ksb g6.cpu
    refine WP.spec_mono (endpoint.ep_append.foot s6 e t obj.EP_RECV (EQ e) q.tcbs hE hq6 ht hn) fun s' w' => ?_
    have w'' : WritesIn st s6 s' (SBW st s6 t e (t :: EQ e)) := w'.mono fun _ hb => Or.inr hb
    obtain ⟨g', k'⟩ := SBW.frame h6 C6 ht hW hH w''
    refine ⟨(g6.trans g').mono (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a k hk <;> simp_all [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none]), f6.trans (SBW.kw8 h6 ht hW hH w''), fun e' he' hne => ?_⟩
    rw [k' e' he' hne, k6 e' he' hne]
  split
  · rename_i hne
    have h0 : reply ≠ 0#u64 := by simpa using hne
    have hrp := hr h0
    have hm : rTcbA reply ∈ H.omega := hrΩ h0
    step with obj.Reply.set_tcb.spec as ⟨s6, e6⟩
    try simp only [Aeneas.Std.bind_ok]
    obtain ⟨h6, -, -⟩ := omega_wr (v := t) h4 hm
    rw [← e6] at h6
    have C4 := C.of_ksb g1.ksb g1.cpu
    have g2 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.rp reply 0) s4 s6 := by
      rw [e6]; exact LvF.wrR C4 hrp (o0 := layout.reply.TCB) (by simp [layout.reply.TCB])
        (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
    have al : Aligned (rTcbA reply) := (h4.omega _ hm).1
    have f2 : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s4 s6 := by
      rw [e6]; exact (writesIn_wr al).mono fun b hb => by
        subst hb; exact Or.inl (Or.inr (Or.inr (Or.inl (hX.1.tcbW hrp))))
    have k2 : ∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → L.mem s6 (epTSA e') = L.mem s4 (epTSA e') := by
      intro e' he'
      have he'E : e' ∈ E := (hEW.2.2.2.2.2.2.2.1 e').2 he'
      obtain ⟨hP', -, -⟩ := hEW.1 e' he'E
      rw [e6]
      refine L.mem_wr_ne al (ep_aligned hP').2 fun hv => ?_
      rcases hEW.2.2.1 e' he'E _ hm with g | g <;> rw [epTSA_val hP'] at hv <;> omega
    exact tail s6 h6 (by rw [e6]; exact blk_wr_reply al h0 (w4 reply))
      ((g1.trans g2).mono (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a k hk <;> simp_all [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none]))
      (f1.trans f2) fun e' he' hne => (k2 e' he').trans (k1 e' he' hne)
  · rename_i hne
    have h0 : reply = 0#u64 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; exact hne
    try simp only [Aeneas.Std.bind_ok]
    exact tail s4 h4 (w4 reply) (g1.mono (by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a k hk <;> simp_all [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none])) f1 k1

set_option maxHeartbeats 16000000 in
/-- **The blocking receive's wait is a `DME {e, reply}` step** (module docstring). -/
theorem wait_for_sender.dmE {s : S} (t e reply : U64) (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hH : H e = some .ep) (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = t)) :
    endpoint.wait_for_sender st s t e true reply ⦃ s' =>
      (BK s') ∧ DME st H Cs (fun q => q = e ∨ q = reply) s s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  refine WP.spec_mono (WP.spec_and (endpoint.wait_for_sender.inv s t e true reply Q R q hB hX hS hSg ht (fun _ => hc)
    hH hst0 hr) (wait_for_sender.lvw t e reply h hc hH fun h0 => (hr h0).1)) ?_
  rintro s' ⟨⟨q', hB', hX', hS', hSg'⟩, g, f, kE⟩
  have Xt : ∀ y k, (WfX t reply).t y k → y = t ∧ k = 3328 := fun y k hk => by
    simpa [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none] using hk
  have Xr : ∀ r k, (WfX t reply).r r k → r = reply ∧ k = 0 := fun r k hk => by
    simpa [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none] using hk
  have Xc : ∀ c k, ¬ (WfX t reply).c c k := fun c k hk => by simp [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none] at hk
  have Xn : ∀ c k, ¬ (WfX t reply).n c k := fun c k hk => by simp [WfX, LvX.u, LvX.tc, LvX.rp, LvX.none] at hk
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g fun y k hk => by
      obtain ⟨-, rfl⟩ := Xt y k hk; exact ⟨by omega, by omega, by omega⟩,
    Y.yld.lv hX.2.2.yt g (fun y k hk => by obtain ⟨-, rfl⟩ := Xt y k hk; omega)
      (fun c k hk => (Xc c k hk).elim)⟩
  have bk : BorK st H.tcbs s s' := BorK.of_eq t hc.nrp fun z hz hzt => by
    rw [stA_eq]; exact g.t z hz 3328#u64 (by unfold LvO; simp) fun hk => hzt (Xt _ _ hk).1
  have VR' : ValidReplies st H s' := VR.tr (RKeep.same hX.2.1.toReplyInv0
    (fun c hc' => g.c c hc' _ (by unfold LvSO; simp [layout.sc.REPLY]) (Xc _ _))
    (fun r hr' => g.r r hr' _ (by unfold LvRO; simp [layout.reply.NEXT]) fun hk => by
      have := (Xr _ _ hk).2; simp [layout.reply.NEXT] at this)
    (fun r hr' => g.r r hr' _ (by unfold LvRO; simp [layout.reply.PREV]) fun hk => by
      have := (Xr _ _ hk).2; simp [layout.reply.PREV] at this)
    fun r hr' _ hb => by
      by_cases hre : r = reply
      · subst hre
        exfalso
        have hn0 : r ≠ 0#u64 := ne0_of_heap h0 hr'
        rcases (hr hn0).2 with e0 | et
        · exact hb.tcb e0
        · have := hb.blk; rw [et] at this; exact hc.nrp this
      · exact hb.keep hX.2.1.toReplyInv0 hr' (g.r r hr' _ (by unfold LvRO; simp [layout.reply.TCB])
          fun hk => hre (Xr _ _ hk).1) bk)
  have Kk : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = e ∨ q = reply ∨ q = t) s s' :=
    LvK.ofLv g (fun y k hk => Or.inr (Or.inr (Xt y k hk).1)) (fun c k hk => (Xc c k hk).elim)
      (fun n k hk => (Xn n k hk).elim) (fun r hk => Or.inr (Or.inl (Xr r 0 hk).1))
  have lvE := LvM.ofNzX (NzX.ofLvK Kk
    (fun e' he' hE hs => by
      unfold LawfulStore.epState at hs ⊢
      rwa [kE e' (Or.inl he') fun h' => hE (Or.inl h')] at hs)
    (fun n hn hE hs => by
      unfold LawfulStore.epState at hs ⊢
      rwa [kE n (Or.inr hn) fun h' => hE (Or.inl h')] at hs)) Y Y' hz h0
  refine ⟨⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩, f, fun z hz hl => ?_, g.idle, ?_, VR', Y'⟩
  · by_cases hzt : z = t
    · subst hzt; exact LiveQ.tcb ht (Or.inl hrun)
    · exact lvE z (by rintro (h' | h' | h'); exact hz (Or.inl h'); exact hz (Or.inr h'); exact hzt h') hl
  · rw [g.idle]
    exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => by have := (Xt _ _ hk).2; simp at this

section frameN
variable {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {t e : U64} {W : List U64}

set_option maxHeartbeats 2000000 in
/-- (`SBW.frame` for an endpoint or a notification.) **An `SBW` step writes only the sender's `STATE` among the liveness words and keeps every other endpoint's /
notification's state word** (module docstring). -/
theorem SBW.frameN (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) (ht : t ∈ H.tcbs)
    (hW : ∀ w ∈ W, w ∈ H.tcbs) (hH : H e = some .ep ∨ H e = some .ntfn) {s' : S} (w : WritesIn st s s' (SBW st s t e W)) :
    LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc t 3328) s s' ∧
      ∀ e', (H e' = some .ep ∨ H e' = some .ntfn) → e' ≠ e → L.mem s' (epTSA e') = L.mem s (epTSA e') := by
  have hT := q.tcbs
  have hN := q.nodes _ q.cur
  have hta := hT t ht
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 hH
  obtain ⟨hP, hon, -⟩ := hEW.1 e heE
  have ha8 : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
  -- an `Ω` word
  have nO : ∀ a ∈ H.omega, ¬ SBW st s t e W a := by
    intro a ha hb
    have ho := q.omega a ha
    rcases hb with (⟨K, hK, e1⟩ | e1 | ⟨h0, -⟩) | (⟨y, hy, e1 | e1⟩ | e1 | e1)
    · exact out_ne_field ho ht hta (by omega) (congrArg UScalar.val e1).symm
    · exact out_ne_node ho q.cur hN ha8 (congrArg UScalar.val e1).symm
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact out_ne_field ho (hW y hy) (hT y (hW y hy)) (by simp [nextOff]) (congrArg UScalar.val e1).symm
    · rw [prevA_eq'] at e1
      exact out_ne_field ho (hW y hy) (hT y (hW y hy)) (by simp [prevOff]) (congrArg UScalar.val e1).symm
    · have v := congrArg UScalar.val e1; rw [epHeadA_val] at v
      rcases hEW.2.2.1 e heE a ha with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP] at v
      rcases hEW.2.2.1 e heE a ha with g | g <;> omega
  -- a liveness field other than the sender's `STATE`
  have nF : ∀ y ∈ H.tcbs, ∀ K : U64, LvO K.val → ¬ (y = t ∧ K.val = 3328) → ¬ SBW st s t e W (wa y K) := by
    intro y hy K hK hx hb
    have hKl := hK.lt.1
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · exact field_ne (hT y hy) hta hKl (by omega) (fun ey eK => hx ⟨ey, by unfold LvO at hK; omega⟩) e1
    · exact node_ne_field hN ha8 hy (hT y hy) hKl e1.symm
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact field_ne (hT y hy) (hT w' (hW w' hw)) hKl (by simp [nextOff])
        (fun _ eK => by unfold LvO at hK; simp [nextOff] at eK; omega) e1
    · rw [prevA_eq'] at e1
      exact field_ne (hT y hy) (hT w' (hW w' hw)) hKl (by simp [prevOff])
        (fun _ eK => by unfold LvO at hK; simp [prevOff] at eK; omega) e1
    · have v := congrArg UScalar.val e1; rw [field_val (hT y hy) hKl, epHeadA_val] at v
      rcases hP.disj y hy with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [field_val (hT y hy) hKl, epTSA_val hP] at v
      rcases hP.disj y hy with g | g <;> omega
  -- the idle and debug node words
  have nN : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → (o.val = 8 ∨ o.val = 88) → ¬ SBW st s t e W (L.nodeAt s c o) := by
    intro c hc o ho ho8 hb
    have hNc := q.nodes c hc
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · exact node_ne_field hNc ho ht hta (by omega) e1
    · exact node_ne_node hNc hN ho ha8 (fun _ => by rw [act_val]; omega) (congrArg UScalar.val e1)
    · exact h0 rfl
    · rw [nextA_eq'] at e1
      exact node_ne_field hNc ho (hW w' hw) (hT w' (hW w' hw)) (by simp [nextOff]) e1
    · rw [prevA_eq'] at e1
      exact node_ne_field hNc ho (hW w' hw) (hT w' (hW w' hw)) (by simp [prevOff]) e1
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hNc ho, epHeadA_val] at v
      rcases hon.1 c hc with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hNc ho, epTSA_val hP] at v
      rcases hon.1 c hc with g | g <;> omega
  refine ⟨⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK hx => w.mem_eq (C.al_t hy hK) (nF y hy K hK hx),
    fun c hc o hO _ => w.mem_eq (C.al_c hc hO) (nO _ (C.scO hc hO.lt.1 hO.lt.2)),
    fun n hn o hO _ => w.mem_eq (C.al_n hn hO) (nO _ (C.ntO hn hO)),
    fun r hr o hO _ => w.mem_eq (C.al_r hr hO) (nO _ (C.rpO hr hO.lt.1 hO.lt.2))⟩, fun e' he' hne => ?_⟩
  · unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
      (nN _ q.cur _ (by rw [idle8]; omega) (Or.inl idle8))
  · rw [nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned (q.nodes c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      (nN c hc _ (by rw [debug_val]; omega) (Or.inr debug_val))
  · have he'E : e' ∈ E := (hEW.2.2.2.2.2.2.2.1 e').2 he'
    obtain ⟨hP', hon', -⟩ := hEW.1 e' he'E
    have dj := hEW.2.1 e heE e' he'E (Ne.symm hne)
    refine w.mem_eq (ep_aligned hP').2 fun hb => ?_
    rcases hb with (⟨K', hK', e1⟩ | e1 | ⟨h0, -⟩) | (⟨w', hw, e1 | e1⟩ | e1 | e1)
    · have v := congrArg UScalar.val e1; rw [field_val hta (by omega), epTSA_val hP'] at v
      rcases hP'.disj t ht with g | g <;> omega
    · have v := congrArg UScalar.val e1; rw [nodeAt_val hN ha8, epTSA_val hP', act_val] at v
      rcases hon'.1 _ q.cur with g | g <;> omega
    · exact h0 rfl
    · exact (ep_ne_link hP' (Or.inr rfl) (hW w' hw) (hT w' (hW w' hw)) .Ep).1 e1
    · exact (ep_ne_link hP' (Or.inr rfl) (hW w' hw) (hT w' (hW w' hw)) .Ep).2 e1
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP', epHeadA_val] at v; omega
    · have v := congrArg UScalar.val e1; rw [epTSA_val hP', epTSA_val hP] at v; omega

/-- `SBW.kw8` for an endpoint or a notification. -/
theorem SBW.kw8N (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (ht : t ∈ H.tcbs)
    (hW : ∀ w ∈ W, w ∈ H.tcbs) (hH : H e = some .ep ∨ H e = some .ntfn) {s' : S} (w : WritesIn st s s' (SBW st s t e W)) :
    K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
  K8.Foot.d (K8.Foot.of w fun b hb => by
    rcases hb with (⟨K, hK, rfl⟩ | rfl | ⟨h0, -⟩) | hb
    · exact K8.kw_field ht (by omega) (by omega) (by omega)
    · exact K8.kw_node q.cur (by rw [act_val]; omega) (by rw [act_val]; omega)
    · exact absurd rfl h0
    · exact hb.kw8 hW (show e ∈ EH H from hH))

end frameN

end Fl4ProofsA64.P1.W7.R.ST
