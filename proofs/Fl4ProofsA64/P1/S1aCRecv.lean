/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c4): **the receive side** (`handle_recv`) to the S1a step post (frozen D4:
one theorem per kernel function, from per-state premises).

* **The blocking wait** (`wait_for_sender`): **`wait_for_sender.lvw`** (three segments, each by an existing frame:
  the thread's fields and `schedule_tcb` by MdbSendB's `SBW.frame` / `SBW.kw8`, the reply's `TCB` word by MdbLiveF's
  `LvF.wrR`, `ep_append` by `SBW.frame`) and **`wait_for_sender.dmE`** (a `DME {e, reply}` step to a `BlkOK` state);
  **`RpW.dmeK`** / **`SW.dme`**: a `DME E` step keeps the walk bundles when every object of `E` is named (S1aCDm2's
  `SysL.dfE`).
* **The notification side**: `SBW.frameN` / `SBW.kw8N` (the frames for a notification), **`maybe_return_sched_context.dmd`**,
  **`ntfn_wait.dmd`**, **`receive_signal.activeD`**, **`complete_signal.dmd`** and **`receive_signal.sw`**.
* **The endpoint side**: **`endpoint.ep_dequeue.sysLS`** (a sending endpoint's head dequeued), **`receive_from_sender.rpw`**
  (the transfer by MdbXferQ's `do_ipc_transfer.xjS`, `unblock_sporadic`, then the sender's `reply_push` / stop / wake),
  **`take_reply.sw`** (`cancel_ipc.dmdC` of the reply's thread) and **`receive_ipc.rpw`** (QueueIpc's
  `receive_ipc.inv_rp` walk); helpers `names_reply`, `XferSlots.keepCap`.
* **`cspace.lookup_cap.os`**: a looked-up cap is an `OS` slot's cap, typed by its `SlotTy`; **`syscall.handle_recv.s1a`**:
  `receive_ipc.rpw`, `receive_signal.sw` or the cap fault (`handle_fault.rpw`), closed by `S1aStepR2K.ofRpPost`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5); [J] `hvm` (the receiver is not in
`TS_RUNNING_VM`, contract §5's `nvm`); [J] `h3` (every heap notification's state is not `3`; producer: QueueEntryA's
`recvOK`, as QueueXferA's `handle_recv.bxiA`).
-/
import Fl4ProofsA64.P1.S1aCYield

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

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

/-- The liveness words `maybe_return_sched_context` may write: the thread's `SC`, its SC's `TCB`. -/
def MrX (t i : U64) : LvX := (LvX.tc t 3464).u (LvX.sc i 24)

set_option maxHeartbeats 16000000 in
/-- **`maybe_return_sched_context`'s frames** (QueueBlock's `maybe_return_sched_context.inv` walk): the thread's
`SC`, its SC's `TCB` (`LvF.wrT`, `LvF.wrC`) and `reschedule_required` (the action word, or a queue step). -/
theorem maybe_return_sched_context.lvw {s : S} (n t : U64) (h : BK s) (ht : t ∈ H.tcbs)
    (hout : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.actionW s ≠ t)
    (hidle : L.idleW s ≠ t) :
    notification.maybe_return_sched_context st s n t ⦃ s' =>
      LvF st H.tcbs Cs H.replies H.scs H.ntfns (MrX t (L.mem s (scA t))) s s' ∧
      K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have C := LvC.of_blk h
  have hta := q.tcbs t ht
  have ok0 : (ok s : Result S) ⦃ s' => LvF st H.tcbs Cs H.replies H.scs H.ntfns (MrX t (L.mem s (scA t))) s s' ∧
      K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ⦄ :=
    (WP.spec_ok _).2 ⟨(LvF.refl _ _).mono (LvF.none_le _), WritesIn.refl _ _⟩
  unfold notification.maybe_return_sched_context
  step with obj.Ntfn.sc.any as ⟨i, _⟩
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · exact ok0
  rename_i hb
  have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  split
  swap
  · exact ok0
  rename_i hii
  have hsc : L.mem s (scA t) = i := by rw [← ei1, hii]
  obtain ⟨hiS, -, -⟩ := hX.2.2.bound t ht (by rw [hsc]; exact hi0)
  rw [hsc] at hiS
  step with obj.Tcb.set_sc.wr as ⟨s1, e1⟩
  step with obj.Sc.set_tcb.wr as ⟨s2, e2⟩
  have key := unbind_state q hB hX hS hSg ht hout hidle hsc hi0
  rw [← e1, ← e2] at key
  obtain ⟨k1, kB, -, -, -, k5, -⟩ := key
  have hm := q.omega _ (hSg.sub _ (hX.1.fixW i hiS).1)
  have g12 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (MrX t (L.mem s (scA t))) s s2 := by
    rw [e2, e1, hsc]
    have g1 := LvF.wrT C ht (K0 := 3464#u64) (v := 0#u64) (by simp) (by simp) (j := 3464) (by simp)
    rw [← scA_eq] at g1
    exact g1.trans (LvF.wrC (C.wr _ _) hiS (o0 := layout.sc.TCB) (v := 0#u64) (by simp [layout.sc.TCB])
      (by simp [layout.sc.TCB]) (j := 24) (by simp [layout.sc.TCB]))
  have f12 : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s2 := by
    rw [e2, e1]
    exact ((writesIn_wr (scA_aligned hta)).trans (writesIn_wr hm.1)).mono fun b hb => by
      rcases hb with rfl | rfl
      · exact Or.inl (by rw [scA_eq]; exact K8.kw_field ht (by simp) (by simp) ⟨by simp, by simp, by simp, by simp, by simp⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inl (hX.1.fixW i hiS).1)))
  have C2 : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s2 := by
    rw [e2, e1]; exact (C.wr _ _).wr _ _
  step with sched.cur_thread.spec as ⟨t1, et1⟩
  step with tcb_eq.blk as ⟨b1, eb1⟩
  split
  · by_cases ha0 : L.actionW s2 = 0#u64
    · refine WP.spec_mono (sched.reschedule_required.resume s2 ha0) fun s3 e3 => ?_
      subst e3
      refine ⟨(g12.trans (LvF.wrNd C2 (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega)
        (by rw [act_val]; omega))).mono ⟨fun _ _ h => h.elim id (fun h => (h : False).elim), fun _ _ h => h.elim id (fun h => (h : False).elim),
          fun _ _ h => h.elim id (fun h => (h : False).elim), fun _ _ h => h.elim id (fun h => (h : False).elim)⟩, f12.trans ?_⟩
      exact K8.Foot.d (K8.foot_node (k1.nodes _ k1.cur) k1.cur (by rw [act_val]; omega) (by rw [act_val])
        (by rw [act_val]; omega))
    · have kB2 := kB (fun _ => ha0)
      refine WP.spec_mono (WP.spec_and (sched.reschedule_required.sch s2 Q R k1 kB2 k5)
        (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s2 k1)) ?_
      rintro s3 ⟨hh, f3⟩
      exact ⟨(g12.trans (LvF.of_fr C2 hh.1.fr)).mono ⟨fun _ _ h => h.elim id (fun h => (h : False).elim), fun _ _ h => h.elim id (fun h => (h : False).elim),
          fun _ _ h => h.elim id (fun h => (h : False).elim), fun _ _ h => h.elim id (fun h => (h : False).elim)⟩, f12.trans (K8.Foot.d f3)⟩
  · exact (WP.spec_ok _).2 ⟨g12, f12⟩

set_option maxHeartbeats 16000000 in
/-- **`maybe_return_sched_context` is a `DMD p` step** to a `BlkOK` state: it only drops liveness (the thread and its
SC, both live before). -/
theorem maybe_return_sched_context.dmd (p : U64) {s : S} (n t : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) (hlt : LiveQ st H Cs s t)
    (hout : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.actionW s ≠ t)
    (hidle : L.idleW s ≠ t) :
    notification.maybe_return_sched_context st s n t ⦃ s' => DMD st H Cs p s s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  refine WP.spec_mono (WP.spec_and (notification.maybe_return_sched_context.inv s n t Q R q hB hX hS hSg ht hout hidle)
    (maybe_return_sched_context.lvw n t h ht hout hidle)) ?_
  rintro s' ⟨⟨⟨Q', R', q'⟩, hB', hX', hS', hSg', -⟩, g, f⟩
  have Xt : ∀ y k, (MrX t (L.mem s (scA t))).t y k → y = t ∧ k = 3464 := fun y k hk => by
    simpa [MrX, LvX.u, LvX.tc, LvX.sc, LvX.none] using hk
  have Xc : ∀ c k, (MrX t (L.mem s (scA t))).c c k → c = L.mem s (scA t) ∧ k = 24 := fun c k hk => by
    simpa [MrX, LvX.u, LvX.tc, LvX.sc, LvX.none] using hk
  have Xn : ∀ c k, ¬ (MrX t (L.mem s (scA t))).n c k := fun c k hk => by simp [MrX, LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
  have Xr : ∀ c k, ¬ (MrX t (L.mem s (scA t))).r c k := fun c k hk => by simp [MrX, LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g fun y k hk => by
      obtain ⟨-, rfl⟩ := Xt y k hk; exact ⟨by omega, by omega, by omega⟩,
    Y.yld.lv hX.2.2.yt g (fun y k hk => by obtain ⟨-, rfl⟩ := Xt y k hk; omega)
      (fun c k hk => by obtain ⟨-, rfl⟩ := Xc c k hk; omega)⟩
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun c k hk => by obtain ⟨-, rfl⟩ := Xc c k hk; omega)
    Xr (BorK.of_lv g fun y k hk => by obtain ⟨-, rfl⟩ := Xt y k hk; omega)
  have K := LvK.ofLv (E := fun q => q = t ∨ q = L.mem s (scA t)) g (fun y k hk => Or.inl (Xt y k hk).1)
    (fun c k hk => Or.inr (Xc c k hk).1) (fun c k hk => (Xn c k hk).elim) (fun r hk => (Xr r 0 hk).elim)
  refine ⟨DMD.ofK h h0 Y Y' VR' (footD_es f) K (fun z hz => ?_) (EpM.ofK (ep_kept_kwd h f)) g.idle
    (g.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => hidle (Xt _ _ hk).1), ⟨⟨Q', R', q'⟩, hB', hX', hS', hSg'⟩⟩
  rcases hz with rfl | rfl
  · exact Or.inr (Or.inr hlt)
  · by_cases h0' : L.mem s (scA t) = 0#u64
    · exact Or.inr (Or.inl h0')
    · obtain ⟨hn, hntc, -⟩ := hX.2.2.bound t ht h0'
      exact Or.inr (Or.inr (LiveQ.sc hn (Or.inl (by rw [hntc]; exact ne0_of_heap h0 ht))))

set_option maxHeartbeats 16000000 in
/-- **The notification wait** (`receive_signal`'s blocking branch up to `ntfn_append`; QueueBlock's `ntfn_block`)
**is a `DMD n` step** to a `BlkOK` state (MdbSendQ's `send_block.sysS` route: `SBW.frameN`, `SndT.dmdE`). -/
theorem ntfn_wait.dmd {s : S} (t n : U64) (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hH : H n = some .ntfn) (hst0 : L.epState s n = 0#u64 ∨ L.epState s n = 1#u64) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_NTFN
      let s2 ← obj.Tcb.set_block_obj st t s1 n
      let s3 ← sched.schedule_tcb st s2 t
      notification.ntfn_append st s3 n t) ⦃ s4 => DMD st H Cs n s s4 ∧ (BK s4) ∧
        L.mem s4 (stA t) = sched.TS_BLOCKED_ON_NTFN ∧ L.idleW s4 = L.idleW s ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have C := LvC.of_blk h
  have ht := hc.mem
  have hta := q.tcbs t ht
  have hN := q.nodes _ q.cur
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have heE : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 n heE
  have hn : t ∉ EQ n := fun hm => hc.nb (hEW.2.2.2.1 n heE t hm).2.2
  have hW : ∀ w ∈ t :: EQ n, w ∈ H.tcbs := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact hq.mem w hw
  step with obj.Tcb.set_state.spec as ⟨s1, e1⟩
  step with obj.Tcb.set_block_obj.wr as ⟨s2, e2⟩
  have h1 : SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s1 Q R := by
    rw [e1]; exact blk_set_state q hc
  have h2 : SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∨ y = t} s2 Q R := by
    rw [e2]; exact inv_wr_fieldX (K := 3336#u64) h1 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  rw [stA_eq] at e1
  have w2 : WritesIn st s s2 (BlkFoot st s t 0#u64) := by
    rw [e2, e1]; exact blk_wr_field hta (blk_wr_field (K := 3328#u64) hta (WritesIn.refl _ _) (by simp)) (by simp)
  have v2 : L.mem s2 (stA t) = sched.TS_BLOCKED_ON_NTFN := by
    rw [e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1, stA_eq]
    exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  have b2 : L.mem s2 (blockA t) = n := by
    rw [e2]; exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  have a2 : L.actionW s2 = L.actionW s := by
    rw [e2, act_wr_field (h1.nodes _ h1.cur) ht hta (blockA_eq t) (by simp) (by simp),
      e1, act_wr_field hN ht hta rfl (by simp) (by simp)]
  have hbl : Blocked sched.TS_BLOCKED_ON_NTFN := Or.inr (Or.inr rfl)
  refine WP.spec_bind (sched.schedule_tcb.blk s2 t h2 (by rw [v2]; exact blocked_not_runnable hbl)) ?_
  rintro s3 ⟨h3, e3, hc3⟩
  obtain ⟨w3, a3, v3, b3, -, -⟩ := blk_sched h2 ht w2 a2 e3
  rw [v2] at v3; rw [b2] at b3
  obtain ⟨-, -, r3, -, r6⟩ := ts_vals
  obtain ⟨kf, -, -, ke⟩ := blkfoot_keep q hEW ht (fun h0 => absurd rfl h0) w3
  have hqe : L.epQ s3 n = L.epQ s n := by simp only [LawfulStore.epQ, (ke n heE).1, (ke n heE).2]
  have hq3 : QueueRel (L.mem s3) H.tcbs .Ep (L.epQ s3 n) (EQ n) :=
    ⟨hq.nodup, hq.mem, by rw [hqe]; exact hq.head, by rw [hqe]; exact hq.last, hq.seg.congr fun y hy =>
      ⟨kf y (hq.mem y hy) (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]) (fun _ => by simp [prevOff]),
       kf y (hq.mem y hy) (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff]) (fun _ => by simp [nextOff])⟩⟩
  refine WP.spec_mono (WP.spec_and (blk_tail (f := notification.ntfn_append st s3 n t) (r0 := 0#u64)
    (hidl := hc.ni) q hB hX hS hSg ht
    (Or.inr (Or.inr ⟨rfl, hH, rfl⟩)) hst0 h3 w3 a3 v3 b3 (fun h0 => absurd rfl h0)
    (fun h1 => absurd (v3.symm.trans h1) (by rw [r3, r6]; decide)) hc.old (fun h0 => absurd rfl h0) hc.ac
    (fun xs hE' hq' hn' => WP.spec_mono (WP.spec_and
      (notification.ntfn_append.rel s3 n t xs h3.tcbs hE' hq' ht hn')
      (notification.ntfn_append.foot s3 n t xs h3.tcbs hE' hq' ht hn'))
      fun s4 hh => ⟨hh.1.1, by rw [hh.1.2, ntfn_wait_val], hh.2⟩))
    (notification.ntfn_append.foot s3 n t (EQ n) q.tcbs hE hq3 ht hn)) ?_
  rintro s4 ⟨⟨h4, hB4, hX4, hS4, hSg4, ea4, ec4, v4, ei4⟩, w'⟩
  have w : WritesIn st s s4 (SBW st s t n (t :: EQ n)) := (w3.trans w').mono fun b hb => hb.elim Or.inl Or.inr
  obtain ⟨g, kE⟩ := SBW.frameN q C ht hW (Or.inr hH) w
  have f := SBW.kw8N q ht hW (Or.inr hH) w
  have VR' : ValidReplies st H s4 := ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
    (BorK.of_eq t hc.nrp fun z hz hzt => by
      rw [stA_eq]; exact g.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
  have T : SndT st H Cs (fun q => q = t) s s4 := SndT.ofLv h Y g (fun _ _ hk => ⟨hk.2, hk.1⟩) (fun _ _ e => e)
    (fun _ _ e => e) (fun _ _ e => (e : False).elim) f VR'
  have d : DMD st H Cs n s s4 := SndT.dmdE h h0 Y T
    (fun q hq => Or.inr (Or.inr (by rw [hq]; exact LiveQ.tcb ht (Or.inl hrun))))
    (fun e' he' hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE e' (Or.inl he') hne] at hs)
    (fun m hm hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE m (Or.inr hm) hne] at hs)
  exact ⟨d, ⟨⟨Q, R, h4⟩, hB4, hX4, hS4, hSg4⟩, v4, ei4⟩

set_option maxHeartbeats 16000000 in
/-- **`receive_signal` on an active notification is a `DMD n` step** to a `BlkOK` state (QueueRecv's
`receive_signal.ipc` walk: the badge register (`reg_badge.dmd`), the notification made idle (`LvF.wrE`, MdbRunQ's
`RQ.ofN`), `maybe_donate_sched_context.dmd`, the sporadic SC's `unblock_check` (`DMD.ofNSc`)). The receiver runs no
VCPU (contract §5's [J] `nvm`). -/
theorem receive_signal.activeD (hA : P0.ArchTotal ar) {s : S} (a : A) (t n : U64) (blocking : Bool) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hc : CanBlock st H.tcbs Ac s t)
    (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (hact : L.epState s n = 2#u64) (hrv : L.mem s (runVcpuA t) = 0#u64) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => DMD st H Cs n s s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hT := q.tcbs
  have hta := hT t ht
  have hN := q.nodes _ q.cur
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hH)
  obtain ⟨hE, -, -⟩ := hEW.1 n he
  unfold notification.receive_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  rw [if_neg (by rw [hv, hact, ntfn_idle_val]; decide), if_neg (by rw [hv, hact, ntfn_wait_val']; decide)]
  step with obj.Ntfn.badge.any as ⟨b1, _⟩
  refine WP.spec_bind (obj.Tcb.set_reg.badge s t b1 hta) fun s1 e1 => ?_
  subst e1
  obtain ⟨h1, hB1, hX1, hS1, hSg1⟩ := badge_all (v := b1) q hB hX hS hSg ht
  have bk1 : BK (L.wr s (wa t 256#u64) b1) := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have d1 : DMD st H Cs n s (L.wr s (wa t 256#u64) b1) := reg_badge.dmd (v := b1) h h0 Y VR ht
  have ha1 : Aligned (wa t 256#u64) := field_aligned hta (by simp) (by simp)
  have f1 : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 256) →
      L.mem (L.wr s (wa t 256#u64) b1) (wa y K) = L.mem s (wa y K) := fun y hy K hK hK8 hne =>
    L.mem_wr_ne ha1 (field_aligned (hT y hy) hK hK8)
      (fun e => field_ne hta (hT y hy) (by simp) hK (fun e' => by subst e'; exact fun h' => hne rfl h'.symm)
        (UScalar.eq_of_val_eq e))
  have ts1 : L.mem (L.wr s (wa t 256#u64) b1) (epTSA n) = L.mem s (epTSA n) :=
    L.mem_wr_ne ha1 (ep_aligned hE).2 (by
      rw [field_val hta (by simp), epTSA_val hE]; have := hE.disj t ht; simp; omega)
  have hact1 : L.epState (L.wr s (wa t 256#u64) b1) n = 2#u64 := by
    simp only [LawfulStore.epState]; rw [ts1]; exact hact
  have ei1 : L.idleW (L.wr s (wa t 256#u64) b1) = L.idleW s := d1.idle
  set s1 := L.wr s (wa t 256#u64) b1 with hs1
  refine WP.spec_bind (obj.Ntfn.set_state.val s1 n _) fun s2 e2 => ?_
  subst e2
  obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, o2, ea2, ei2, ec2⟩ := ntfn_idle_all h1 hB1 hX1 hS1 hSg1 hH hact1
  set s2 := L.wr s1 (epTSA n) ((L.mem s1 (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) with hs2
  have bk2 : BK s2 := ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩
  have d2 : DMD st H Cs n s1 s2 := DMD.ofNoneE bk1 h0 d1.sym d1.vr
    ((writesIn_wr (ep_aligned hE).2).mono fun b hb =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, Or.inr hH, Or.inr hb⟩)))))
    (LvF.wrE bk1 (Or.inr hH)) (RQ.ofN (Vc := ∅) (U := ∅) (ct := t) bk1 hH).ep
  have F : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      (y = t → K.val ≠ 256) → L.mem s2 (wa y K) = L.mem s (wa y K) :=
    fun y hy K hK hK8 h1' h2' h3' => (f2 y hy K hK hK8 h1' h2').trans (f1 y hy K hK hK8 h3')
  have iq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have st2 : L.mem s2 (stA t) = L.mem s (stA t) := by
    rw [stA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have ea2' : L.actionW s2 = L.actionW s := by
    rw [ea2, hs1, act_wr_field hN ht hta rfl (by simp) (by simp)]
  have sc2 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have hsA2 : L.mem s2 (scA t) = 0#u64 → ¬ Sch st s2 t := fun h0' hS2t => by
    have f21 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s2 (wa t K) = L.mem s1 (wa t K) := fun K a1 a2 a3 a4 => f2 t ht K a1 a2 a3 a4
    have hS1t : Sch st s1 t := Sch.of_eq
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      ea2 ei2 ec2 (by rw [stA_eq]; exact f21 _ (by simp) (by simp) (by simp) (by simp)) hS2t
    have hSt := Sch.wr_field q ht (by simp) (by simp) (by simp) ht hS1t
    rcases hSt with e | e | e | e | ⟨e1, e2⟩ | e
    · exact e hc.nq
    · exact e hc.nr
    · exact hc.na e
    · exact hc.ni e
    · exact hB.resume e1 (by rw [e2, ← sc2]; exact h0')
    · rcases e with e | e
      · exact hc.nb e
      · exact hc.nrp e
  refine WP.spec_bind (notification.maybe_donate_sched_context.dmd hA a t n bk2 h0 d2.sym d2.vr ht hn hH
    (by rw [iq2]; exact hc.nq) (by rw [iq2]; exact hc.nr) (by rw [ea2']; exact hc.na) (by rw [ei2, ei1]; exact hc.ni)
    (by rw [st2]; exact hrun) (ntfn_sc_ok hX2 hn hsA2)
    ((F t ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)).trans hrv)) ?_
  rintro ⟨s3, a1⟩ ⟨d3, bk3⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ := id bk3
  have D3 : DMD st H Cs n s s3 := d1.trans (d2.trans d3)
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => DMD st H Cs n s s' ∧ (BK s') ⦄ :=
    (WP.spec_ok _).2 ⟨D3, bk3⟩
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  step with sched.cur_sc.spec as ⟨c4, _⟩
  step with sc_ne.spec as ⟨b3⟩
  split
  · step with sporadic.sc_sporadic.spec as ⟨b2, eb2⟩
    split
    · rename_i hb2
      have hi1S : i1 ∈ H.scs := (hX3.2.2.bound t ht (by rw [← ei1]; exact (eb2 hb2).1)).1 |> fun h => by
        rw [← ei1] at h; exact h
      have hiA := hS3.spor i1 hi1S (eb2 hb2).2
      have hW : RefillsWF st s3 i1 (H.scBits i1) := hS3.wf hi1S hiA
      obtain ⟨hP, hz⟩ := hX3.1.sc _ hi1S
      have hN3 := h3.nodes _ h3.cur
      have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
      have hrep : Aligned (L.nodeA s3 layout.node.REPROGRAM) ∧ Outside (L.nodeA s3 layout.node.REPROGRAM) i1
          (H.scBits i1) :=
        ⟨nodeAt_aligned hN3 (by rw [rpv]; omega) (by rw [rpv]),
          node_out_place (fun b hb hin => hX3.1.scW _ hi1S b hb hin) h3.omega h3.cur hN3 (by rw [rpv]; omega)
            (by rw [rpv])⟩
      refine WP.spec_bind (WP.spec_and (sporadic.unblock_check.all s3 t i1 h3 hB3 hX3 hS3 hSg3 ht ei1 (eb2 hb2).1 hiA)
        (sporadic.unblock_check.fr hW hrep)) fun s5 hh => ?_
      obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, w5⟩ := hh
      refine (WP.spec_ok _).2 ⟨D3.trans (DMD.ofNSc bk3 h0 D3.sym D3.vr (w5.mono fun b hb => ?_)),
        ⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩⟩
      rcases hb with hr | e
      · have hv80 := hr.1
        exact NScW.ofSC hi1S hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
      · unfold LawfulStore.nodeA at e
        exact Or.inl ⟨L.cpu s3, h3.cur, layout.node.REPROGRAM, by rw [rpv]; omega, by rw [rpv], by rw [rpv]; omega,
          fun _ => by rw [rpv]; omega, e⟩
    · exact ok3
  · exact ok3

set_option maxHeartbeats 16000000 in
/-- **`complete_signal` is a `DMD n` step** to a `BlkOK` state (QueueIpc's `complete_signal.ipc` walk; the active
branch is `receive_signal.activeD`'s: the badge register (`reg_badge.dmd`), the notification made idle (`LvF.wrE`, MdbRunQ's
`RQ.ofN`), `maybe_donate_sched_context.dmd`, the sporadic SC's `unblock_check` (`DMD.ofNSc`)). The receiver runs no
VCPU (contract §5's [J] `nvm`). -/
theorem complete_signal.dmd (hA : P0.ArchTotal ar) {s : S} (a : A) (n t : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hc : CanBlock st H.tcbs Ac s t)
    (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (hrv : L.mem s (runVcpuA t) = 0#u64) :
    notification.complete_signal st ar s a n t ⦃ s' _ => DMD st H Cs n s s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hT := q.tcbs
  have hta := hT t ht
  have hN := q.nodes _ q.cur
  obtain ⟨E, EQ, hEW⟩ := q.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hH)
  obtain ⟨hE, -, -⟩ := hEW.1 n he
  have rf : (ok (s, a) : Result (S × A)) ⦃ s' _ => DMD st H Cs n s s' ∧ (BK s') ⦄ :=
    (WP.spec_ok _).2 ⟨DMD.refl n h h0 Y VR, h⟩
  unfold notification.complete_signal
  step with obj.Tcb.is_null.spec as ⟨b0, _⟩
  split
  · exact rf
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  split
  · exact rf
  rename_i hia
  have hact : L.epState s n = 2#u64 := by rw [← hv]; exact ntfn_active_ne hia
  step with obj.Ntfn.badge.any as ⟨b1, _⟩
  refine WP.spec_bind (obj.Tcb.set_reg.badge s t b1 hta) fun s1 e1 => ?_
  subst e1
  obtain ⟨h1, hB1, hX1, hS1, hSg1⟩ := badge_all (v := b1) q hB hX hS hSg ht
  have bk1 : BK (L.wr s (wa t 256#u64) b1) := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have d1 : DMD st H Cs n s (L.wr s (wa t 256#u64) b1) := reg_badge.dmd (v := b1) h h0 Y VR ht
  have ha1 : Aligned (wa t 256#u64) := field_aligned hta (by simp) (by simp)
  have f1 : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 256) →
      L.mem (L.wr s (wa t 256#u64) b1) (wa y K) = L.mem s (wa y K) := fun y hy K hK hK8 hne =>
    L.mem_wr_ne ha1 (field_aligned (hT y hy) hK hK8)
      (fun e => field_ne hta (hT y hy) (by simp) hK (fun e' => by subst e'; exact fun h' => hne rfl h'.symm)
        (UScalar.eq_of_val_eq e))
  have ts1 : L.mem (L.wr s (wa t 256#u64) b1) (epTSA n) = L.mem s (epTSA n) :=
    L.mem_wr_ne ha1 (ep_aligned hE).2 (by
      rw [field_val hta (by simp), epTSA_val hE]; have := hE.disj t ht; simp; omega)
  have hact1 : L.epState (L.wr s (wa t 256#u64) b1) n = 2#u64 := by
    simp only [LawfulStore.epState]; rw [ts1]; exact hact
  have ei1 : L.idleW (L.wr s (wa t 256#u64) b1) = L.idleW s := d1.idle
  set s1 := L.wr s (wa t 256#u64) b1 with hs1
  refine WP.spec_bind (obj.Ntfn.set_state.val s1 n _) fun s2 e2 => ?_
  subst e2
  obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, o2, ea2, ei2, ec2⟩ := ntfn_idle_all h1 hB1 hX1 hS1 hSg1 hH hact1
  set s2 := L.wr s1 (epTSA n) ((L.mem s1 (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) with hs2
  have bk2 : BK s2 := ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩
  have d2 : DMD st H Cs n s1 s2 := DMD.ofNoneE bk1 h0 d1.sym d1.vr
    ((writesIn_wr (ep_aligned hE).2).mono fun b hb =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, Or.inr hH, Or.inr hb⟩)))))
    (LvF.wrE bk1 (Or.inr hH)) (RQ.ofN (Vc := ∅) (U := ∅) (ct := t) bk1 hH).ep
  have F : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      (y = t → K.val ≠ 256) → L.mem s2 (wa y K) = L.mem s (wa y K) :=
    fun y hy K hK hK8 h1' h2' h3' => (f2 y hy K hK hK8 h1' h2').trans (f1 y hy K hK hK8 h3')
  have iq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have st2 : L.mem s2 (stA t) = L.mem s (stA t) := by
    rw [stA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have ea2' : L.actionW s2 = L.actionW s := by
    rw [ea2, hs1, act_wr_field hN ht hta rfl (by simp) (by simp)]
  have sc2 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have hsA2 : L.mem s2 (scA t) = 0#u64 → ¬ Sch st s2 t := fun h0' hS2t => by
    have f21 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s2 (wa t K) = L.mem s1 (wa t K) := fun K a1 a2 a3 a4 => f2 t ht K a1 a2 a3 a4
    have hS1t : Sch st s1 t := Sch.of_eq
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      ea2 ei2 ec2 (by rw [stA_eq]; exact f21 _ (by simp) (by simp) (by simp) (by simp)) hS2t
    have hSt := Sch.wr_field q ht (by simp) (by simp) (by simp) ht hS1t
    rcases hSt with e | e | e | e | ⟨e1, e2⟩ | e
    · exact e hc.nq
    · exact e hc.nr
    · exact hc.na e
    · exact hc.ni e
    · exact hB.resume e1 (by rw [e2, ← sc2]; exact h0')
    · rcases e with e | e
      · exact hc.nb e
      · exact hc.nrp e
  refine WP.spec_bind (notification.maybe_donate_sched_context.dmd hA a t n bk2 h0 d2.sym d2.vr ht hn hH
    (by rw [iq2]; exact hc.nq) (by rw [iq2]; exact hc.nr) (by rw [ea2']; exact hc.na) (by rw [ei2, ei1]; exact hc.ni)
    (by rw [st2]; exact hrun) (ntfn_sc_ok hX2 hn hsA2)
    ((F t ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)).trans hrv)) ?_
  rintro ⟨s3, a1⟩ ⟨d3, bk3⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ := id bk3
  have D3 : DMD st H Cs n s s3 := d1.trans (d2.trans d3)
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => DMD st H Cs n s s' ∧ (BK s') ⦄ :=
    (WP.spec_ok _).2 ⟨D3, bk3⟩
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  step with sporadic.sc_sporadic.spec as ⟨b2, eb2⟩
  split
  · rename_i hb2
    step with obj.Ntfn.sc.val as ⟨i2, _⟩
    split
    · step with sched.cur_sc.spec as ⟨c4, _⟩
      step with sc_ne.spec as ⟨b3⟩
      split
      · have hi1S : i1 ∈ H.scs := (hX3.2.2.bound t ht (by rw [← ei1]; exact (eb2 hb2).1)).1 |> fun h => by
          rw [← ei1] at h; exact h
        have hiA := hS3.spor i1 hi1S (eb2 hb2).2
        have hW : RefillsWF st s3 i1 (H.scBits i1) := hS3.wf hi1S hiA
        obtain ⟨hP, hz⟩ := hX3.1.sc _ hi1S
        have hN3 := h3.nodes _ h3.cur
        have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
        have hrep : Aligned (L.nodeA s3 layout.node.REPROGRAM) ∧ Outside (L.nodeA s3 layout.node.REPROGRAM) i1
            (H.scBits i1) :=
          ⟨nodeAt_aligned hN3 (by rw [rpv]; omega) (by rw [rpv]),
            node_out_place (fun b hb hin => hX3.1.scW _ hi1S b hb hin) h3.omega h3.cur hN3 (by rw [rpv]; omega)
              (by rw [rpv])⟩
        refine WP.spec_bind (WP.spec_and (sporadic.unblock_check.all s3 t i1 h3 hB3 hX3 hS3 hSg3 ht ei1 (eb2 hb2).1 hiA)
          (sporadic.unblock_check.fr hW hrep)) fun s5 hh => ?_
        obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, w5⟩ := hh
        refine (WP.spec_ok _).2 ⟨D3.trans (DMD.ofNSc bk3 h0 D3.sym D3.vr (w5.mono fun b hb => ?_)),
          ⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩⟩
        rcases hb with hr | e
        · have hv80 := hr.1
          exact NScW.ofSC hi1S hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
        · unfold LawfulStore.nodeA at e
          exact Or.inl ⟨L.cpu s3, h3.cur, layout.node.REPROGRAM, by rw [rpv]; omega, by rw [rpv], by rw [rpv]; omega,
            fun _ => by rw [rpv]; omega, e⟩
      · exact ok3
    · exact ok3
  · exact ok3

set_option maxHeartbeats 16000000 in
/-- **`receive_signal` keeps the walk bundle** (QueueRecv's `receive_signal.ipc` cases): the wait (`ntfn_wait.dmd`, the
notification named; then `maybe_return_sched_context.dmd`), the badge-only non-blocking branch (`reg_badge.dmd`), the
active notification (`receive_signal.activeD`). -/
theorem receive_signal.sw (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}
    {s0 s : S} (a : A) (t n : U64) (blocking : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hc : CanBlock st H.tcbs Ac s t)
    (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (h3 : L.epState s n ≠ 3#u64) (hrv : L.mem s (runVcpuA t) = 0#u64)
    (hpn : ∀ k, H n = some k → ¬ (ia ≤ n.val ∧ n.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) n k) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have h := W.1.blk
  have h0 := W.1.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hta := q.tcbs t ht
  by_cases e01 : L.epState s n = 0#u64 ∨ L.epState s n = 1#u64
  · have Kc : ∀ s4, (DMD st H Cs n s s4 ∧ (BK s4) ∧ L.mem s4 (stA t) = sched.TS_BLOCKED_ON_NTFN ∧
        L.idleW s4 = L.idleW s) → (do
          let s5 ← notification.maybe_return_sched_context st s4 n t
          ok (s5, a)) ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
      rintro s4 ⟨d4, b4, v4, ei4⟩
      have W4 := W.dmd I hc0 hks hpn d4 b4
      obtain ⟨⟨Q4, R4, q4⟩, -⟩ := id b4
      refine WP.spec_bind (maybe_return_sched_context.dmd 0#u64 n t b4 h0 W4.1.sym W4.1.sys.vr ht
        (LiveQ.tcb ht (Or.inl (by rw [v4]; simp [sched.TS_BLOCKED_ON_NTFN, sched.TS_INACTIVE])))
        (blocked_out q4 ht (by rw [v4]; exact blocked_not_runnable (Or.inr (Or.inr rfl))))
        (by rw [ei4]; exact hc.ni)) fun s5 hh => ?_
      simp only [WP.spec_ok, WP.uncurry'_pair]
      exact W4.dmd0 I hc0 hks hh.1 hh.2
    have BLK := WP.spec_bind (ntfn_wait.dmd t n h h0 W.1.sym W.1.sys.vr hc hrun hH e01) Kc
    simp only [Std.bind_assoc] at BLK
    have NB : (do let s1 ← obj.Tcb.set_reg st t s layout.reg.BADGE 0#u64; ok (s1, a)) ⦃ s' _ =>
        SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
      refine WP.spec_bind (obj.Tcb.set_reg.badge s t 0#u64 hta) ?_
      rintro s1 rfl
      simp only [WP.spec_ok, WP.uncurry'_pair]
      obtain ⟨k1, k2, k3, k4, k5⟩ := badge0_all q hB hX hS hSg ht
      exact W.dmd0 I hc0 hks (reg_badge.dmd (v := 0#u64) h h0 W.1.sym W.1.sys.vr ht) ⟨⟨Q, R, k1⟩, k2, k3, k4, k5⟩
    unfold notification.receive_signal
    step with obj.Ntfn.state.spec as ⟨v, hv⟩
    split
    · split
      · exact BLK
      · exact NB
    · split
      · split
        · exact BLK
        · exact NB
      · exfalso
        rename_i h1 h2
        clear BLK NB Kc
        rw [ntfn_idle_val] at h1; rw [ntfn_wait_val'] at h2
        rcases e01 with e0 | e0
        · exact h1 (hv.trans e0)
        · exact h2 (hv.trans e0)
  · have hact : L.epState s n = 2#u64 := by
      have := (L.mem s (epTSA n)).val
      push_neg at e01
      simp only [LawfulStore.epState] at e01 h3 ⊢
      apply UScalar.eq_of_val_eq
      have hb : (L.mem s (epTSA n) &&& 3#u64).val < 4 := by
        rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have e0 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 0 := fun e => e01.1 (UScalar.eq_of_val_eq e)
      have e1 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 1 := fun e => e01.2 (UScalar.eq_of_val_eq e)
      have e3 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq e)
      show (L.mem s (epTSA n) &&& 3#u64).val = 2
      omega
    refine WP.spec_mono (receive_signal.activeD hA a t n blocking h h0 W.1.sym W.1.sys.vr hc hrun hn hH hact hrv)
      fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    exact W.dmd I hc0 hks hpn hr.1 hr.2

section dq
set_option maxHeartbeats 2000000 in
/-- (`ep_dequeue.sysL` for a sending endpoint.) **The dequeue of a sending endpoint's head is a `DMD e` step keeping `SysL ∧ SymL`** (module docstring); the
receiver `hd` stays blocked on receive, with every TCB field off the endpoint-queue links kept. -/
theorem endpoint.ep_dequeue.sysLS {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot e : U64}
    {s : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep) (hst : L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k) :
    endpoint.ep_dequeue st s e (L.epQ s e).head ⦃ s1 =>
      SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 ∧ (BX {y | y ∈ (∅ : Set U64) ∨ y = (L.epQ s e).head}, s1) ∧
      SysPlace st H Cs H.frame Rp Nt OS s1 extra slot ∧ DMD st H Cs e s s1 ∧
      (∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s1 (wa y K) = L.mem s (wa y K)) ∧
      L.actionW s1 = L.actionW s ∧ L.curW s1 = L.curW s ∧ L.idleW s1 = L.idleW s ∧
      (∀ x ∈ H.omega, L.mem s1 x = L.mem s x) ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hT := q.tcbs
  obtain ⟨hdT, hbe, hds, -⟩ := ep_head q hH (Or.inl rfl) hst
  have hds := hds rfl
  set hd := (L.epQ s e).head with hhd
  have hbl : Blocked (L.mem s (stA hd)) := by rw [hds]; exact Or.inl rfl
  obtain ⟨xs, hE, hq, -, -, -⟩ := eps_list q (Or.inl hH)
  have hmem : hd ∈ xs := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil fun e' => (hT hd hdT).ne0 (by
      have e0 := (hq.empty_iff hT).2 e'
      rw [← hhd] at e0
      rw [e0]; rfl)
    have hy : y = hd := by rw [hhd, hq.head]; rfl
    rw [← hy]; exact List.mem_cons_self
  have hdq := endpoint.ep_dequeue.inv s hd Q R q hdT (by simp) hbl
  rw [hbe] at hdq
  refine WP.spec_mono (WP.spec_and hdq (endpoint.ep_dequeue.foot s e hd xs hT hE hq hmem)) ?_
  rintro s1 ⟨⟨h1, f1, o1, n1, k1, c1, nc1⟩, w1⟩
  have tm1 : TmFr st H.tcbs Cs H.ntfns s s1 := TmFr.mk0 ⟨k1,
    fun y hy K a b c => f1 y hy K (by omega) c (by omega) (by omega),
    fun c hc o ho => nc1 c hc o (by omega) (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩
  obtain ⟨hB1, hX1, hS1, hSg1, ea1, ec1, ei1⟩ := frame_bx q hB hX hS hSg f1 o1 n1 k1 tm1
  have b1 : BX {y | y ∈ (∅ : Set U64) ∨ y = hd}, s1 := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have g1 := LvF.of_dq C k1 c1 n1 nc1 f1 o1
  have VR := B.vr
  have M : EpM st H s s1 := epS_monoX h b1 fun y hy hb => by
    have es : L.mem s1 (stA y) = L.mem s (stA y) := by
      rw [stA_eq, f1 y hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]
    exact ⟨es, by rw [blockA_eq, f1 y hy _ (by simp) (by simp) (by simp) (by simp)], Set.notMem_empty _⟩
  have f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s1 :=
    WritesIn.mono w1 fun b hb => Or.inl (hb.kw8 hq.mem (show e ∈ EH H from Or.inl hH))
  have d : DMD st H Cs e s s1 := DMD.ofNoneE h B.ly.h0 Y VR f g1 M
  have k : OSKeep st OS s s1 := OSKeep.of_kwd7 P.os q hSg.sub hSA (fun _ he => he) (K8.FootD.to7 d.w)
  obtain ⟨B1, Y1⟩ := SysL.dfMDX P h hSA hp B d
  exact ⟨B1, Y1, b1, P.keepO k k1, d, f1, ea1, ec1, ei1, o1⟩

end dq

/-- A `Reply` cap names its reply object. -/
theorem names_reply {r : U64} {g : Bool} : NamesA (.Reply r g) r .reply := by
  have hp : physA (.Reply r g) = true := by
    have h := physA_eq (.Reply r g); simp only [objects.cap_is_physical] at h; exact (okinj h).symm
  have ep : ptrA (.Reply r g) = r := by
    have h := ptrA_eq (.Reply r g); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  refine ⟨⟨hp, rfl, rfl⟩, by rw [ep], ?_, by simp [kindA], by simp [KMatchA, kindA]⟩
  rw [ep]; have := Nat.one_le_two_pow (n := HKind.reply.bits); omega

/-- A transfer keeps every slot holding a cap that is neither `Null` nor an `Untyped`. -/
theorem XferSlots.keepCap {s r : S} (h : XferSlots st OS s r) {z : U64} (hz : z ∈ OS)
    (h0 : capA st s z ≠ .Null) (hu : ∀ p b i e, capA st s z ≠ .Untyped p b i e) : capA st r z = capA st s z := by
  rcases h with same | ⟨src, hs, dest, hd, ne, empty, -, turned, others⟩
  · exact same z hz
  · by_cases e1 : z = src
    · subst e1
      rcases turned with e | ⟨p, b, i, ee, i1, e2, -, -⟩
      · exact e
      · exact absurd e2 (hu p b i ee)
    · by_cases e2 : z = dest
      · subst e2; exact absurd empty h0
      · exact others z hz e1 e2

set_option maxHeartbeats 64000000 in
/-- **`receive_from_sender` from the walk bundle to the Reply-walk bundle** (one transfer): the sending endpoint's
head dequeued (`ep_dequeue.sysLS`), the message (MdbXferQ's `do_ipc_transfer.xjS`), `unblock_sporadic`, then the
sender's reply bookkeeping (MdbSendD's `reply_push.snd`: the reply named by its cap's slot, live after), its stop
(`TS_INACTIVE`) or its wake (`TS_RUNNING`, `possible_switch_to`) — QueueXferA's `receive_from_sender.ipcA` cases;
each tail a `DMD` step from the state after `unblock_sporadic` (MdbSendL's `SndT.dmd`). -/
theorem receive_from_sender.rpw (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A) (thread e reply : U64)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s0))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt')
    (hc : CanBlock st H.tcbs Ac s thread) (hrun : L.mem s (stA thread) ≠ sched.TS_INACTIVE)
    (hH : H e = some .ep) (hst1 : L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hr : reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hrc : reply ≠ 0#u64 → ∃ x ∈ OS, ∃ g, capA st s x = .Reply reply g)
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have R := W.1
  have h := R.blk
  have h0 := R.sys.ly.h0
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt' := by rw [R.ksb]; exact hvr
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have hT := q.tcbs
  have ht := hc.mem
  obtain ⟨hdT, hbe, hds, -⟩ := ep_head q hH (Or.inl rfl) hst1
  have hds := hds rfl
  set hd := (L.epQ s e).head with hhd
  have hdt : hd ≠ thread := fun e' => hc.nb (by rw [← e', hds]; exact Or.inl rfl)
  have hdi : L.idleW s ≠ hd := fun e' => hB.idleNB (by rw [e', hds]; exact Or.inl (Or.inl rfl))
  have hr' : reply ≠ 0#u64 → reply ∈ H.replies ∧ L.mem s (rTcbA reply) = 0#u64 := fun h0' => by
    obtain ⟨h1, h2⟩ := hr h0'
    exact ⟨h1, h2.resolve_right fun e' => hX.noref (hT _ ht) hc.nrp (fun e2 => hc.nb (Or.inr (Or.inl e2))) _ h1 e'⟩
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨qq, eq⟩
  subst eq
  refine WP.spec_bind (endpoint.ep_dequeue.sysLS P h hSA R.sys R.sym hH hst1 hp) ?_
  rintro s1 ⟨B1, Y1, b1, P1, d1, f1, ea1, -, ei1, o1⟩
  obtain ⟨k1, t1, v1⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr' hks' R.sys.ly.ksw P.core0 q hSg.sub
    (fun _ he => he) d1.w
  have ek1 : L.ksb s1 = L.ksb s := d1.w.1
  step with obj.Tcb.block_badge.any as ⟨badge, _⟩
  step with obj.Tcb.block_flags.any as ⟨flags, _⟩
  simp only [lift, Aeneas.Std.bind_ok]
  refine WP.spec_bind (ipc.do_ipc_transfer.xjS (Vc := Vc) hA a P1 hSA hTS (by rw [ek1]; exact hks')
    (by rw [ek1]; exact hvr') B1 Y1 b1 hdT ht) ?_
  rintro s2 ⟨J, c2, x2, S2⟩
  have ek2 : L.ksb s2 = L.ksb s := J.lv.ksb.trans ek1
  obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := id J.blk
  refine WP.spec_bind (WP.spec_and (WP.spec_and (endpoint.unblock_sporadic.snd (E := fun _ => False) hd J.blk J.sys.vr
    J.sym hdT) (endpoint.unblock_sporadic.all s2 hd q2 hB2 hX2 hS2 hSg2 hdT))
    (endpoint.unblock_sporadic.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s2 hd q2 hX2 hS2 hdT)) ?_
  rintro s3 ⟨⟨⟨T3, b3⟩, ⟨-, -, -, -, -, ea3, -, ei3, f3, r3⟩⟩, fk3⟩
  -- the step to `s3` (no liveness word written) and the bundle there
  have d3 : DMD st H Cs 0#u64 s2 s3 := SndT.dmd J.blk h0 J.sym T3 (fun _ hq => (hq : False).elim)
    (EpM.ofFootDX J.blk (Foot.d fk3))
  obtain ⟨B3, Y3⟩ := SysL.dfMDO P.heap P.os J.blk hSA (fun k hk => by rw [h0] at hk; cases hk) J.sys d3
  obtain ⟨k3, t3, v3⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [ek2]; exact hvr') (by rw [ek2]; exact hks')
    J.sys.ly.ksw P.core0 q2 hSg2.sub (fun _ he => he) d3.w
  have ek3 : L.ksb s3 = L.ksb s := d3.w.1.trans ek2
  have k03 : ∀ z ∈ OS, capA st s1 z = capA st s0 z := fun z hz => ((W.2.1.trans' k1).capA hz)
  -- the close from `s3`
  have fin : ∀ {s' : S} {p : U64}, DMD st H Cs p s3 s' → (BK s') →
      (∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s3 x) p k) → RpW st H Cs OS Vc ia ie Ac s0 s' := by
    intro s' p d b' hp3
    obtain ⟨⟨Q3, R3, q3⟩, -⟩ := id b3
    obtain ⟨S', Y'⟩ := SysL.dfMDO P.heap P.os b3 hSA hp3 B3 d
    obtain ⟨k', t', v'⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [ek3]; exact hvr') (by rw [ek3]; exact hks')
      B3.ly.ksw P.core0 q3 b3.2.2.2.2.sub (fun _ he => he) d.w
    exact ⟨S', Y', b', R.xc.trans ((XC.keep k1 t1).trans (c2.trans ((XC.keep k3 t3).trans (XC.keep k' t')))),
      R.xv.trans ((XV.keep v1 k1).trans (x2.trans ((XV.keep v3 k3).trans (XV.keep v' k')))),
      XferSlots.before k03 (S2.keep fun z hz => (k3.trans' k').capA hz)⟩
  -- facts at `s3`
  have F : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3392 → L.mem s3 (wa y K) = L.mem s (wa y K) :=
    fun y hy K h0' hK hK8 h1 h2' h9 => (f3 y hy K hK hK8).trans ((J.fr y hy K h0' hK hK8 h9).trans
      (f1 y hy K hK hK8 h1 h2'))
  have st3 : ∀ y ∈ H.tcbs, L.mem s3 (stA y) = L.mem s (stA y) := fun y hy => by
    rw [stA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have iq3 : ∀ y ∈ H.tcbs, L.mem s3 (inqA y) = L.mem s (inqA y) := fun y hy => by
    rw [inqA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ea : L.actionW s3 = L.actionW s := ea3.trans (J.act.trans ea1)
  have ei : L.idleW s3 = L.idleW s := ei3.trans (J.lv.idle.trans ei1)
  have hds3 : L.mem s3 (stA hd) = sched.TS_BLOCKED_ON_SEND := (st3 hd hdT).trans hds
  have rv3 : L.mem s3 (runVcpuA thread) = 0#u64 :=
    (F thread ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hRV.zero ht hvm)
  obtain ⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩ := id b3
  obtain ⟨dq, dr, da⟩ := blocked_out q3 hdT (by rw [hds3]; exact blocked_not_runnable (Or.inl rfl))
  have hXc : ExcT {y | y ∈ (∅ : Set U64) ∨ y = hd} hd := fun y hy => by simpa using hy
  have hx3 : hd ∈ {y | y ∈ (∅ : Set U64) ∨ y = hd} := Or.inr rfl
  have rt3 : ∀ r ∈ H.replies, L.mem s3 (rTcbA r) = L.mem s (rTcbA r) := fun r hr0 =>
    (r3 r hr0).trans ((J.lv.r r hr0 _ (by unfold LvRO; simp [layout.reply.TCB]) id).trans
      (o1 _ (hSg.sub _ (hX.1.tcbW hr0))))
  have sc3 : L.mem s3 (scA hd) = L.mem s (scA hd) := by
    rw [scA_eq]; exact F hd hdT _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hdA : L.mem s3 (scA hd) ≠ 0#u64 → L.mem s3 (scA hd) ∈ Ac := fun h0' => by
    rw [sc3] at h0' ⊢
    exact hB.sact hd hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hds]; exact Or.inl rfl)))))))
      h0'
  have hz3 : DbgTz st H.tcbs Cs s3 := XInv.dbg hX3
  have lhd : LiveQ st H Cs s3 hd := LiveQ.tcb hdT (Or.inl (by rw [hds3]; simp [sched.TS_BLOCKED_ON_SEND,
    sched.TS_INACTIVE]))
  have lth : LiveQ st H Cs s3 thread := LiveQ.tcb ht (Or.inl (by rw [st3 thread ht]; exact hrun))
  have n00 : ∀ k, H 0#u64 = some k → ∃ x ∈ OS, NamesA (capA st s3 x) 0#u64 k := fun k hk => by
    rw [h0] at hk; cases hk
  -- the tails
  have E1 : ∀ cd : Bool, reply ≠ 0#u64 → ipc.reply_push st ar s3 a hd thread reply cd ⦃ s' _ =>
      RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := fun cd hne => by
    obtain ⟨hrR, hrz⟩ := hr' hne
    obtain ⟨x, hx, g, hxc⟩ := hrc hne
    have hcap3 : capA st s3 x = .Reply reply g := by
      have e1 : capA st s1 x = .Reply reply g := (k1.capA hx).trans hxc
      have e2 : capA st s2 x = .Reply reply g := (S2.keepCap hx (by rw [e1]; exact fun h => by cases h)
        (fun p b i ee => by rw [e1]; exact fun h => by cases h)).trans e1
      exact (k3.capA hx).trans e2
    refine WP.spec_mono (WP.spec_and (ipc.reply_push.snd hA a hd thread reply cd b3 B3.vr Y3 hXc (Or.inl hx3) hdT dq dr
      da (by rw [ei]; exact hdi) (by rw [hds3]; exact send_ne) hrR hne (by rw [rt3 _ hrR]; exact hrz) ht (Ne.symm hdt)
      (by rw [iq3 _ ht]; exact hc.nq) (by rw [iq3 _ ht]; exact hc.nr) (by rw [ea]; exact hc.na)
      (by rw [ei]; exact hc.ni) hdA rv3)
      (ipc.reply_push.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s3 a hd thread reply cd q3 hXc
        (Or.inl hx3) hB3 hX3 hS3 hSg3 hdT dq dr da (by rw [ei]; exact hdi) (by rw [hds3]; exact send_ne) hrR hne
        (by rw [rt3 _ hrR]; exact hrz) ht hdA rv3)) ?_
    rintro ⟨s', a'⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨⟨T', b', -, -⟩, fk⟩ := hh
    refine fin (p := reply) (SndT.dmd b3 h0 Y3 T' (fun z hz => ?_) (EpM.ofFootDX b3 fk)) b' (fun k hk => ?_)
    · rcases hz with e' | e' | e' | e' | hz
      · exact Or.inl e'
      · rw [e']; exact Or.inr (Or.inr lhd)
      · rw [e']; exact Or.inr (Or.inr lth)
      · rw [e']
        by_cases h0' : L.mem s3 (scA hd) = 0#u64
        · exact Or.inr (Or.inl h0')
        · obtain ⟨hn, hntc, -⟩ := hX3.2.2.bound hd hdT h0'
          exact Or.inr (Or.inr (LiveQ.sc hn (Or.inl (by rw [hntc]; exact ne0_of_heap h0 hdT))))
      · exact (DbgIT.live hz3 hz).elim (fun e0 => Or.inr (Or.inl e0)) (fun l => Or.inr (Or.inr l))
    · have e : H reply = some .reply := hrR
      rw [e] at hk; cases hk
      exact ⟨x, hx, by rw [hcap3]; exact names_reply⟩
  have E1' : ∀ ftype : U64, reply ≠ 0#u64 → (do
      let i3 ← obj.Tcb.sc st hd s3
      let can_donate ← if (i3 != 0#u64) = true then ok (ftype != fl4_abi.consts.fault.Timeout) else ok false
      ipc.reply_push st ar s3 a hd thread reply can_donate) ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    intro ftype hne
    step with obj.Tcb.sc.spec as ⟨i3, _⟩
    split <;> (try simp only [Aeneas.Std.bind_ok]) <;> exact E1 _ hne
  have E2 : (do
      let s4 ← sched.set_thread_state st s3 hd sched.TS_INACTIVE
      ok (s4, a)) ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.snd hd _ b3 B3.vr Y3 hdT
      (by rw [hds3]; exact send_ne.1))
      (sts_all s3 hd _ Q3 R3 q3 hB3 hX3 hS3 hSg3 hdT not_blocked_inactive inactive_ne
      (Or.inl hx3) (hX3.noref (q3.tcbs _ hdT) (by rw [hds3]; exact send_ne.1) (by rw [hds3]; exact send_ne.2))
      ⟨fun c hc' p hp hm => absurd hm (q3.notQ hdT dq hc' hp),
        fun c hc' hm => absurd hm (q3.notR hdT dr hc'), fun e' => absurd e' da⟩))
      (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 hd _ q3 hdT))
      fun s4 hh => ?_
    obtain ⟨⟨⟨T4, -⟩, h4, hB4, hX4, hS4, hSg4, -, -⟩, fk4⟩ := hh
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact fin (p := 0#u64) (SndT.dmd b3 h0 Y3 T4 (fun z hz => by rw [hz]; exact Or.inr (Or.inr lhd))
      (EpM.ofFootDX b3 (Foot.d fk4))) ⟨⟨Q3, R3, h4.congrX empty_congr'⟩, hB4, hX4, hS4, hSg4⟩ n00
  have E3 : (do
      let s4 ← sched.set_thread_state st s3 hd sched.TS_RUNNING
      let s5 ← sched.possible_switch_to st s4 hd
      ok (s5, a)) ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.snd hd _ b3 B3.vr Y3 hdT
      (by rw [hds3]; exact send_ne.1))
      (sts_all s3 hd _ Q3 R3 q3 hB3 hX3 hS3 hSg3 hdT not_blocked_running running_ne
      (Or.inl hx3) (hX3.noref (q3.tcbs _ hdT) (by rw [hds3]; exact send_ne.1) (by rw [hds3]; exact send_ne.2))
      ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩))
      (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 hd _ q3 hdT))
      fun s4 hh => ?_
    obtain ⟨⟨⟨T4, e4⟩, h4, hB4, hX4, hS4, hSg4, -, k4⟩, fk4⟩ := hh
    have h4' := h4.congrX empty_congr'
    have b4 : BK s4 := ⟨⟨Q3, R3, h4'⟩, hB4, hX4, hS4, hSg4⟩
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.snd (E := fun q => q = hd) hd b4 T4.vr T4.sym hdT
      (by rw [e4]; exact runnable_running) (fun h0' => by rw [k4.scf hdT] at h0' ⊢; exact hdA h0'))
      (sched.possible_switch_to.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 hd h4' hdT))
      fun s5 hh => ?_
    obtain ⟨⟨T5, b5⟩, fk5⟩ := hh
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact fin (p := 0#u64) (SndT.dmd b3 h0 Y3 (T4.trans T5) (fun z hz => by rw [hz]; exact Or.inr (Or.inr lhd))
      (EpM.ofFootDX b3 ((Foot.d fk4).trans (Foot.d fk5)))) b5 n00
  step with obj.Tcb.fault_type.any as ⟨ftype⟩
  repeat' split
  all_goals first
    | exact E2
    | exact E3
    | (rename_i hh; exact E1' ftype (by simpa using hh))

set_option maxHeartbeats 8000000 in
/-- **`take_reply` keeps the walk bundle**: a reply naming another thread has it taken off (`cancel_ipc.dmdC`, a
`DMD i` step; `i` named, live as blocked on the reply or a receive); the returned reply is null or the cap's. -/
theorem take_reply.sw {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64} {s0 s : S} (a : A) (t : U64)
    (rc : capability.Cap) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hcap : ∀ p g, rc = .Reply p g → p ∈ H.replies) :
    endpoint.take_reply st ar s a t rc ⦃ r s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧
      (r = 0#u64 ∨ ∃ g, rc = .Reply r g) ⦄ := by
  have h := W.1.blk
  have h0 := W.1.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold endpoint.take_reply
  split
  case h_5 p g =>
    have hp := hcap p g rfl
    step with obj.Reply.tcb.blk as ⟨i, ei⟩
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 ⟨W, Or.inr ⟨g, rfl⟩⟩
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with tcb_ne.blk as ⟨b1, eb1⟩
    split
    · obtain ⟨-, hiT, -, hist⟩ := hX.2.1.back p hp (by rw [← ei]; exact hi0)
      rw [← ei] at hiT hist
      have hna : L.actionW s ≠ i := fun ea => by
        have := (q.actOK (ea ▸ hiT)).1
        rw [ea] at this
        rcases hist with e | e <;> rw [e] at this
        · exact not_runnable_reply this
        · exact blocked_not_runnable (Or.inr (Or.inl rfl)) this
      refine WP.spec_bind (ipc.cancel_ipc.dmdC a i h hiT h0 W.1.sys.vr W.1.sym hna) ?_
      rintro ⟨s1, a1⟩ ⟨b1', -, d1, -⟩
      try simp only [WP.uncurry'_pair]
      refine (WP.spec_ok _).2 ⟨W.dmd I hc0 hks (fun k hk hia => ?_) d1 b1', Or.inr ⟨g, rfl⟩⟩
      have hiH : H i = some .tcb := hiT
      rw [hiH] at hk; cases hk
      exact W.1.sys.ln i .tcb hiH (LiveQ.tcb hiT (Or.inl (by
        rcases hist with e | e <;> rw [e] <;> simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_BLOCKED_ON_RECV,
          sched.TS_INACTIVE]))) hia
    · exact (WP.spec_ok _).2 ⟨W, Or.inr ⟨g, rfl⟩⟩
  all_goals exact (WP.spec_ok _).2 ⟨W, Or.inl rfl⟩

set_option maxHeartbeats 64000000 in
/-- **`receive_ipc` from the walk bundle to the Reply-walk bundle** (QueueIpc's `receive_ipc.inv_rp` walk):
`take_reply.sw`; the active bound notification (`complete_signal.dmd`, the notification named: live by its bound
thread); the bound notification's SC going back (`maybe_return_sched_context.dmd`); on an idle or receiving
endpoint the wait (`wait_for_sender.dmE`, the endpoint and the reply named by their caps) or the poll's badge
(`reg_badge.dmd`); on a sending one `receive_from_sender.rpw`. The facts `receive_from_sender.rpw` takes at its start
come from `take_reply.inv`/`.stt`, `maybe_return_sched_context.inv`, `RecvPre.rvi` (the existing [J] `RunVcpuInv`)
and the walk's `OSKeep` (the caps). -/
theorem receive_ipc.rpw (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A) (t : U64)
    (cap : capability.Cap) (blocking : Bool) (rc : capability.Cap) (e : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hptr : capability.Cap.ptr cap = ok e) (hH : H e = some .ep)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hcap : ∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g')
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) :
    endpoint.receive_ipc st ar s a t cap blocking rc ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have h := W.1.blk
  have h0 := W.1.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have ht := hc.mem
  have hta := q.tcbs t ht
  have hcR : ∀ p g, rc = .Reply p g → p ∈ H.replies := fun p g e => (hcap p g e).1
  have keepC : ∀ {s' : S}, SW st H Cs OS Vc ia ie Ac s0 s' → ∀ z ∈ OS, capA st s' z = capA st s z :=
    fun W' z hz => (W'.2.1.capA hz).trans (W.2.1.capA hz).symm
  unfold endpoint.receive_ipc
  rw [hptr]
  simp only [Aeneas.Std.bind_ok]
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (endpoint.take_reply.inv ar s a t rc Q R q hB hX hS hSg hc hcR)
    (take_reply.sw a t rc I hc0 hks W hcR)) (endpoint.take_reply.stt ar s a t rc Q R q hB hX hSg hc hcR))) ?_
  rintro ⟨reply, s1, a1⟩ ⟨eq1, ⟨⟨h1, hB1, hX1, hS1, hSg1, hc1, hi1, hr1, kb1, ib1⟩, W1, rret⟩, st1⟩
  try simp only [WP.uncurry'_pair]
  have b1 : BK s1 := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have hrun1 : L.mem s1 (stA t) ≠ sched.TS_INACTIVE := by rw [st1]; exact hrun
  -- the end on the endpoint
  have tail : ∀ (s2 : S) (a2 : A), SW st H Cs OS Vc ia ie Ac s0 s2 → CanBlock st H.tcbs Ac s2 t →
      L.mem s2 (stA t) = L.mem s (stA t) → RecvPre st ar s a t rc s2 →
      (reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s2 (rTcbA reply) = 0#u64 ∨ L.mem s2 (rTcbA reply) = t)) →
      (do
        let st0 ← obj.Ep.state st e s2
        if st0 = obj.EP_IDLE then do
          let s3 ← endpoint.wait_for_sender st s2 t e blocking reply
          ok (s3, a2)
        else if st0 = obj.EP_RECV then do
          let s3 ← endpoint.wait_for_sender st s2 t e blocking reply
          ok (s3, a2)
        else endpoint.receive_from_sender st ar s2 a2 t e reply) ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    intro s2 a2 W2 hc2 st2 rp2 hr2
    have b2 := W2.1.blk
    obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := id b2
    have hrun2 : L.mem s2 (stA t) ≠ sched.TS_INACTIVE := by rw [st2]; exact hrun
    have hp2 : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s2 x) e k := fun k hk => by
      obtain ⟨x, hx, hn⟩ := hp k hk
      exact ⟨x, hx, by rw [keepC W2 x hx]; exact hn⟩
    have hrn2 : ∀ k, H reply = some k → ∃ x ∈ OS, NamesA (capA st s2 x) reply k := fun k hk => by
      rcases rret with e0 | ⟨g, eg⟩
      · rw [e0, h0] at hk; cases hk
      · obtain ⟨hR, x, hx, g', hx'⟩ := hcap reply g eg
        have hR' : H reply = some .reply := hR
        rw [hR'] at hk; cases hk
        exact ⟨x, hx, by rw [keepC W2 x hx, hx']; exact names_reply⟩
    have hrc2 : reply ≠ 0#u64 → ∃ x ∈ OS, ∃ g, capA st s2 x = .Reply reply g := fun hne => by
      rcases rret with e0 | ⟨g, eg⟩
      · exact absurd e0 hne
      · obtain ⟨-, x, hx, g', hx'⟩ := hcap reply g eg
        exact ⟨x, hx, g', by rw [keepC W2 x hx, hx']⟩
    have WF : (L.epState s2 e = 0#u64 ∨ L.epState s2 e = 2#u64) → (do
        let s3 ← endpoint.wait_for_sender st s2 t e blocking reply
        ok (s3, a2)) ⦃ s' _ => RpW st H Cs OS Vc ia ie Ac s0 s' ⦄ := fun hst0 => by
      cases blocking
      · have NB : endpoint.wait_for_sender st s2 t e false reply ⦃ s3 => SW st H Cs OS Vc ia ie Ac s0 s3 ⦄ := by
          unfold endpoint.wait_for_sender
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine WP.spec_mono (obj.Tcb.set_reg.badge s2 t 0#u64 hta) ?_
          rintro s3 rfl
          obtain ⟨k1, k2, k3, k4, k5⟩ := badge0_all q2 hB2 hX2 hS2 hSg2 ht
          exact W2.dmd0 I hc0 hks (reg_badge.dmd (v := 0#u64) b2 h0 W2.1.sym W2.1.sys.vr ht)
            ⟨⟨Q2, R2, k1⟩, k2, k3, k4, k5⟩
        refine WP.spec_bind NB fun s3 W3 => ?_
        exact (WP.spec_ok _).2 W3.1
      · refine WP.spec_bind (wait_for_sender.dmE t e reply b2 h0 W2.1.sym W2.1.sys.vr hc2 hrun2 hH hst0 hr2)
          fun s3 hh => ?_
        refine (WP.spec_ok _).2 (W2.dme I hc0 hks (fun q k hq hk => ?_) hh.2 hh.1).1
        rcases hq with rfl | rfl
        · exact hp2 k hk
        · exact hrn2 k hk
    step with obj.Ep.state.spec as ⟨v, hv⟩
    split
    · rename_i h00
      exact WF (Or.inl (by rw [← hv, h00, ep_idle_val]))
    · split
      · rename_i _ h00
        exact WF (Or.inr (by rw [← hv, h00, ep_recv_val']))
      · rename_i h01 h02
        have hst1 : L.epState s2 e = 1#u64 := by
          rcases ep_state3 q2 hH with e0 | e0 | e0
          · exact absurd (by rw [hv, e0, ep_idle_val]) h01
          · exact e0
          · exact absurd (by rw [hv, e0, ep_recv_val']) h02
        exact receive_from_sender.rpw hA a2 t e reply Pz W2 I.del.sca I.ts hks I.del.vr hc2 hrun2 hH hst1 hp2
          hr2 hrc2 (RecvPre.rvi Q R q hB hX hS hSg hc hcR hRV rp2) (by rw [st2]; exact hvm)
  -- the bound notification's SC
  have mid : ∀ (i : U64), (if blocking then notification.maybe_return_sched_context st s1 i t else ok s1)
      ⦃ s2 => SW st H Cs OS Vc ia ie Ac s0 s2 ∧ CanBlock st H.tcbs Ac s2 t ∧ L.mem s2 (stA t) = L.mem s (stA t) ∧
        RecvPre st ar s a t rc s2 ∧
        (reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s2 (rTcbA reply) = 0#u64 ∨ L.mem s2 (rTcbA reply) = t)) ⦄ := by
    intro i
    split
    · refine WP.spec_mono (spec_eq' (WP.spec_and (maybe_return_sched_context.dmd 0#u64 i t b1 h0 W1.1.sym
        W1.1.sys.vr ht (LiveQ.tcb ht (Or.inl hrun1)) ⟨hc1.nq, hc1.nr, hc1.na⟩ (by rw [hi1]; exact hc.ni))
        (notification.maybe_return_sched_context.inv s1 i t Q R h1 hB1 hX1 hS1 hSg1 ht
          ⟨hc1.nq, hc1.nr, hc1.na⟩ (by rw [hi1]; exact hc.ni)))) fun s2 ⟨eq2, ⟨d2, b2⟩, hh⟩ => ?_
      obtain ⟨-, -, -, -, -, q2, st2, na2, ii2, rt2, -, -, sc2⟩ := hh
      refine ⟨W1.dmd0 I hc0 hks d2 b2, hc1.mrsc q2 st2 na2 ii2 sc2, st2.trans st1,
        ⟨reply, s1, a1, eq1, Or.inr ⟨i, eq2⟩⟩, fun hn => ?_⟩
      obtain ⟨r1, r2⟩ := hr1 hn
      rw [rt2 _ r1]; exact ⟨r1, r2⟩
    · exact (WP.spec_ok _).2 ⟨W1, hc1, st1, ⟨reply, s1, a1, eq1, Or.inl rfl⟩, hr1⟩
  step with obj.Tcb.bound_ntfn.val as ⟨i, ei⟩
  split
  · rename_i hi0
    step with obj.Ntfn.state.spec as ⟨v1, hv1⟩
    split
    · have hn0' : L.mem s1 (boundA t) ≠ 0#u64 := by rw [← ei]; exact bne_ne hi0
      have hn : i ∈ H.ntfns := by rw [ei]; exact hX1.2.2.bnd t ht hn0'
      have hHn : H i = some .ntfn := hn
      have bt : L.mem s1 (ntfnBtA i) = t := by rw [ei]; exact hX1.2.2.bs.tb t ht hn0'
      have hRV1 : RunVcpuInv st H.tcbs s1 := RecvPre.rvi Q R q hB hX hS hSg hc hcR hRV ⟨reply, s1, a1, eq1, Or.inl rfl⟩
      refine WP.spec_mono (complete_signal.dmd hA a1 i t b1 h0 W1.1.sym W1.1.sys.vr hc1 hrun1 hn hHn
        (hRV1.zero ht (by rw [st1]; exact hvm))) ?_
      rintro ⟨s3, a3⟩ hr
      simp only [WP.uncurry'_pair] at hr ⊢
      obtain ⟨d3, b3⟩ := hr
      refine (W1.dmd I hc0 hks (fun k hk hia => ?_) d3 b3).1
      rw [hHn] at hk; cases hk
      exact W1.1.sys.ln i .ntfn hHn (LiveQ.ntfn hHn (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 ht)))) hia
    · refine WP.spec_bind (mid i) ?_
      rintro s2 ⟨W2, hc2, st2, rp2, hr2⟩
      exact tail s2 a1 W2 hc2 st2 rp2 hr2
  · try simp only [Aeneas.Std.bind_ok]
    exact tail s1 a1 W1 hc1 st1 ⟨reply, s1, a1, eq1, Or.inl rfl⟩ hr1

/-- **A looked-up cap is an `OS` slot's cap, typed** (MdbIrqH's `cspace.lookup_slot.cov`, the slot's `SlotTy`). -/
theorem cspace.lookup_cap.os {s : S} (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s) {t : U64}
    (ht : t ∈ OS) (cptr : U64) :
    cspace.lookup_cap st s t cptr ⦃ r => ∀ c, r = .Ok c →
      ∃ x ∈ OS, capA st s x = c ∧ CapTyped H H.replies H.ntfns c ⦄ := by
  unfold cspace.lookup_cap
  refine WP.spec_bind (cspace.lookup_slot.cov hT ht cptr) fun r hr => ?_
  rcases r with r1 | lf
  · obtain ⟨hin, -⟩ := hr r1 rfl
    simp only
    rw [capA_eq, bind_ok]
    exact (WP.spec_ok _).2 fun c e => by cases e; exact ⟨r1.slot, hin, rfl, (hT _ hin).capTy.1.1⟩
  · exact (WP.spec_ok _).2 fun c e => by cases e

section top
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

set_option maxHeartbeats 64000000 in
/-- **`handle_recv` keeps the S1a step post** (QueueXferA's `handle_recv.bxiA` cases): the caps looked up are `OS`
slots' caps, typed (`cspace.lookup_cap.os`), so the endpoint, notification and reply they name are named;
`receive_ipc.rpw`, `receive_signal.sw`, the cap faults (`handle_fault.rpw`), closed by `S1aStepR2K.ofRpPost`.
Per-state facts: the current thread can block and is not inactive, its placement `Pz`, the existing [J]
`RunVcpuInv` and `nvm` (contract §5), and the notification states (the existing [J] of QueueEntryA's `recvOK`,
as `handle_recv.bxiA`'s `h3`). -/
theorem syscall.handle_recv.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (blk rep : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (h3 : ∀ n ∈ H.ntfns, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have hc0 := Pz.core0
  have W : SW st H Cs OS Vc ia ie Ac s s := SW.start B Y h
  have ht := hc.mem
  have hcO : L.curW s ∈ OS := by have := I.ts _ ht 0#u64 (by simp); rwa [slotIdx0] at this
  have fin : ∀ {r : S × A}, RpW st H Cs OS Vc ia ie Ac s r.1 → S1aStepR2K st Cs Ub Kt KLv ia ie n r.1 :=
    fun P => S1aStepR2K.ofRpPost I P.post C Df R sep KC
  have CF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := fun cptr lf => by
    unfold syscall.cap_fault_recv
    step with sched.cur_thread.spec as ⟨t1, e1⟩
    have e1' : t1 = L.curW s := e1
    subst e1'
    exact faults.handle_fault.s1a hA a _ _ I B Y h hks Pz hc hrun hRV C Df R sep KC
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    (WP.spec_ok _).2 (fin (r := (s, a)) W.1)
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∃ x ∈ OS, NamesA (capA st s x) e .ep) →
      (∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g') →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    fun c rc e hp hH hn hr => WP.spec_mono (receive_ipc.rpw hA a _ c blk rc e I hc0 hks Pz W hc hrun hp hH
      (fun k hk => by rw [hH] at hk; cases hk; exact hn) hr hRV hvm) fun r hh => fin hh
  have RS : ∀ p, p ∈ H.ntfns → H p = some .ntfn → (∃ x ∈ OS, NamesA (capA st s x) p .ntfn) →
      notification.receive_signal st ar s a (L.curW s) p blk ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    fun p hn hH hx => WP.spec_mono (receive_signal.sw hA a _ p blk I hc0 hks W hc hrun hn hH (h3 p hn)
      (hRV.zero ht hvm) (fun k hk _ => by rw [hH] at hk; cases hk; exact hx)) fun r hh => fin hh.1
  have hlk := cspace.lookup_cap.os (s := s) Pz.ty hcO
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (hlk cptr) fun r hr => ?_
  split
  · rename_i c
    obtain ⟨xc, hxc, exc, hct⟩ := hr c rfl
    split
    all_goals first | exact CF _ _ | skip
    · -- an endpoint cap
      rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ep := ⟨xc, hxc, by rw [exc]; exact names_ep⟩
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (hlk rptr) fun r1 hr1 => ?_
          split
          · rename_i c1
            obtain ⟨x1, hx1, ex1, hct1⟩ := hr1 c1 rfl
            split
            all_goals first | exact CF _ _ | skip
            exact RI _ _ p rfl hpH hn (fun q g e => ⟨hct1.2.2 q g e, x1, hx1, g, by rw [ex1, e]⟩)
          · split
            all_goals first | exact ok0 | exact CF _ _
        · exact RI _ _ p rfl hpH hn (fun q g e => by cases e)
      · exact CF _ _
    · -- a notification cap
      rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ntfn := ⟨xc, hxc, by rw [exc]; exact names_ntfn⟩
      refine WP.spec_bind (obj.Ntfn.bound_tcb.val s p) fun bd _ => ?_
      split
      · split
        · split
          · exact CF _ _
          · exact RS p hpN hpH hn
        · exact RS p hpN hpH hn
      · exact CF _ _
  · split
    all_goals first | exact ok0 | exact CF _ _

end top

end Fl4ProofsA64.P1.W7.R.ST
