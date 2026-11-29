/-
P1 (aarch64, gen 80): **the endpoint finaliser keeps `SymL ∧ ValidReplies ∧ A64Layout` and kills the endpoint**
(Architect ruling of 2026-11-28 16:57Z, item 2), over MdbLiveF's exact-word frame `LvF` and MdbLive's strengthened
`ValidReplies` (form (B): a stacked reply's caller is blocked on reply).

* Atomic frames: **`ipc.reply_unlink.lv`** (the reply's `TCB` word and the thread's `STATE`),
  **`endpoint.unblock_sporadic.lv`** (the same body as `notification.unblock_sporadic`, MdbLiveN's frame),
  **`endpoint.restart_thread_if_no_fault.lv`** (QueueCaiFr's `.bf` with the thread's `STATE` only, the thread
  restarted or inactive, the other threads' `BLOCK_OBJ` kept).
* **One round of `cancel_all_ipc`** (**`cai_round.lv`**): `ep_dequeue`, for a receiver with a reply `reply_unlink`,
  `restart_thread_if_no_fault`; written set **`RndX s t`** — `t`'s `STATE` word and, only when `t` waits to receive,
  its reply's `TCB` word — and the record **`RndE`** (next head, the endpoint idle once the queue is empty, `t` not
  blocked, the other threads' `BLOCK_OBJ` kept).
* **`ValidReplies.rnd`**: a round keeps `ValidReplies`. The reply `reply_unlink` clears belongs to a thread blocked on
  receive (`ReplyInv0.recv`), so it is on no reply stack: a stacked reply's caller is blocked on reply
  (`RBlk.blk`), and `RECV ≠ BLOCKED_ON_REPLY`. This is where the gen-79 counterexample (handoff §83) is ruled out.
* **The loop** (**`endpoint.cancel_all_ipc_loop.lv`**: queue length `≤ fuel` via MdbLiveN's `QLe` / `QLe.round`, now
  for endpoints too; written set **`LvX.stR`**, every `STATE` word and every reply's `TCB` word; `ValidReplies` along)
  and **`endpoint.cancel_all_ipc.lv`** (the endpoint ends idle).
* Tops **`fin_ep.lv`** and **`fin_ep.live`**: a final endpoint cap's finalisation keeps `SymL ∧ ValidReplies ∧
  A64Layout` and leaves the endpoint dead (cap slots through `K8.fin_endpoint.blk`'s footprint, `OSKeep.of_kw7`).

Named premises: none. Case facts: none new (`ScApart` as in `fin_sc.live` / `fin_ntfn.live`).

(gen 82) `ValidReplies.rnd` through MdbLive's `ValidReplies.tr` (proof only).

(gen 88, Architect ruling of 2026-11-28 21:26Z, item 2) **Monotone words** for MdbLiveM's liveness monotonicity:
record **`StBM`** (`STATE` not `INACTIVE` after ⇒ before; blocked after ⇒ blocked before, same state and object; a
non-null reply's caller after ⇒ before; `refl` / `trans`), **`StBM.rnd`** (a round: its thread was blocked, the
reply it unlinks named it), **`epS_mono`** (at two `BlkOK` states, monotone blocked threads give monotone endpoint /
notification states, through `EpsWit`'s queues), record **`EpFM`**; **`endpoint.cancel_all_ipc_loop.lvm`** and
**`endpoint.cancel_all_ipc.lvm`** (the gen-80 posts with `StBM` / `EpFM`); `endpoint.cancel_all_ipc_loop.lv` and
`endpoint.cancel_all_ipc.lv` are now their corollaries (statements unchanged, proofs moved).

(gen 89, Architect ruling of 2026-11-28 21:58Z, item 1) `StBM` (with `refl` / `trans`), `epS_mono` and `EpFM` moved
(not copied) to MdbLiveN, for the notification finaliser; `StBM.rnd` stays here.
-/
import Fl4ProofsA64.P1.MdbLiveN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## Written sets -/

/-- **A round's written set**: `t`'s `STATE` word and, when `t` waits to receive at `s`, its reply's `TCB` word. -/
@[reducible] def RndX (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : LvX :=
  ⟨fun a k => a = t ∧ k = 3328, fun _ _ => False, fun _ _ => False,
    fun a k => L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV ∧ a = L.mem s (replyA t) ∧ k = 0⟩

/-- Every `STATE` word and every reply's `TCB` word (the written set of `cancel_all_ipc`). -/
@[reducible] def LvX.stR : LvX := ⟨fun _ k => k = 3328, fun _ _ => False, fun _ _ => False, fun _ k => k = 0⟩

theorem RndX.le_stR (s : S) (t : U64) : (RndX st s t).le LvX.stR :=
  ⟨fun _ _ h => h.2, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h.2.2⟩

theorem RndX.le_tc (s : S) (t : U64) : (LvX.tc t 3328).le (RndX st s t) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => False.elim h⟩

theorem RndX.u_tc (s : S) (t : U64) : ((RndX st s t).u (LvX.tc t 3328)).le (RndX st s t) :=
  ⟨fun _ _ h => h.elim id id, fun _ _ h => h.elim id id, fun _ _ h => h.elim id id,
    fun _ _ h => h.elim id False.elim⟩

theorem RndX.le_rp {s : S} {t r : U64} (hs : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV)
    (hr : r = L.mem s (replyA t)) : ((LvX.rp r 0).u (LvX.tc t 3328)).le (RndX st s t) :=
  ⟨fun _ _ h => h.elim False.elim id, fun _ _ h => h.elim id id, fun _ _ h => h.elim id id,
    fun _ _ h => h.elim (fun e => ⟨hs, e.1.trans hr, e.2⟩) False.elim⟩

theorem LvX.none_u {X Y : LvX} (h : X.le Y) : (LvX.none.u X).le Y :=
  ⟨fun _ _ h' => h'.elim False.elim (h.1 _ _), fun _ _ h' => h'.elim False.elim (h.2.1 _ _),
    fun _ _ h' => h'.elim False.elim (h.2.2.1 _ _), fun _ _ h' => h'.elim False.elim (h.2.2.2 _ _)⟩

theorem LvX.stR_u (s : S) (t : U64) : (LvX.stR.u (RndX st s t)).le LvX.stR :=
  ⟨fun _ _ h => h.elim id And.right, fun _ _ h => h.elim id id, fun _ _ h => h.elim id id,
    fun _ _ h => h.elim id fun e => e.2.2⟩

/-! ## Atomic frames -/

section atom
variable {s : S}

/-- **`reply_unlink r t`** writes `r`'s `TCB` word and `t`'s `STATE` field only. -/
theorem ipc.reply_unlink.lv (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (r t : U64) (hr : r ∈ Rp) (ht : t ∈ T) :
    ipc.reply_unlink st s r t ⦃ s' => LvF st T Cs Rp Scs Nt ((LvX.rp r 0).u (LvX.tc t 3328)) s s' ⦄ := by
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s1, e1⟩
  subst e1
  have g1 : LvF st T Cs Rp Scs Nt (LvX.rp r 0) s (L.wr s (rTcbA r) 0#u64) :=
    LvF.wrR C (v := 0#u64) hr (o0 := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
      (j := 0) (by simp [layout.reply.TCB])
  exact WP.spec_mono (sched.set_thread_state.lv (C.wr _ _) t _ ht) fun _ g2 => g1.trans g2

/-- `endpoint.unblock_sporadic` has `notification.unblock_sporadic`'s body, hence its frame. -/
theorem endpoint.unblock_sporadic.lv {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (t : U64) (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (h : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (ht : t ∈ T) :
    endpoint.unblock_sporadic st s t ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ :=
  notification.unblock_sporadic.lv s t C h hX hS ht

/-- **`restart_thread_if_no_fault t`**: QueueCaiFr's `BlkOK` / `Foot`, with `t`'s `STATE` word the only liveness word
written, `t` restarted or inactive, and the other threads' `BLOCK_OBJ` words kept. -/
theorem endpoint.restart_thread_if_no_fault.lv {X : Set U64} (s : S) (t : obj.Tcb) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (h : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hXt : ∀ y ∈ X, y = t) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (hx : t ∈ X ∨ ¬ Blocked (L.mem s (stA t)))
    (hnoref : ∀ r ∈ Rp, L.mem s (rTcbA r) ≠ t)
    (hnQ : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → t ∉ Q c p) (hnR : ∀ c ∈ Cs, t ∉ R c) (hna : L.actionW s ≠ t)
    (htA : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac) :
    endpoint.restart_thread_if_no_fault st s t ⦃ s' =>
      (BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ Foot st T Cs Sg Scs Z ∅ s s') ∧
      LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s' ∧ ¬ Blocked (L.mem s' (stA t)) ∧
      ∀ z ∈ T, z ≠ t → L.mem s' (blockA z) = L.mem s (blockA z) ⦄ := by
  refine WP.spec_mono (WP.spec_and (endpoint.restart_thread_if_no_fault.bf s t h hXt hB hX hS hSg ht hx hnoref hnQ
    hnR hna htA) ?_) fun _ h' => ⟨h'.1.1, h'.2⟩
  have hq : ∀ v : U64, (∀ c ∈ Cs, ∀ p : U64, p.val < 256 → t ∈ Q c p → Runnable v) ∧
      (∀ c ∈ Cs, t ∈ R c → Runnable v) ∧ (L.actionW s = t → Runnable v) := fun _ =>
    ⟨fun c hc p hp htq => absurd htq (hnQ c hc p hp), fun c hc htr => absurd htr (hnR c hc), fun e => absurd e hna⟩
  have kb : ∀ {s1 : S}, KeepT st T Cs Rp Scs Nt t s s1 → ∀ z ∈ T, z ≠ t →
      L.mem s1 (wa z 3336#u64) = L.mem s (wa z 3336#u64) := fun k1 z hz hzt =>
    k1.fld z hz _ (by simp) (by simp) (by simp) (by simp) fun e => absurd e hzt
  unfold endpoint.restart_thread_if_no_fault
  step with obj.Tcb.fault_type.any as ⟨i, _hi⟩
  split
  · refine WP.spec_bind (WP.spec_and (sts_all s t _ Q R h hB hX hS hSg ht not_blocked_restart restart_ne hx hnoref
      (hq _)) (sched.set_thread_state.lv C t _ ht)) ?_
    rintro s1 ⟨⟨h1, hB1, hX1, hS1, hSg1, st1, k1⟩, g1⟩
    have q1 : SchedQueuesInv st T Cs Ω H s1 Q R := h1.congrX fun y => by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]; exact hXt y
    have C1 := C.of_lv g1
    refine WP.spec_bind (WP.spec_and (endpoint.unblock_sporadic.all s1 t q1 hB1 hX1 hS1 hSg1 ht)
      (endpoint.unblock_sporadic.lv s1 t C1 q1 hX1 hS1 ht)) ?_
    rintro s2 ⟨⟨h2, hB2, -, -, hSg2, -, -, -, fk2, -⟩, g2⟩
    have st2 : L.mem s2 (stA t) = sched.TS_RESTART := by
      rw [stA_eq, fk2 t ht _ (by simp) (by simp), ← stA_eq]; exact st1
    have sc2 : L.mem s2 (scA t) = L.mem s (scA t) := by
      rw [scA_eq, fk2 t ht _ (by simp) (by simp), ← scA_eq, k1.scf ht]
    refine WP.spec_mono (WP.spec_and (sched.possible_switch_to.sch (Sg := Sg) s2 t Q R h2 hB2 hSg2 ht
      (by rw [st2]; exact runnable_restart) (by rw [sc2]; exact htA))
      (sched.possible_switch_to.fld (Sg := Sg) s2 t h2 hB2 hSg2 ht (K := 3336#u64) (by simp) (by simp) (by simp)
        (by simp))) ?_
    rintro s3 ⟨⟨p3, -, -⟩, fb3⟩
    refine ⟨((g1.trans (LvF.trans0 g2 (LvF.of_fr (C1.of_lv g2) p3.fr)))).mono ⟨fun _ _ h => h.elim id False.elim,
      fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim⟩,
      by rw [(p3.fr.st t ht).trans st2]; exact not_blocked_restart, fun z hz hzt => ?_⟩
    rw [blockA_eq, fb3 z hz, fk2 z hz _ (by simp) (by simp), kb k1 z hz hzt]
  · refine WP.spec_mono (WP.spec_and (sts_all s t _ Q R h hB hX hS hSg ht not_blocked_inactive inactive_ne hx hnoref
      (hq _)) (sched.set_thread_state.lv C t _ ht)) ?_
    rintro s1 ⟨⟨-, -, -, -, -, st1, k1⟩, g1⟩
    exact ⟨g1, by rw [st1]; exact not_blocked_inactive, fun z hz hzt => by rw [blockA_eq]; exact kb k1 z hz hzt⟩

end atom

/-! ## One round of `cancel_all_ipc` -/

/-- **What a round of `cancel_all_ipc` leaves of the queue** (`cai_round.lv`). -/
structure RndE (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (e t : U64) (s s3 : S) (next : U64) :
    Prop where
  nx : next ≠ 0#u64 → (L.epState s3 e = 1#u64 ∨ L.epState s3 e = 2#u64) ∧ (L.epQ s3 e).head = next
  nz : next = 0#u64 → L.epState s3 e = 0#u64
  st : ¬ Blocked (L.mem s3 (stA t))
  blk : ∀ z ∈ T, z ≠ t → L.mem s3 (blockA z) = L.mem s (blockA z)

/-- The head of a waiting endpoint is blocked on it, sending or receiving. -/
theorem ep_head_sr {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {e : U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hH : H e = some .ep)
    (hst : L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) :
    (L.epQ s e).head ∈ T ∧ L.mem s (blockA (L.epQ s e).head) = e ∧
      (L.mem s (stA (L.epQ s e).head) = sched.TS_BLOCKED_ON_SEND ∨
        L.mem s (stA (L.epQ s e).head) = sched.TS_BLOCKED_ON_RECV) := by
  obtain ⟨h1, h2, h3, h4⟩ := ep_head h (w := L.epState s e) hH hst rfl
  exact ⟨h1, h2, hst.imp h3 h4⟩

set_option maxHeartbeats 4000000 in
/-- **One round of `cancel_all_ipc`, exactly** (`endpoint.rs:209–221`): `ep_dequeue`, for a receiver with a reply
`reply_unlink`, `restart_thread_if_no_fault`. -/
theorem cai_round.lv {β : Type _} (s : S) (ep t : U64) (fuel1 : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hH : H ep = some .ep) (hst : L.epState s ep = 1#u64 ∨ L.epState s ep = 2#u64) (hhd : (L.epQ s ep).head = t) :
    (do
      let next ← tcbqueue.next_of st s .Ep t
      let s1 ← endpoint.ep_dequeue st s ep t
      let i ← obj.Tcb.state st t s1
      let s2 ← if i = sched.TS_BLOCKED_ON_RECV then do
          let i1 ← obj.Tcb.reply_obj st t s1
          if (i1 != 0#u64) = true then ipc.reply_unlink st s1 i1 t else ok s1
        else ok s1
      let s3 ← endpoint.restart_thread_if_no_fault st s2 t
      ok (ControlFlow.cont (β := β) (s3, next, fuel1))) ⦃ r => ∃ s3 next, r = .cont (s3, next, fuel1) ∧
        BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 ∧ LvF st T Cs Rp Scs Nt (RndX st s t) s s3 ∧
        RndE st T ep t s s3 next ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hT := h0.tcbs
  obtain ⟨hdT, hbe, hsr⟩ := ep_head_sr h0 hH hst
  rw [hhd] at hdT hbe hsr
  have hta := hT t hdT
  have hbl : Blocked (L.mem s (stA t)) := by
    rcases hsr with e | e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
  have hnrun := not_runnable_of_blocked hbl
  have da := (blocked_out h0 hdT hnrun).2.2
  have hnQ : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → t ∉ Q c p := fun c hc p hp htq => hnrun (h0.runQ c hc p hp t htq)
  have hnR : ∀ c ∈ Cs, t ∉ R c := fun c hc htr => hnrun (h0.runR c hc t htr)
  obtain ⟨xs, hE, hq, -, -, hemp⟩ := eps_list h0 (Or.inl hH)
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil fun e => by
    have := (hemp e).1 hH
    rcases hst with e' | e' <;> rw [e'] at this <;> exact absurd this (by decide)
  have hy : y = t := by rw [← hhd, hq.head]; rfl
  subst hy
  unfold tcbqueue.next_of
  step with tcbqueue.next.spec as ⟨next, enext⟩
  have hnext : next = ys.headD 0#u64 := by rw [enext]; exact hq.head_next
  have hdq := endpoint.ep_dequeue.inv s y Q R h0 hdT (by simp) hbl
  rw [hbe] at hdq
  refine WP.spec_bind (WP.spec_and hdq (endpoint.ep_dequeue.rel s ep y _ hT hE hq List.mem_cons_self)) ?_
  rintro s1 ⟨⟨h1, f1, o1, n1, k1, c1, nc1⟩, hq1, hst1⟩
  rw [List.erase_cons_head] at hq1 hst1
  obtain ⟨hB1, hX1, hS1, hSg1, ea1, -, -⟩ := frame_bx h0 hB hX hS hSg f1 o1 n1 k1 (TmFr.mk0
    ⟨k1, fun z hz K a b c => f1 z hz K (by omega) c (by omega) (by omega), fun c hc o ho => nc1 c hc o (by omega)
      (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩)
  have g1 := LvF.of_dq C k1 c1 n1 nc1 f1 o1
  have C1 := C.of_lv g1
  have fk1 : ∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s1 (wa z K) = L.mem s (wa z K) := f1
  have st1 : L.mem s1 (stA y) = L.mem s (stA y) := by rw [stA_eq]; exact fk1 y hdT _ (by simp) (by simp) (by simp) (by simp)
  have rp1 : L.mem s1 (replyA y) = L.mem s (replyA y) := fk1 y hdT _ (by simp) (by simp) (by simp) (by simp)
  have da1 : L.actionW s1 ≠ y := by rw [ea1]; exact da
  have hyA1 : L.mem s1 (scA y) ≠ 0#u64 → L.mem s1 (scA y) ∈ Ac := by
    rw [scA_eq, fk1 y hdT _ (by simp) (by simp) (by simp) (by simp), ← scA_eq]
    exact hB.sact y hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbl))))))
  have bk1 : ∀ z ∈ T, L.mem s1 (blockA z) = L.mem s (blockA z) := fun z hz => by
    rw [blockA_eq]; exact fk1 z hz _ (by simp) (by simp) (by simp) (by simp)
  have cg1 : ∀ z ∈ {z : U64 | z ∈ (∅ : Set U64) ∨ z = y}, z = y := fun z hz => by simpa using hz
  -- the restart and the round's end, from `s2` (`Foot ∅` from `s1`, the round's words so far)
  have tail : ∀ s2 : S, Foot st T Cs Sg Scs Z ∅ s1 s2 → LvF st T Cs Rp Scs Nt (RndX st s y) s s2 →
      (∀ z ∈ T, z ≠ y → L.mem s2 (blockA z) = L.mem s (blockA z)) →
      endpoint.restart_thread_if_no_fault st s2 y ⦃ s' =>
        (BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ Foot st T Cs Sg Scs Z ∅ s2 s') ∧
        LvF st T Cs Rp Scs Nt (LvX.tc y 3328) s2 s' ∧ ¬ Blocked (L.mem s' (stA y)) ∧
        ∀ z ∈ T, z ≠ y → L.mem s' (blockA z) = L.mem s2 (blockA z) ⦄ →
      (do
        let s3 ← endpoint.restart_thread_if_no_fault st s2 y
        ok (ControlFlow.cont (β := β) (s3, next, fuel1))) ⦃ r => ∃ s3 next', r = .cont (s3, next', fuel1) ∧
          BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 ∧ LvF st T Cs Rp Scs Nt (RndX st s y) s s3 ∧
          RndE st T ep y s s3 next' ⦄ := by
    intro s2 fw2 g2 b2 hr
    refine WP.spec_bind hr fun s3 ⟨⟨hb3, fw3⟩, g3, nb3, b3⟩ => ?_
    obtain ⟨eh, et⟩ := (fw2.trans fw3).epQ h1 hX1.1 hSg1.sub (Or.inl hH)
    have es : L.epState s3 ep = L.epState s1 ep := by simp only [LawfulStore.epState, et]
    refine (WP.spec_ok _).2 ⟨s3, next, rfl, hb3, (g2.trans g3).mono (RndX.u_tc s y), fun hn0 => ?_, fun hn0 => ?_,
      nb3, fun z hz hzy => (b3 z hz hzy).trans (b2 z hz hzy)⟩
    · have hys0 : ys ≠ [] := fun e => hn0 (by rw [hnext, e]; rfl)
      refine ⟨by rw [es, hst1, if_neg hys0]; exact hst, ?_⟩
      rw [show (L.epQ s3 ep).head = L.mem s3 (epHeadA ep) from rfl, eh,
        show L.mem s1 (epHeadA ep) = (L.epQ s1 ep).head from rfl, hq1.head, hnext]
    · have hys0 : ys = [] := by
        cases ys with
        | nil => rfl
        | cons z zs => exact absurd (by rw [← hn0, hnext]; rfl) (hq1.ne0 hT z List.mem_cons_self)
      rw [es, hst1, if_pos hys0]
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · rename_i hrecv
    have hsr1 : L.mem s1 (stA y) = sched.TS_BLOCKED_ON_RECV := by rw [← ei, hrecv]
    step with obj.Tcb.reply_obj.spec as ⟨i1, ei1⟩
    split
    · rename_i hi1
      have hi10 : i1 ≠ 0#u64 := by simpa using hi1
      obtain ⟨hr, hrt⟩ := hX1.2.1.recv y hdT hsr1 (by rw [← ei1]; exact hi10)
      rw [← ei1] at hr hrt
      refine WP.spec_bind (WP.spec_and (ipc.reply_unlink.inv s1 i1 y Q R h1 hdT hX1.1 hSg1.sub hr hrt
        (by rw [st1]; exact hnrun) (Or.inl (Or.inr rfl))) (WP.spec_and
          (ipc.reply_unlink.kw (Scs := Scs) (Es := ∅) s1 i1 y h1 hX1 hSg1.sub hr hdT)
          (ipc.reply_unlink.lv C1 i1 y hr hdT))) ?_
      rintro s2 ⟨⟨h2, e2, k2, z2⟩, fw2, g2⟩
      have nb2 : ¬ Blocked (L.mem s2 (stA y)) := by rw [e2]; exact not_blocked_inactive
      have hX2 := hX1.keepT k2 (by rw [e2]; exact inactive_ne) fun r hr' e => by
        obtain ⟨-, -, b2, -⟩ := hX1.2.1.back r hr' (by rw [e]; exact fun e0 => hta.ne0 (by rw [e0]; rfl))
        rw [e, ← ei1] at b2
        rw [← b2]; exact z2
      have act2 : L.actionW s2 ≠ y := by
        rcases k2.act with e | e
        · rw [e]; exact da1
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hdT)
      refine tail s2 fw2 ((g1.trans g2).mono (LvX.none_u (RndX.le_rp (by rw [← st1]; exact hsr1) (ei1.trans rp1))))
        (fun z hz hzy => by
          rw [blockA_eq, k2.fld z hz _ (by simp) (by simp) (by simp) (by simp) fun e => absurd e hzy, ← blockA_eq]
          exact bk1 z hz)
        (endpoint.restart_thread_if_no_fault.lv s2 y (C1.of_lv g2) h2 (fun z hz => absurd (cg1 z hz.1) hz.2)
          (hB1.keepT h1 k2 nb2 (by rw [e2]; exact inactive_ne.1)) hX2 (hS1.keepT hX1 k2)
          ⟨hSg1.sub, fun b hb => by rw [k2.ksb]; exact hSg1.ks b hb, fun o h1' h2' => by rw [k2.ksb]; exact hSg1.ksΩ o h1' h2'⟩
          hdT (Or.inr nb2) (hX2.noref hta (by rw [e2]; exact inactive_ne.1) (by rw [e2]; exact inactive_ne.2)) hnQ hnR
          act2 (by rw [k2.scf hdT]; exact hyA1))
    · rename_i hi1
      have hi10 : L.mem s1 (replyA y) = 0#u64 := by
        rw [← ei1]; apply UScalar.eq_of_val_eq; simpa using hi1
      simp only [Aeneas.Std.bind_ok]
      exact tail s1 (Foot.refl _) (g1.mono (LvF.none_le _)) (fun z hz _ => bk1 z hz)
        (endpoint.restart_thread_if_no_fault.lv s1 y C1 h1 cg1 hB1 hX1 hS1 hSg1 hdT (Or.inl (Or.inr rfl))
          (hX1.noref0 hta hi10) hnQ hnR da1 hyA1)
  · rename_i hnrecv
    have hsend : L.mem s1 (stA y) = sched.TS_BLOCKED_ON_SEND := by
      rcases hsr with e | e
      · rw [st1, e]
      · exact absurd (by rw [ei, st1, e]) hnrecv
    simp only [Aeneas.Std.bind_ok]
    exact tail s1 (Foot.refl _) (g1.mono (LvF.none_le _)) (fun z hz _ => bk1 z hz)
      (endpoint.restart_thread_if_no_fault.lv s1 y C1 h1 cg1 hB1 hX1 hS1 hSg1 hdT (Or.inl (Or.inr rfl))
        (hX1.noref hta (by rw [hsend]; exact blocked_ne_reply (Or.inl rfl))
          (by rw [hsend, (ts_vals).2.2.2.1, (ts_vals).2.2.1]; decide)) hnQ hnR da1 hyA1)

/-! ## `ValidReplies` along a round -/

/-- **A round keeps `ValidReplies`** (module docstring): the only reply word written is the `TCB` word of the reply
of a thread waiting to receive, which is on no reply stack. -/
theorem ValidReplies.rnd {s s' : S} {t : U64} (VR : ValidReplies st H s) (hRI : ReplyInv st H.tcbs H.replies H.scs s)
    (f : LvF st H.tcbs Cs H.replies H.scs Nt (RndX st s t) s s') (htT : t ∈ H.tcbs)
    (hts : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY) : ValidReplies st H s' := by
  have kB : BorK st H.tcbs s s' := BorK.of_eq t hts fun z hz hzt => by
    rw [stA_eq]; exact f.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1
  have keep : ∀ r ∈ H.replies, r ≠ 0#u64 → RBlk st s r → RBlk st s' r := fun r hr r0 hb =>
    hb.keep hRI.toReplyInv0 hr (f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun hx => by
      obtain ⟨hrc, e, -⟩ := hx
      have hc := (hRI.recv t htT hrc (by rw [← e]; exact r0)).2
      rw [← e] at hc
      have hb2 := hb.blk
      rw [hc, hrc] at hb2
      exact blocked_ne_reply (Or.inr (Or.inl rfl)) hb2) kB
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  exact VR.tr (RKeep.same hRI.toReplyInv0
    (fun c hc => f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) False.elim)
    (fun r hr => f.r r hr _ oN fun hx => absurd hx.2.2 (by simp [layout.reply.NEXT]))
    (fun r hr => f.r r hr _ oP fun hx => absurd hx.2.2 (by simp [layout.reply.PREV])) keep)

/-! ## (gen 88) Monotone words along the rounds -/

/-- (gen 88) **A round of `cancel_all_ipc` is monotone**: its thread was blocked, the reply it unlinks named it
(`ReplyInv0.recv`), the other threads keep their `STATE` and `BLOCK_OBJ` words. -/
theorem StBM.rnd {s s3 : S} {ep t next : U64} (hRI : ReplyInv st H.tcbs H.replies H.scs s) (htT : t ∈ H.tcbs)
    (hbl : Blocked (L.mem s (stA t))) (ht0 : t ≠ 0#u64)
    (g : LvF st H.tcbs Cs H.replies H.scs Nt (RndX st s t) s s3) (R : RndE st H.tcbs ep t s s3 next) :
    StBM st H.tcbs H.replies s s3 := by
  have kst : ∀ y ∈ H.tcbs, y ≠ t → L.mem s3 (stA y) = L.mem s (stA y) := fun y hy hyt => by
    rw [stA_eq]; exact g.t y hy 3328#u64 (by unfold LvO; simp) fun e => hyt e.1
  refine ⟨fun y hy h => ?_, fun y hy hb => ?_, fun r hr r0 h => ?_⟩
  · by_cases e : y = t
    · subst e; exact blocked_ne_inactive hbl
    · rwa [kst y hy e] at h
  · have hyt : y ≠ t := fun e => by subst e; exact R.st hb
    exact ⟨kst y hy hyt, R.blk y hy hyt⟩
  · by_cases hx : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV ∧ r = L.mem s (replyA t)
    · have hc := (hRI.recv t htT hx.1 (by rw [← hx.2]; exact r0)).2
      rw [← hx.2] at hc
      rw [hc]; exact ht0
    · have e : L.mem s3 (rTcbA r) = L.mem s (rTcbA r) :=
        g.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => hx ⟨e.1, e.2.1⟩
      rwa [e] at h

/-! ## The loop -/

/-- (gen 88) **The `cancel_all_ipc` loop with its monotone words** (`StBM`, round by round `StBM.rnd`); the gen-80
loop `endpoint.cancel_all_ipc_loop.lv` is its corollary (proof moved). -/
theorem endpoint.cancel_all_ipc_loop.lvm (s : S) (ep t fuel : U64)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hH : H ep = some .ep)
    (ht : t ≠ 0#u64 → (L.epState s ep = 1#u64 ∨ L.epState s ep = 2#u64) ∧ (L.epQ s ep).head = t)
    (hz : t = 0#u64 → L.epState s ep = 0#u64) (hq : QLe st H.tcbs s ep fuel.val) (VR : ValidReplies st H s) :
    endpoint.cancel_all_ipc_loop st s ep t fuel ⦃ s' => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s' ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s s' ∧ L.epState s' ep = 0#u64 ∧ ValidReplies st H s' ∧
      StBM st H.tcbs H.replies s s' ⦄ := by
  unfold endpoint.cancel_all_ipc_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac x.1 ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s x.1 ∧
      (x.2.1 ≠ 0#u64 → (L.epState x.1 ep = 1#u64 ∨ L.epState x.1 ep = 2#u64) ∧ (L.epQ x.1 ep).head = x.2.1) ∧
      (x.2.1 = 0#u64 → L.epState x.1 ep = 0#u64) ∧ QLe st H.tcbs x.1 ep x.2.2.val ∧ ValidReplies st H x.1 ∧
      StBM st H.tcbs H.replies s x.1)
  · rintro ⟨s1, t1, f1⟩ ⟨hb1, hf1, ht1, hz1, hq1, hv1, hm1⟩
    simp only at hb1 hf1 ht1 hz1 hq1 hv1 hm1
    unfold endpoint.cancel_all_ipc_loop.body
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · rename_i hb
      exact (WP.spec_ok _).2 ⟨hb1, hf1, hz1 (by simpa [eb] using hb), hv1, hm1⟩
    rename_i hb
    have ht0 : t1 ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hst1, hhd1⟩ := ht1 ht0
    have q1 := hb1.1.choose_spec.choose_spec
    split
    · rename_i hfuel
      step as ⟨fuel1, efuel⟩
      refine WP.spec_mono (cai_round.lv (β := S) s1 ep t1 fuel1 hb1 hH hst1 hhd1) ?_
      rintro r ⟨s4, next, rfl, hb4, g4, R4⟩
      obtain ⟨htT, -, hsr⟩ := ep_head_sr q1 hH hst1
      rw [hhd1] at htT hsr
      have hf : f1.val = fuel1.val + 1 := by scalar_tac
      have hq1' : QLe st H.tcbs s1 ep (fuel1.val + 1) := by rw [hf] at hq1; exact hq1
      have hnr : L.mem s1 (stA t1) ≠ sched.TS_BLOCKED_ON_REPLY := by
        rcases hsr with e | e
        · rw [e]; exact blocked_ne_reply (Or.inl rfl)
        · rw [e]; exact blocked_ne_reply (Or.inr (Or.inl rfl))
      refine ⟨hb4, (hf1.trans g4).mono (LvX.stR_u s1 t1), R4.nx, R4.nz,
        QLe.round q1 hb4.1.choose_spec.choose_spec (Or.inl hH) hq1' ht0 hhd1
          (fun z hz hzt => by rw [stA_eq]; exact g4.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
          R4.blk R4.st,
        hv1.rnd hb1.2.2.1.2.1 g4 htT hnr,
        hm1.trans (StBM.rnd hb1.2.2.1.2.1 htT
          (hsr.elim (fun e => by rw [e]; exact Or.inl rfl) fun e => by rw [e]; exact Or.inr (Or.inl rfl)) ht0 g4 R4),
        by simp only; omega⟩
    · rename_i hfuel
      exfalso
      have h0f : f1.val = 0 := by scalar_tac
      obtain ⟨xs, -, hqx, -, -, -⟩ := eps_list q1 (Or.inl hH)
      have := hq1 xs hqx
      rw [h0f, Nat.le_zero, List.length_eq_zero_iff] at this
      subst this
      exact ht0 (by rw [← hhd1, hqx.head]; rfl)
  · exact ⟨h, LvF.refl _ _, ht, hz, hq, VR, StBM.refl s⟩

/-- **The `cancel_all_ipc` loop** writes `STATE` words and reply `TCB` words only, keeps `ValidReplies` and leaves
the endpoint idle: the queue is never longer than the fuel, so the loop ends on an empty queue. -/
theorem endpoint.cancel_all_ipc_loop.lv (s : S) (ep t fuel : U64)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hH : H ep = some .ep)
    (ht : t ≠ 0#u64 → (L.epState s ep = 1#u64 ∨ L.epState s ep = 2#u64) ∧ (L.epQ s ep).head = t)
    (hz : t = 0#u64 → L.epState s ep = 0#u64) (hq : QLe st H.tcbs s ep fuel.val) (VR : ValidReplies st H s) :
    endpoint.cancel_all_ipc_loop st s ep t fuel ⦃ s' => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s' ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s s' ∧ L.epState s' ep = 0#u64 ∧ ValidReplies st H s' ⦄ :=
  WP.spec_mono (endpoint.cancel_all_ipc_loop.lvm s ep t fuel h hH ht hz hq VR) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- (gen 88) **`cancel_all_ipc ep` with its monotone words** (`EpFM`: the loop's `StBM`, `epS_mono` at the loop's
end, `reschedule_required`'s `Fr` and endpoint frame); `endpoint.cancel_all_ipc.lv` is its corollary (proof moved). -/
theorem endpoint.cancel_all_ipc.lvm (s : S) (ep : U64) (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s)
    (hH : H ep = some .ep) (VR : ValidReplies st H s) :
    endpoint.cancel_all_ipc st s ep ⦃ s' => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s' ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s s' ∧ L.epState s' ep = 0#u64 ∧ ValidReplies st H s' ∧
      EpFM st H ep s s' ⦄ := by
  have C := LvC.of_blk h
  unfold endpoint.cancel_all_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · rename_i hi
    exact (WP.spec_ok _).2 ⟨h, LvF.refl _ _, by rw [← hv, hi]; unfold obj.EP_IDLE; rfl, VR,
      ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩⟩
  rename_i hidle
  have hst : L.epState s ep ≠ 0#u64 := by
    rw [← hv]; intro e; exact hidle (by rw [e]; unfold obj.EP_IDLE; rfl)
  step with endpoint.get_queue.spec as ⟨q, eq⟩
  subst eq
  have h0 := h.1.choose_spec.choose_spec
  obtain ⟨xs, -, hqx, -, -, hemp⟩ := eps_list h0 (Or.inl hH)
  refine WP.spec_bind (endpoint.cancel_all_ipc_loop.lvm s ep _ _ h hH (fun _ => ⟨ep_state12 h0 hH hst, rfl⟩)
    (fun e => absurd ((hemp ((hqx.empty_iff h0.tcbs).1 e)).1 hH) hst) (fun ys hy => ?_) VR) ?_
  · have := QLe.start (st := st) (s := s) (n := ep) h0.tcbs ys hy
    have : (2 : Nat) ^ 52 ≤ layout.WALK_FUEL.val := by
      simp [layout.WALK_FUEL]; first | decide | (simp [U64.rMax]) | (unfold U64.rMax; simp) | scalar_tac
    omega
  rintro s1 ⟨h1, g1, e1, v1, m1⟩
  have hb1 := h1
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
  refine WP.spec_mono (WP.spec_and (sched.reschedule_required.schX (Sg := Sg) s1 Q1 R1 q1 hB1 hSg1)
    (sched.reschedule_required.blk s1 ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩)) ?_
  rintro s2 ⟨⟨-, -, f2, -⟩, h2, fw2⟩
  obtain ⟨-, et⟩ := fw2.epQ q1 hX1.1 hSg1.sub (Or.inl hH)
  have g2 := LvF.of_fr (C.of_lv g1) f2 (Rp := H.replies) (Nt := Nt)
  refine ⟨h2, (g1.trans g2).mono ⟨fun _ _ h => h.elim id False.elim,
    fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim⟩, ?_,
    v1.lv hX1.2.1 g2 (fun _ _ h => h.elim) (fun _ _ h => h) (BorK.of_lv g2 fun _ _ h => h.elim), ?_⟩
  · show L.mem s2 (epTSA ep) &&& 3#u64 = 0#u64
    rw [et]; exact e1
  have ek : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s2 (epTSA e) = L.mem s1 (epTSA e) := fun e he =>
    (fw2.epQ q1 hX1.1 hSg1.sub he).2
  obtain ⟨M1, M2⟩ := epS_mono h hb1 m1.blk
  refine ⟨fun t ht hs => m1.sta t ht (by rwa [f2.st t ht] at hs), fun r hr r0 hs => m1.rtcb r hr r0 ?_,
    fun e he _ hs => M1 e he ?_, fun n hn _ hs => M2 n hn ?_⟩
  · have e : L.mem s2 (rTcbA r) = L.mem s1 (rTcbA r) :=
      g2.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e
    rwa [e] at hs
  · unfold LawfulStore.epState at hs ⊢; rwa [ek e (Or.inl he)] at hs
  · unfold LawfulStore.epState at hs ⊢; rwa [ek n (Or.inr hn)] at hs

/-- **`cancel_all_ipc ep`** writes `STATE` words and reply `TCB` words only, keeps `ValidReplies` and leaves `ep`
idle (`endpoint.rs:202–223`). -/
theorem endpoint.cancel_all_ipc.lv (s : S) (ep : U64) (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s)
    (hH : H ep = some .ep) (VR : ValidReplies st H s) :
    endpoint.cancel_all_ipc st s ep ⦃ s' => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s' ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s s' ∧ L.epState s' ep = 0#u64 ∧ ValidReplies st H s' ⦄ :=
  WP.spec_mono (endpoint.cancel_all_ipc.lvm s ep h hH VR) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## The endpoint finaliser -/

section epTop
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

/-- **The final endpoint cap's finalisation, exactly** (`objects.rs` `finalise_cap_object`, `Endpoint` arm):
`cancel_all_ipc`. -/
theorem fin_ep.lv (s : S) (a : A) (ep b0 : U64) (b1 b2 b3 b4 : Bool)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hH : H ep = some .ep) (VR : ValidReplies st H s) :
    objects.finalise_cap_object st ar s a (.Endpoint ep b0 b1 b2 b3 b4) true ⦃ r =>
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.stR s r.2.1 ∧ L.epState r.2.1 ep = 0#u64 ∧
      ValidReplies st H r.2.1 ⦄ := by
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  refine WP.spec_bind (endpoint.cancel_all_ipc.lv s ep h hH VR) fun s1 h1 => ?_
  exact (WP.spec_ok _).2 h1.2

/-- **A final endpoint cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the endpoint dead**
(Architect ruling of 2026-11-28 16:57Z, item 2). -/
theorem fin_ep.live (s : S) (a : A) (ep b0 : U64) (b1 b2 b3 b4 : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hH : H ep = some .ep)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Endpoint ep b0 b1 b2 b3 b4) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 ep ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  refine WP.spec_mono (WP.spec_and (fin_ep.lv s a ep b0 b1 b2 b3 b4 h hH VR)
    (K8.fin_endpoint.blk s a ep b0 b1 b2 b3 b4 true h hH)) ?_
  rintro r ⟨⟨f, ve, vr⟩, -, -, -, fk⟩
  have kO : OSKeep st OS s r.2.1 := OSKeep.of_kw7 hOS h.1.choose_spec.choose_spec h.2.2.2.2.sub hSA
    (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact Or.inl hH) (WritesIn.mono fk fun _ hb => K8.KW.to7 hb)
  refine ⟨⟨Y.dbg.lv hz f fun y j hj => ?_, Y.yld.lv hX.2.2.yt f (fun y j hj => ?_) fun c j hj => False.elim hj⟩, vr,
    Ly.of_ub f.ksb f.idle (f.idleSc h.1.choose_spec.choose_spec.idleT (by simp [LvX.stR])) (UBm.keepO kO), ?_⟩
  · have : j = 3328 := hj
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have : j = 3328 := hj
    omega
  · rintro (⟨hk, -⟩ | ⟨-, hl⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨⟨z, hk⟩, -⟩)
    · rw [hH] at hk; cases hk
    · exact hl ve
    · rw [hH] at hk; cases hk
    · rw [hH] at hk; cases hk
    · rw [hH] at hk; cases hk

end epTop

end ST
end R
end W7

end

end Fl4ProofsA64.P1
