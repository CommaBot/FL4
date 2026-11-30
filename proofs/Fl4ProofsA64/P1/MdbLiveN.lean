/-
P1 (aarch64, gen 79): **the notification finaliser keeps `SymL ∧ ValidReplies ∧ A64Layout` and kills the
notification** (Architect ruling of 2026-11-28 16:33Z, item 1), over MdbLiveF's exact-word frame `LvF` (no new frame).

* More atomic frames: **`LvF.of_wi`** (a `WritesIn` inside the current core's node words off `IDLE_THREAD` /
  `DEBUG_TCBS` and the SCs' refill rings writes no liveness word), `LvF.wrNd`, **`LvF.of_dq`** (`ntfn_dequeue.inv`'s
  frames), **`sched.set_thread_state.lv`** (`t`'s `STATE` only), **`notification.unblock_sporadic.ring`** (the refill
  ring of `t`'s SC and the core's `REPROGRAM` word: `sporadic.unblock_check.fr`) and **`.lv`**.
* Invariants along a frame: **`YieldS.lv`** (no `YIELD_TO` / `YIELD_FROM` written), **`ValidReplies.lv`** (no reply
  word and no SC `REPLY` word written).
* **The `cancel_all_signals` loop.** `eps_list` (the queue list of an endpoint / notification, its members blocked on
  it, every thread blocked on it a member, empty ⇒ not waiting); **`cas_round.lv`** (one round: `BlkOK` again, the
  frame `LvF (tc t 3328)` — the dequeued thread's `STATE` only — and the record **`RndQ`**: the next head, the
  notification not waiting once the queue is empty, `t` restarted, the other threads' `BLOCK_OBJ` kept);
  **`QLe`** (every queue list of `n` has length `≤ k`), **`QLe.round`** (a round shrinks the queue: the members after
  it are blocked on `n` and not `t`, hence members before it), **`QLe.start`** (the queue holds distinct 4 KiB-aligned
  TCBs, so at most `2^52 ≤ WALK_FUEL`); **`notification.cancel_all_signals_loop.lv`** (invariant: queue length
  `≤ fuel`, `t ≠ 0` ⇒ waiting with head `t`, `t = 0` ⇒ not waiting; the loop never runs out of fuel) and
  **`notification.cancel_all_signals.lv`**: written set `LvX.sts` (`STATE` words only), the notification not waiting.
  The waiters are set to `TS_RESTART` (not `TS_INACTIVE`, `notification.rs:198`): they were live (blocked) and stay
  live, so the live set does not grow; no post here reads a `STATE` word except through `LvX.sts`.
* Top **`fin_ntfn.lv`** (record **`NtFinV`**: frame over `FinNtX n` = the notification's own words, one SC's `NTFN`
  word, `STATE` / `BOUND_NTFN` fields; `BOUND_TCB` / `SC` null; not waiting) and **`fin_ntfn.live`**: a final
  notification cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the notification dead (cap slots
  through `K8.fin_ntfn.blk`'s footprint, `OSKeep.of_kw7`).

Named premises: none. Case facts: none new (`ScApart` as in `fin_sc.live`). No existing statement changed.

(gen 80) With MdbLive's strengthened `ValidReplies`: `ValidReplies.lv` takes `BorK`; the `cancel_all_signals` loop,
`cancel_all_signals.lv` and `fin_ntfn.lv` also give `BorK` (the restarted waiters were blocked on the notification,
not on reply). `QLe.round` takes an endpoint or a notification (MdbLiveE's `cancel_all_ipc` loop).

(gen 82) `ValidReplies.lv` through MdbLive's `ValidReplies.tr` (proof only); **`sched.set_thread_state.lvv`** (the
frame and the written `STATE` value), `sched.set_thread_state.lv` now its corollary (proof only).

(gen 89, Architect ruling of 2026-11-28 21:58Z, item 1) **Monotone words for the notification finaliser**: MdbLiveE's
gen-88 record `StBM` (`refl` / `trans`), `epS_mono` and `EpFM` moved here (not copied); **`StBM.cas`** (a round of
`cancel_all_signals`: its thread was blocked on the notification and ends restarted); **`notification.
cancel_all_signals_loop.lvm`** and **`notification.cancel_all_signals.lvm`** (the gen-79 posts with `StBM`;
`reschedule_required` keeps every `STATE`, `BLOCK_OBJ` and reply word: `Fr`, `fldX`); `notification.
cancel_all_signals_loop.lv` and `notification.cancel_all_signals.lv` are now their corollaries (statements
unchanged, proofs moved).
-/
import Fl4ProofsA64.P1.MdbLiveF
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

/-- Inclusions of written sets by unfolding. -/
local macro "lvx_sub" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a k hk <;>
    simp only [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk ⊢ <;> tauto))

/-- Every `STATE` word (the written set of `cancel_all_signals`). -/
def LvX.sts : LvX := { LvX.none with t := fun _ k => k = 3328 }

theorem LvX.sts_le (t : U64) : (LvX.sts.u (LvX.tc t 3328)).le LvX.sts :=
  ⟨fun _ _ h => h.elim id And.right, fun _ _ h => h.elim id id, fun _ _ h => h.elim id id,
    fun _ _ h => h.elim id id⟩

/-! ## More atomic frames -/

section atom
variable {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **A `WritesIn` inside the current node's words (off `IDLE_THREAD` and `DEBUG_TCBS`) and the refill rings**
writes no liveness word. -/
theorem LvF.of_wi {s' : S} {B : U64 → Prop} (w : WritesIn st s s' B)
    (hB : ∀ b, B b → (∃ o : U64, o.val < 4288 ∧ o.val ≠ 8 ∧ o.val ≠ 88 ∧ b = L.nodeAt s (L.cpu s) o) ∨
      ∃ i ∈ Scs, InRing i (Z i) b) :
    LvF st T Cs Rp Scs Nt LvX.none s s' := by
  have hN := C.nodes _ C.cur
  have rΩ : ∀ b, Aligned b → (∃ i ∈ Scs, InRing i (Z i) b) → b ∈ Ω := fun b hb ⟨i, hi, hr⟩ =>
    C.obj.scW i hi b hb hr.inSC
  have nd : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (c = L.cpu s → o.val = 8 ∨ o.val = 88) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 hcc
    rw [nodeAt_of_ksb w.1]
    have hal := nodeAt_aligned (C.nodes c hc) ho h8
    refine w.mem_eq hal fun hb => ?_
    rcases hB _ hb with ⟨o', ho', h8', h88', e⟩ | hr
    · exact node_ne_node (C.nodes c hc) hN ho ho' (fun ec => by rcases hcc ec with e1 | e1 <;> omega)
        (congrArg UScalar.val e)
    · exact out_ne_node (C.om _ (rΩ _ hal hr)) hc (C.nodes c hc) ho rfl
  -- an `Ω` word that is no ring word is kept
  have om : ∀ a ∈ Ω, (∀ i ∈ Scs, ¬ InRing i (Z i) a) → L.mem s' a = L.mem s a := by
    intro a ha hn
    refine w.mem_eq (C.om a ha).1 fun hb => ?_
    rcases hB _ hb with ⟨o', ho', -, -, e⟩ | ⟨i, hi, hr⟩
    · exact out_ne_node (C.om a ha) C.cur hN ho' (congrArg UScalar.val e).symm
    · exact hn i hi hr
  refine ⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK _ => ?_, fun c hc o hO _ => ?_, fun n hn o hO _ => ?_,
    fun r hr o hO _ => ?_⟩
  · unfold LawfulStore.idleW; rw [w.2.1]
    exact nd _ C.cur _ (by rw [idle8]; omega) (by rw [idle8]) fun _ => Or.inl idle8
  · exact nd c hc _ (by rw [debug_val]; omega) (by rw [debug_val]) fun _ => Or.inr debug_val
  · have hal := C.al_t hy hK
    refine w.mem_eq hal fun hb => ?_
    rcases hB _ hb with ⟨o', ho', -, -, e⟩ | hr
    · exact node_ne_field hN ho' hy (C.tcb y hy) hK.lt.1 e.symm
    · exact out_ne_field (C.om _ (rΩ _ hal hr)) hy (C.tcb y hy) hK.lt.1 rfl
  · refine om _ (C.scO hc hO.lt.1 hO.lt.2) fun i hi hr => ?_
    obtain ⟨hv, h128, -⟩ := C.scv hc hO.lt.1
    have := hO.lt; have := hr.1; have := hr.2
    rw [hv] at *
    by_cases e : c = i
    · subst e; unfold LvSO at hO; omega
    · have := C.obj.scDisj c hc i hi e; omega
  · refine om _ (C.ntO hn hO) fun i hi hr => ?_
    obtain ⟨hv, -⟩ := C.ntv hn hO.lt.1
    have := hO.lt; have := hr.1; have := hr.2; have := C.obj.ntOSc n hn i hi
    rw [hv] at *; omega
  · refine om _ (C.rpO hr hO.lt.1 hO.lt.2) fun i hi hg => ?_
    obtain ⟨hv, -⟩ := C.rpv hr hO.lt.1
    have := hO.lt; have := hg.1; have := hg.2; have := C.obj.rpSc r hr i hi
    rw [hv] at *; omega

/-- A write of a current-node word off `IDLE_THREAD` / `DEBUG_TCBS`. -/
theorem LvF.wrNd {o v : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0) (hi : o.val ≠ 8) (hd : o.val ≠ 88) :
    LvF st T Cs Rp Scs Nt LvX.none s (L.wr s (L.nodeAt s (L.cpu s) o) v) :=
  LvF.of_wi C (writesIn_wr (nodeAt_aligned (C.nodes _ C.cur) ho h8)) fun _ e => Or.inl ⟨o, ho, hi, hd, e⟩

/-- **`ntfn_dequeue.inv`'s frames** (TCB fields off the endpoint links, every `Ω` word, every node word) write no
liveness word. -/
theorem LvF.of_dq {s' : S} (k1 : L.ksb s' = L.ksb s) (c1 : L.cpu s' = L.cpu s)
    (n1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o))
    (nc1 : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (f1 : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      L.mem s' (wa y K) = L.mem s (wa y K))
    (o1 : ∀ a ∈ Ω, L.mem s' a = L.mem s a) : LvF st T Cs Rp Scs Nt LvX.none s s' :=
  ⟨k1, c1, n1 _ (by rw [idle8]; omega) (by rw [idle8]),
    fun c hc => by rw [nodeAt_of_ksb k1]; exact nc1 c hc _ (by rw [debug_val]; omega) (by rw [debug_val]),
    fun y hy K hK _ => f1 y hy K hK.lt.1 hK.lt.2 (by unfold LvO at hK; omega) (by unfold LvO at hK; omega),
    fun c hc o hO _ => o1 _ (C.scO hc hO.lt.1 hO.lt.2), fun n hn o hO _ => o1 _ (C.ntO hn hO),
    fun r hr o hO _ => o1 _ (C.rpO hr hO.lt.1 hO.lt.2)⟩

/-- (gen 82) **`set_thread_state t v`, exactly**: the frame `tc t 3328` and `t`'s `STATE` word reads `v`. -/
theorem sched.set_thread_state.lvv (t v : U64) (ht : t ∈ T) :
    sched.set_thread_state st s t v ⦃ s' => LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s' ∧ L.mem s' (stA t) = v ⦄ := by
  unfold sched.set_thread_state sched.schedule_tcb
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  have g1 : LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s (L.wr s (stA t) v) := by
    rw [stA_eq]; exact LvF.wrT C ht (K0 := 3328#u64) (by simp) (by simp) (by simp)
  have v1 : L.mem (L.wr s (stA t) v) (stA t) = v := by
    rw [stA_eq]; exact L.mem_wr_same (C.al_t ht (K := 3328#u64) (by unfold LvO; simp))
  have C1 := C.wr (stA t) v
  step with sched.cur_thread.spec as ⟨t1, et1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 ⟨g1, v1⟩
      · refine WP.spec_mono (sched.set_action.spec _ _) fun s2 e2 => ?_
        have g2 : LvF st T Cs Rp Scs Nt LvX.none (L.wr s (stA t) v) s2 := by
          rw [e2]
          exact LvF.wrNd C1 (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega)
            (by rw [act_val]; omega)
        refine ⟨(g1.trans g2).mono (by lvx_sub), ?_⟩
        rw [stA_eq, g2.t t ht 3328#u64 (by unfold LvO; simp) False.elim, ← stA_eq]
        exact v1
    · exact (WP.spec_ok _).2 ⟨g1, v1⟩
  · exact (WP.spec_ok _).2 ⟨g1, v1⟩

/-- **`set_thread_state t v`** writes `t`'s `STATE` field (and maybe the scheduler action) only. -/
theorem sched.set_thread_state.lv (t v : U64) (ht : t ∈ T) :
    sched.set_thread_state st s t v ⦃ s' => LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s' ⦄ :=
  WP.spec_mono (sched.set_thread_state.lvv C t v ht) fun _ h => h.1

end atom

/-- **`unblock_sporadic t`** writes inside the refill ring of `t`'s SC and the current core's `REPROGRAM` word. -/
theorem notification.unblock_sporadic.ring {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (t : U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (ht : t ∈ T) :
    notification.unblock_sporadic st s t ⦃ s' => WritesIn st s s' (fun b => (∃ i ∈ Scs, InRing i (Z i) b) ∨
      b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ⦄ := by
  unfold notification.unblock_sporadic
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  step with sporadic.sc_sporadic.spec as ⟨b1, b1_post⟩
  split
  · obtain ⟨hi0, hsp⟩ := b1_post ‹_›
    obtain ⟨hiS, -, -⟩ := hX.2.2.bound t ht (by rw [← i_post]; exact hi0)
    rw [← i_post] at hiS
    have hW : RefillsWF st s i (Z i) := hS.wf hiS (hS.spor i hiS hsp)
    have hN := h.nodes _ h.cur
    have o56 : layout.node.REPROGRAM.val < 4288 ∧ layout.node.REPROGRAM.val % 8 = 0 := by
      simp [layout.node.REPROGRAM]
    step with sched.cur_sc.spec as ⟨c4, _⟩
    step with sc_ne.spec as ⟨b2⟩
    split
    · exact WP.spec_mono (sporadic.unblock_check.fr hW ⟨nodeAt_aligned hN o56.1 o56.2,
        SCin.node_out ⟨hW, hX.1.scW i hiS⟩ h.omega h.cur hN o56.1 o56.2⟩) fun s3 w3 =>
        w3.mono fun b hb => hb.imp_left fun r => ⟨i, hiS, r⟩
    · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  · exact (WP.spec_ok _).2 (WritesIn.refl _ _)

theorem notification.unblock_sporadic.lv {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (t : U64) (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (h : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (ht : t ∈ T) :
    notification.unblock_sporadic st s t ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ :=
  WP.spec_mono (notification.unblock_sporadic.ring (Ac := Ac) s t h hX hS ht) fun _ w =>
    LvF.of_wi C w fun b hb => hb.elim Or.inr fun e => Or.inl ⟨layout.node.REPROGRAM,
      by simp [layout.node.REPROGRAM], by simp [layout.node.REPROGRAM], by simp [layout.node.REPROGRAM], e⟩

/-! ## Invariants along a frame -/

section inv
variable {s s' : S} {X : LvX}

/-- **`YieldS` along a frame writing no yield link.** -/
theorem YieldS.lv (Y : YieldS st T Scs s) (hy : YT st T Scs s) (f : LvF st T Cs Rp Scs Nt X s s')
    (hT : ∀ y k, X.t y k → k ≠ 3472) (hC : ∀ c k, X.c c k → k ≠ 56) : YieldS st T Scs s' := by
  have ky : ∀ t ∈ T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht =>
    f.t t ht 3472#u64 (by unfold LvO; simp) fun h => hT _ _ h (by simp)
  have kf : ∀ c ∈ Scs, L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c) := fun c hc =>
    f.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun h => hC _ _ h (by simp [layout.sc.YIELD_FROM])
  refine ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩
  · rw [kf c hc] at h0 ⊢; rw [ky _ (hy.2.2 c hc h0)]; exact Y.fy c hc h0
  · rw [ky t ht] at h0 ⊢; rw [kf _ (hy.2.1 t ht h0)]; exact Y.yf t ht h0

/-- **`ValidReplies` along a frame writing no reply word and no SC `REPLY` word**; (gen 80) with the threads
blocked on reply kept so (`BorK`). -/
theorem ValidReplies.lv (VR : ValidReplies st H s) (hRI : ReplyInv st H.tcbs H.replies H.scs s)
    (f : LvF st H.tcbs Cs H.replies H.scs Nt X s s') (hC : ∀ c k, X.c c k → k ≠ 32) (hR : ∀ r k, ¬ X.r r k)
    (hB : BorK st H.tcbs s s') : ValidReplies st H s' := by
  have kt : ∀ r ∈ H.replies, L.mem s' (rTcbA r) = L.mem s (rTcbA r) := fun r hr =>
    f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) (hR _ _)
  have kn : ∀ r ∈ H.replies, L.mem s' (rNextA r) = L.mem s (rNextA r) := fun r hr =>
    f.r r hr _ (by unfold LvRO; simp [layout.reply.NEXT]) (hR _ _)
  have kp : ∀ r ∈ H.replies, L.mem s' (rPrevA r) = L.mem s (rPrevA r) := fun r hr =>
    f.r r hr _ (by unfold LvRO; simp [layout.reply.PREV]) (hR _ _)
  exact VR.tr (RKeep.same hRI.toReplyInv0 (fun c hc =>
    f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) fun h => hC _ _ h (by simp [layout.sc.REPLY])) kn kp
    fun r hr _ hb => hb.keep hRI.toReplyInv0 hr (kt r hr) hB)

end inv

/-! ## The queue of an endpoint or notification -/

/-- **The queue list** of a heap endpoint / notification `e` (from `EpsWit`). -/
theorem eps_list {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {e : U64}
    (h0 : SchedQueuesInv st T Cs Ω H s Q R) (he : H e = some .ep ∨ H e = some .ntfn) :
    ∃ xs, EpPlaced T e ∧ QueueRel (L.mem s) T .Ep (L.epQ s e) xs ∧
      (∀ y ∈ xs, L.mem s (blockA y) = e ∧ Blocked (L.mem s (stA y))) ∧
      (∀ y ∈ T, Blocked (L.mem s (stA y)) → L.mem s (blockA y) = e → y ∈ xs) ∧
      (xs = [] → (H e = some .ep → L.epState s e = 0#u64) ∧ (H e = some .ntfn → L.epState s e ≠ 1#u64)) := by
  obtain ⟨E, EQ, w⟩ := h0.eps
  have heE : e ∈ E := (w.2.2.2.2.2.2.2.1 e).2 he
  refine ⟨EQ e, (w.1 e heE).1, (w.1 e heE).2.2, fun y hy => (w.2.2.2.1 e heE y hy).2,
    fun y hy hb hbe => ?_, w.2.2.2.2.2.2.2.2.2.2 e heE⟩
  have := (w.2.2.2.2.1 y hy (Set.notMem_empty _) hb).2
  rwa [hbe] at this

/-- **Every queue list of `n` is at most `k` long.** -/
def QLe (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (s : S) (n : U64) (k : Nat) : Prop :=
  ∀ xs, QueueRel (L.mem s) T .Ep (L.epQ s n) xs → xs.length ≤ k

/-- **The queue fits the fuel**: distinct 4 KiB-aligned TCBs, so at most `2^52`. -/
theorem QLe.start {s : S} {n : U64} (hT : TcbPlaced T) : QLe st T s n (2 ^ 52) := by
  intro xs hq
  let f : U64 → Fin (2 ^ 52) := fun x => ⟨x.val / 4096 % 2 ^ 52, Nat.mod_lt _ (by positivity)⟩
  have hnd : (xs.map f).Nodup := hq.nodup.map_on fun x hx y hy e => by
    have ax := hq.addr hT x hx
    have ay := hq.addr hT y hy
    have := congrArg Fin.val e
    simp only [f] at this
    have := ax.align; have := ax.fits; have := ay.align; have := ay.fits
    exact UScalar.eq_of_val_eq (by omega)
  have := hnd.length_le_card
  simpa using this

/-- **A round shrinks the queue**: after it, the members are blocked on `n` and are not `t`, so they were members
before it, after `t`; (gen 80) for an endpoint or a notification. -/
theorem QLe.round {s s4 : S} {n t : U64} {k : Nat} {Q R Q4 R4 : _}
    (h0 : SchedQueuesInv st T Cs Ω H s Q R) (h4 : SchedQueuesInv st T Cs Ω H s4 Q4 R4)
    (hH : H n = some .ep ∨ H n = some .ntfn) (hq : QLe st T s n (k + 1)) (ht0 : t ≠ 0#u64) (hhd : (L.epQ s n).head = t)
    (hs : ∀ z ∈ T, z ≠ t → L.mem s4 (stA z) = L.mem s (stA z))
    (hb : ∀ z ∈ T, z ≠ t → L.mem s4 (blockA z) = L.mem s (blockA z)) (ht4 : ¬ Blocked (L.mem s4 (stA t))) :
    QLe st T s4 n k := by
  intro xs hxs
  obtain ⟨xs0, -, hq0, -, hin0, -⟩ := eps_list h0 hH
  obtain ⟨xs4, -, hq4, hm4, -, -⟩ := eps_list h4 hH
  rw [QueueRel.unique h4.tcbs hxs hq4]
  have hne : xs0 ≠ [] := fun e => ht0 (by rw [← hhd]; exact ((hq0.empty_iff h0.tcbs).2 e))
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hy : y = t := by rw [← hhd, hq0.head]; rfl
  subst hy
  have hsub : xs4 ⊆ ys := fun z hz => by
    obtain ⟨hzb, hzs⟩ := hm4 z hz
    have hzT := hq4.mem z hz
    have hzt : z ≠ y := fun e => ht4 (e ▸ hzs)
    rcases List.mem_cons.1 (hin0 z hzT (by rw [← hs z hzT hzt]; exact hzs) (by rw [← hb z hzT hzt]; exact hzb))
      with e | e
    · exact absurd e hzt
    · exact e
  have := (hq4.nodup.subperm hsub).length_le
  have := hq _ hq0
  simp only [List.length_cons] at this
  omega

/-! ## (gen 88, moved here from MdbLiveE in gen 89) Monotone thread words and endpoint states -/

/-- (gen 88) **Monotone thread and reply words**: a thread not `INACTIVE` after was not before; a thread blocked after
was blocked before, in the same state on the same object; a non-null reply with a caller after had one before. -/
structure StBM (st : machine.Store S) [L : LawfulStore st] (T Rp : Set U64) (s s' : S) : Prop where
  sta : ∀ t ∈ T, L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  blk : ∀ y ∈ T, Blocked (L.mem s' (stA y)) →
    L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (blockA y) = L.mem s (blockA y)
  rtcb : ∀ r ∈ Rp, r ≠ 0#u64 → L.mem s' (rTcbA r) ≠ 0#u64 → L.mem s (rTcbA r) ≠ 0#u64

theorem StBM.refl (s : S) : StBM st T Rp s s := ⟨fun _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => h⟩

theorem StBM.trans {s1 s2 s3 : S} (h1 : StBM st T Rp s1 s2) (h2 : StBM st T Rp s2 s3) : StBM st T Rp s1 s3 :=
  ⟨fun t ht h => h1.sta t ht (h2.sta t ht h),
   fun y hy hb => by
     obtain ⟨e1, e2⟩ := h2.blk y hy hb
     rw [e1] at hb
     obtain ⟨e3, e4⟩ := h1.blk y hy hb
     exact ⟨e1.trans e3, e2.trans e4⟩,
   fun r hr r0 h => h1.rtcb r hr r0 (h2.rtcb r hr r0 h)⟩

/-- (gen 121) `epS_mono` between `BlkOKX` states (its proof, moved): the threads blocked after are off the start's
queue exclusion. -/
theorem epS_monoX {Ac' X X' : Set U64} {s s' : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac X s)
    (h' : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac' X' s')
    (hm : ∀ y ∈ T, Blocked (L.mem s' (stA y)) →
      L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (blockA y) = L.mem s (blockA y) ∧ y ∉ X) :
    (∀ e, H e = some .ep → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64) ∧
      (∀ n, H n = some .ntfn → L.epState s' n = 1#u64 → L.epState s n = 1#u64) := by
  obtain ⟨E, EQ, w⟩ := h.1.choose_spec.choose_spec.eps
  obtain ⟨E', EQ', w'⟩ := h'.1.choose_spec.choose_spec.eps
  have key : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → EQ' e ≠ [] →
      ∃ y ∈ EQ e, y ∈ T ∧ L.mem s (blockA y) = e ∧ Blocked (L.mem s (stA y)) ∧ y ∉ X := by
    intro e he hne
    have he' : e ∈ E' := (w'.2.2.2.2.2.2.2.1 e).2 he
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨-, hb, hB⟩ := w'.2.2.2.1 e he' y hy
    have hyT : y ∈ T := (w'.1 e he').2.2.mem y hy
    obtain ⟨e1, e2, hyX⟩ := hm y hyT hB
    rw [e1] at hB
    rw [e2] at hb
    have := (w.2.2.2.2.1 y hyT hyX hB).2
    rw [hb] at this
    exact ⟨y, this, hyT, hb, hB, hyX⟩
  have ne10 : (1#u64) ≠ 0#u64 := fun e0 => by have := congrArg UScalar.val e0; simp at this
  have ne20 : (2#u64) ≠ 0#u64 := fun e0 => by have := congrArg UScalar.val e0; simp at this
  refine ⟨fun e he hs => ?_, fun n hn hs => ?_⟩
  · have heE : e ∈ E := (w.2.2.2.2.2.2.2.1 e).2 (Or.inl he)
    have hne : EQ' e ≠ [] := fun e0 =>
      hs ((w'.2.2.2.2.2.2.2.2.2.2 e ((w'.2.2.2.2.2.2.2.1 e).2 (Or.inl he)) e0).1 he)
    obtain ⟨y, hy, -, -, hB, -⟩ := key e (Or.inl he) hne
    obtain ⟨c1, c2, c3⟩ := w.2.2.2.2.2.2.2.2.2.1 e heE y hy
    rcases hB with b | b | b
    · rw [c1 b]; exact ne10
    · rw [c2 b]; exact ne20
    · rw [c3 b]; exact ne10
  · have heE : n ∈ E := (w.2.2.2.2.2.2.2.1 n).2 (Or.inr hn)
    have hne : EQ' n ≠ [] := fun e0 =>
      (w'.2.2.2.2.2.2.2.2.2.2 n ((w'.2.2.2.2.2.2.2.1 n).2 (Or.inr hn)) e0).2 hn hs
    obtain ⟨y, hy, hyT, hb, hB, hyX⟩ := key n (Or.inr hn) hne
    obtain ⟨-, -, c3⟩ := w.2.2.2.2.2.2.2.2.2.1 n heE y hy
    rcases hB with b | b | b
    · have := w.2.2.2.2.2.1 y hyT hyX (Or.inl b)
      rw [hb, hn] at this; cases this
    · have := w.2.2.2.2.2.1 y hyT hyX (Or.inr b)
      rw [hb, hn] at this; cases this
    · exact c3 b

/-- (gen 88) **Endpoint / notification states are monotone when the blocked threads are**: a thread blocked after was blocked
before, in the same state, on the same object (both ends `BlkOK`; QueueSchedInv's `EpsWit`: a non-idle endpoint and a
waiting notification have a non-empty queue of threads blocked on them, and conversely). -/
theorem epS_mono {Ac' : Set U64} {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (h' : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac' s')
    (hm : ∀ y ∈ T, Blocked (L.mem s' (stA y)) →
      L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (blockA y) = L.mem s (blockA y)) :
    (∀ e, H e = some .ep → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64) ∧
      (∀ n, H n = some .ntfn → L.epState s' n = 1#u64 → L.epState s n = 1#u64) :=
  epS_monoX h h' fun y hy hb => ⟨(hm y hy hb).1, (hm y hy hb).2, Set.notMem_empty _⟩

/-- (gen 88) **The endpoint finaliser's monotone words** off `p`: `StBM`'s `STATE` and reply `TCB` words, the
endpoint and notification states. -/
structure EpFM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (p : U64) (s s' : S) : Prop where
  sta : ∀ t ∈ H.tcbs, L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  rtcb : ∀ r ∈ H.replies, r ≠ 0#u64 → L.mem s' (rTcbA r) ≠ 0#u64 → L.mem s (rTcbA r) ≠ 0#u64
  ep : ∀ e, H e = some .ep → e ≠ p → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64
  nst : ∀ n, H n = some .ntfn → n ≠ p → L.epState s' n = 1#u64 → L.epState s n = 1#u64

/-! ## `cancel_all_signals` -/

/-- **What a round of `cancel_all_signals` leaves of the queue** (`cas_round.lv`). -/
structure RndQ (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (n t : U64) (s s4 : S) (next : U64) :
    Prop where
  nx : next ≠ 0#u64 → L.epState s4 n = 1#u64 ∧ (L.epQ s4 n).head = next
  nz : next = 0#u64 → L.epState s4 n ≠ 1#u64
  st : L.mem s4 (stA t) = sched.TS_RESTART
  blk : ∀ z ∈ T, z ≠ t → L.mem s4 (blockA z) = L.mem s (blockA z)

set_option maxHeartbeats 2000000 in
/-- **One round of `cancel_all_signals`, exactly**: `ntfn_dequeue`, `set_thread_state` (the dequeued thread's
`STATE` word), `unblock_sporadic` (a refill ring), `possible_switch_to` (`Fr`). -/
theorem cas_round.lv {β : Type _} (s : S) (n t : U64) (fuel1 : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hH : H n = some .ntfn) (hst : L.epState s n = 1#u64) (hhd : (L.epQ s n).head = t) (ht0 : t ≠ 0#u64) :
    (do
      let next ← tcbqueue.next_of st s .Ep t
      let s1 ← notification.ntfn_dequeue st s n t
      let s2 ← sched.set_thread_state st s1 t sched.TS_RESTART
      let s3 ← notification.unblock_sporadic st s2 t
      let s4 ← sched.possible_switch_to st s3 t
      ok (ControlFlow.cont (β := β) (s4, next, fuel1))) ⦃ r => ∃ s4 next, r = .cont (s4, next, fuel1) ∧
        BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4 ∧ LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s4 ∧
        RndQ st T n t s s4 next ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hT := h0.tcbs
  obtain ⟨xs, hE, hq, hm, -, -⟩ := eps_list h0 (Or.inr hH)
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil fun e => ht0 (by rw [← hhd]; exact (hq.empty_iff hT).2 e)
  have hy : y = t := by rw [← hhd, hq.head]; rfl
  subst hy
  obtain ⟨hbe, hbl⟩ := hm y List.mem_cons_self
  have hyT := hq.mem y List.mem_cons_self
  have hds : L.mem s (stA y) = sched.TS_BLOCKED_ON_NTFN := by
    have := ntfn_head h0 hH hst; rw [hhd] at this; exact this.2.2
  have hyA := hB.sact y hyT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbl))))))
  unfold tcbqueue.next_of
  step with tcbqueue.next.spec as ⟨next, enext⟩
  have hdq := notification.ntfn_dequeue.inv s y Q R h0 hyT (by simp) hbl
  rw [hbe] at hdq
  refine WP.spec_bind (WP.spec_and hdq (notification.ntfn_dequeue.rel s n y _ hT hE hq List.mem_cons_self)) ?_
  rintro s1 ⟨⟨h1, f1, o1, n1, k1, c1, nc1⟩, hq1, hst1⟩
  rw [List.erase_cons_head] at hq1 hst1
  obtain ⟨hB1, hX1, hS1, hSg1, -, -, -⟩ := frame_bx h0 hB hX hS hSg f1 o1 n1 k1 (TmFr.mk0
    ⟨k1, fun z hz K a b c => f1 z hz K (by omega) c (by omega) (by omega), fun c hc o ho => nc1 c hc o (by omega)
      (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩)
  have g1 := LvF.of_dq C k1 c1 n1 nc1 f1 o1
  have C1 := C.of_lv g1
  have st1 : L.mem s1 (stA y) = sched.TS_BLOCKED_ON_NTFN := by
    rw [stA_eq, f1 y hyT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hds
  obtain ⟨-, -, r3, -, r6⟩ := ts_vals
  refine WP.spec_bind (WP.spec_and (sts_all s1 y _ Q R h1 hB1 hX1 hS1 hSg1 hyT not_blocked_restart restart_ne
    (Or.inl (Or.inr rfl)) (hX1.noref (hT y hyT) (by rw [st1]; exact blocked_ne_reply (Or.inr (Or.inr rfl)))
      (by rw [st1, r3, r6]; decide))
    ⟨fun _ _ _ _ _ => runnable_restart, fun _ _ _ => runnable_restart, fun _ => runnable_restart⟩)
    (WP.spec_and (sched.set_thread_state.lv C1 y _ hyT)
      (sched.set_thread_state.kw (Sg := Sg) (Scs := Scs) (Z := Z) (Es := ∅) s1 y _ h1 hyT))) ?_
  rintro s2 ⟨⟨h2, hB2, hX2, hS2, hSg2, st2, k2⟩, g2, fw2⟩
  have h2' : SchedQueuesInv st T Cs Ω H s2 Q R := h2.congrX empty_congr'
  have C2 := C1.of_lv g2
  refine WP.spec_bind (WP.spec_and (endpoint.unblock_sporadic.all s2 y h2' hB2 hX2 hS2 hSg2 hyT)
    (WP.spec_and (notification.unblock_sporadic.lv s2 y C2 h2' hX2 hS2 hyT)
      (notification.unblock_sporadic.kw (Es := ∅) s2 y h2' hX2 hS2 hyT))) ?_
  rintro s3 ⟨⟨h3, hB3, hX3, hS3, hSg3, -, -, -, fk3, -⟩, g3, fw3⟩
  have st3 : L.mem s3 (stA y) = sched.TS_RESTART := by
    rw [stA_eq, fk3 y hyT _ (by simp) (by simp), ← stA_eq]; exact st2
  have esc3 : L.mem s3 (scA y) = L.mem s (scA y) := by
    rw [scA_eq, fk3 y hyT _ (by simp) (by simp), ← scA_eq, k2.scf hyT, scA_eq,
      f1 y hyT _ (by simp) (by simp) (by simp) (by simp)]
  have C3 := C2.of_lv g3
  refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.sch (Sg := Sg) s3 y Q R h3 hB3 hSg3 hyT
    (by rw [st3]; exact runnable_restart) (by rw [esc3]; exact hyA))
    (WP.spec_and (sched.possible_switch_to.kw (Sg := Sg) (Scs := Scs) (Z := Z) (Es := ∅) s3 y h3 hyT)
      (sched.possible_switch_to.fld (Sg := Sg) s3 y h3 hB3 hSg3 hyT (K := 3336#u64) (by simp) (by simp)
        (by simp) (by simp)))) ?_
  rintro s4 ⟨⟨p4, -, -⟩, fw4, fb4⟩
  have f14 : Foot st T Cs Sg Scs Z ∅ s1 s4 := fw2.trans (fw3.trans fw4)
  obtain ⟨eh, et⟩ := f14.epQ h1 hX1.1 hSg1.sub (Or.inr hH)
  have es : L.epState s4 n = L.epState s1 n := by simp only [LawfulStore.epState, et]
  have hnext : next = ys.headD 0#u64 := by rw [enext]; exact hq.head_next
  refine (WP.spec_ok _).2 ⟨s4, next, rfl, ⟨p4.inv, p4.bnd, hX3.fr p4.fr, hS3.fr p4.fr, hSg3.fr p4.fr⟩,
    (((g1.trans g2).trans g3).trans (LvF.of_fr C3 p4.fr)).mono (by lvx_sub), ⟨fun hn0 => ?_, fun hn0 => ?_,
    (p4.fr.st y hyT).trans st3, fun z hz hzy => ?_⟩⟩
  · have hys0 : ys ≠ [] := fun e => hn0 (by rw [hnext, e]; rfl)
    refine ⟨by rw [es, hst1, if_neg hys0, hst], ?_⟩
    rw [show (L.epQ s4 n).head = L.mem s4 (epHeadA n) from rfl, eh, show L.mem s1 (epHeadA n) = (L.epQ s1 n).head
      from rfl, hq1.head, hnext]
  · have hys0 : ys = [] := by
      cases ys with
      | nil => rfl
      | cons z zs =>
        exfalso
        have := hq1.ne0 hT z List.mem_cons_self
        exact this (by rw [← hn0, hnext]; rfl)
    rw [es, hst1, if_pos hys0]; decide
  · rw [blockA_eq, fb4 z hz, fk3 z hz _ (by simp) (by simp),
      k2.fld z hz _ (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hzy),
      f1 z hz _ (by simp) (by simp) (by simp) (by simp)]

/-- (gen 89) **A round of `cancel_all_signals` is monotone**: its thread was not `INACTIVE` (blocked on the
notification) and ends restarted, not blocked; the other threads keep their `STATE` and `BLOCK_OBJ` words; no reply
word is written. -/
theorem StBM.cas {s s4 : S} {n t next : U64} (hbl : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (g : LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s4) (R : RndQ st T n t s s4 next) : StBM st T Rp s s4 := by
  have kst : ∀ y ∈ T, y ≠ t → L.mem s4 (stA y) = L.mem s (stA y) := fun y hy hyt => by
    rw [stA_eq]; exact g.t y hy 3328#u64 (by unfold LvO; simp) fun e => hyt e.1
  refine ⟨fun y hy h => ?_, fun y hy hb => ?_, fun r hr _ h => ?_⟩
  · by_cases e : y = t
    · subst e; exact hbl
    · rwa [kst y hy e] at h
  · have hyt : y ≠ t := fun e => by subst e; rw [R.st] at hb; exact not_blocked_restart hb
    exact ⟨kst y hy hyt, R.blk y hy hyt⟩
  · have e : L.mem s4 (rTcbA r) = L.mem s (rTcbA r) :=
      g.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e
    rwa [e] at h

/-- (gen 89) **The `cancel_all_signals` loop with its monotone words** (`StBM`, round by round `StBM.cas`); the
gen-79 loop `notification.cancel_all_signals_loop.lv` is its corollary (proof moved). -/
theorem notification.cancel_all_signals_loop.lvm (s : S) (n t fuel : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hH : H n = some .ntfn)
    (ht : t ≠ 0#u64 → L.epState s n = 1#u64 ∧ (L.epQ s n).head = t) (hz : t = 0#u64 → L.epState s n ≠ 1#u64)
    (hq : QLe st T s n fuel.val) :
    notification.cancel_all_signals_loop st s n t fuel ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      LvF st T Cs Rp Scs Nt LvX.sts s s' ∧ L.epState s' n ≠ 1#u64 ∧ BorK st T s s' ∧ StBM st T Rp s s' ⦄ := by
  unfold notification.cancel_all_signals_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac x.1 ∧ LvF st T Cs Rp Scs Nt LvX.sts s x.1 ∧
      (x.2.1 ≠ 0#u64 → L.epState x.1 n = 1#u64 ∧ (L.epQ x.1 n).head = x.2.1) ∧
      (x.2.1 = 0#u64 → L.epState x.1 n ≠ 1#u64) ∧ QLe st T x.1 n x.2.2.val ∧ BorK st T s x.1 ∧
      StBM st T Rp s x.1)
  · rintro ⟨s1, t1, f1⟩ ⟨hb1, hf1, ht1, hz1, hq1, hk1, hm1⟩
    simp only at hb1 hf1 ht1 hz1 hq1 hk1 hm1
    unfold notification.cancel_all_signals_loop.body
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · rename_i hb
      exact (WP.spec_ok _).2 ⟨hb1, hf1, hz1 (by simpa [eb] using hb), hk1, hm1⟩
    rename_i hb
    have ht0 : t1 ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hst1, hhd1⟩ := ht1 ht0
    split
    · rename_i hfuel
      step as ⟨fuel1, efuel⟩
      refine WP.spec_mono (cas_round.lv (β := S) s1 n t1 fuel1 hb1 hH hst1 hhd1 ht0) ?_
      rintro r ⟨s4, next, rfl, hb4, g4, R4⟩
      have hf : f1.val = fuel1.val + 1 := by scalar_tac
      have hq1' : QLe st T s1 n (fuel1.val + 1) := by rw [hf] at hq1; exact hq1
      have hnh := ntfn_head hb1.1.choose_spec.choose_spec hH hst1
      rw [hhd1] at hnh
      have hds : L.mem s1 (stA t1) ≠ sched.TS_BLOCKED_ON_REPLY := by
        rw [hnh.2.2]; exact blocked_ne_reply (Or.inr (Or.inr rfl))
      have hk4 : BorK st T s1 s4 := BorK.of_eq t1 hds fun z hz hzt => by
        rw [stA_eq]; exact g4.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1
      refine ⟨hb4, (hf1.trans g4).mono (LvX.sts_le t1), R4.nx, R4.nz,
        QLe.round hb1.1.choose_spec.choose_spec hb4.1.choose_spec.choose_spec (Or.inr hH) hq1' ht0 hhd1
          (fun z hz hzt => by
            rw [stA_eq]; exact g4.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
          R4.blk (by rw [R4.st]; exact not_blocked_restart), hk1.trans hk4,
        hm1.trans (StBM.cas (by rw [hnh.2.2]; exact blocked_ne_inactive (Or.inr (Or.inr rfl))) g4 R4),
        by simp only; omega⟩
    · rename_i hfuel
      exfalso
      have h0f : f1.val = 0 := by scalar_tac
      obtain ⟨xs, -, hqx, -, -, -⟩ := eps_list hb1.1.choose_spec.choose_spec (Or.inr hH)
      have := hq1 xs hqx
      rw [h0f, Nat.le_zero, List.length_eq_zero_iff] at this
      subst this
      exact ht0 (by rw [← hhd1, hqx.head]; rfl)
  · exact ⟨h, LvF.refl _ _, ht, hz, hq, BorK.refl _ _, StBM.refl s⟩

/-- **The `cancel_all_signals` loop** writes `STATE` words only and leaves the notification not waiting: the queue
is never longer than the fuel, so the loop ends on an empty queue. -/
theorem notification.cancel_all_signals_loop.lv (s : S) (n t fuel : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hH : H n = some .ntfn)
    (ht : t ≠ 0#u64 → L.epState s n = 1#u64 ∧ (L.epQ s n).head = t) (hz : t = 0#u64 → L.epState s n ≠ 1#u64)
    (hq : QLe st T s n fuel.val) :
    notification.cancel_all_signals_loop st s n t fuel ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      LvF st T Cs Rp Scs Nt LvX.sts s s' ∧ L.epState s' n ≠ 1#u64 ∧ BorK st T s s' ⦄ :=
  WP.spec_mono (notification.cancel_all_signals_loop.lvm s n t fuel h hH ht hz hq) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- (gen 89) **`cancel_all_signals n` with its monotone words** (the loop's `StBM`; `reschedule_required` keeps every
`STATE` word (`Fr`), every `BLOCK_OBJ` word (`fldX`) and every reply word); `notification.cancel_all_signals.lv` is
its corollary (proof moved). -/
theorem notification.cancel_all_signals.lvm (s : S) (n : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hH : H n = some .ntfn) :
    notification.cancel_all_signals st s n ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      LvF st T Cs Rp Scs Nt LvX.sts s s' ∧ L.epState s' n ≠ 1#u64 ∧ BorK st T s s' ∧ StBM st T Rp s s' ⦄ := by
  have C := LvC.of_blk h
  unfold notification.cancel_all_signals
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  split
  · rename_i hw
    refine (WP.spec_ok _).2 ⟨h, LvF.refl _ _, fun e => ?_, BorK.refl _ _, StBM.refl s⟩
    rw [← hv] at e
    simp [e, obj.NTFN_WAITING] at hw
  rename_i hw
  have hst : L.epState s n = 1#u64 := by
    rw [← hv]; have := hw; simp [obj.NTFN_WAITING] at this; exact UScalar.eq_of_val_eq (by simpa using this)
  step with notification.get_queue.spec as ⟨q, eq⟩
  subst eq
  have h0 := h.1.choose_spec.choose_spec
  obtain ⟨xs, -, hqx, -, -, hemp⟩ := eps_list h0 (Or.inr hH)
  refine WP.spec_bind (notification.cancel_all_signals_loop.lvm s n _ _ h hH (fun _ => ⟨hst, rfl⟩)
    (fun e => (hemp ((hqx.empty_iff h0.tcbs).1 e)).2 hH) fun ys hy => ?_) ?_
  · have := QLe.start (st := st) (s := s) (n := n) h0.tcbs ys hy
    have : (2 : Nat) ^ 52 ≤ layout.WALK_FUEL.val := by
      simp [layout.WALK_FUEL]; first | decide | (simp [U64.rMax]) | (unfold U64.rMax; simp) | scalar_tac
    omega
  rintro s1 ⟨h1, g1, e1, k1, m1⟩
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := h1
  refine WP.spec_mono (WP.spec_and (sched.reschedule_required.schX (Sg := Sg) s1 Q1 R1 q1 hB1 hSg1)
    (WP.spec_and (sched.reschedule_required.blk s1 ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩)
      (sched.reschedule_required.fldX (Sg := Sg) s1 Q1 R1 q1 hB1 hSg1 (K := 3336#u64) (by simp) (by simp)
        (by simp) (by simp)))) ?_
  rintro s2 ⟨⟨-, -, f2, -⟩, ⟨h2, fw2⟩, fb2⟩
  obtain ⟨-, et⟩ := fw2.epQ q1 hX1.1 hSg1.sub (Or.inr hH)
  have g2 := LvF.of_fr (C.of_lv g1) f2 (Rp := Rp) (Nt := Nt)
  refine ⟨h2, (g1.trans g2).mono ⟨fun _ _ h => h.elim id False.elim,
    fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim, fun _ _ h => h.elim id False.elim⟩, ?_,
    k1.trans (BorK.of_lv g2 fun _ _ h => h.elim), m1.trans ⟨fun t ht hs => by rwa [f2.st t ht] at hs,
      fun y hy _ => ⟨f2.st y hy, by rw [blockA_eq]; exact fb2 y hy⟩, fun r hr _ hs => ?_⟩⟩
  · show L.mem s2 (epTSA n) &&& 3#u64 ≠ 1#u64
    rw [et]; exact e1
  · have e : L.mem s2 (rTcbA r) = L.mem s1 (rTcbA r) :=
      g2.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun e => False.elim e
    rwa [e] at hs

/-- **`cancel_all_signals n`** writes `STATE` words only and leaves `n` not waiting (`notification.rs:187–204`). -/
theorem notification.cancel_all_signals.lv (s : S) (n : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hH : H n = some .ntfn) :
    notification.cancel_all_signals st s n ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      LvF st T Cs Rp Scs Nt LvX.sts s s' ∧ L.epState s' n ≠ 1#u64 ∧ BorK st T s s' ⦄ :=
  WP.spec_mono (notification.cancel_all_signals.lvm s n h hH) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## The notification finaliser -/

/-- **The notification finaliser's written set**: `n`'s own words, one SC's `NTFN` word, `STATE` and `BOUND_NTFN`
fields. -/
def FinNtX (n : U64) : LvX :=
  ⟨fun _ k => k = 3328 ∨ k = 3368, fun _ k => k = 40, fun a _ => a = n, fun _ _ => False⟩

section ntTop
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

/-- **The final notification cap's finalisation, exactly** (`objects.rs` `finalise_cap_object`, `Notification`
arm): `maybe_unbind_ntfn`, `unbind_maybe_notification`, `cancel_all_signals`. -/
theorem fin_ntfn.lv (s : S) (a : A) (n b0 : U64) (b1 b2 : Bool) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hn : n ∈ Nt) (hH : H n = some .ntfn) :
    objects.finalise_cap_object st ar s a (.Notification n b0 b1 b2) true ⦃ r =>
      LvF st T Cs Rp Scs Nt (FinNtX n) s r.2.1 ∧ L.mem r.2.1 (ntfnBtA n) = 0#u64 ∧
      L.mem r.2.1 (ntfnScA n) = 0#u64 ∧ L.epState r.2.1 n ≠ 1#u64 ∧ BorK st T s r.2.1 ⦄ := by
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  refine WP.spec_bind (WP.spec_and (schedcontext.maybe_unbind_ntfn.blk s n h hn)
    (schedcontext.maybe_unbind_ntfn.lv s n h hn)) ?_
  rintro s1 ⟨⟨h1, -⟩, g1, v1⟩
  refine WP.spec_bind (WP.spec_and (notification.unbind_maybe_notification.blkF s1 n h1 hn)
    (notification.unbind_maybe_notification.lv s1 n h1 hn)) ?_
  rintro s2 ⟨⟨h2, -⟩, g2, v2⟩
  refine WP.spec_bind (notification.cancel_all_signals.lv s2 n h2 hH) ?_
  rintro s3 ⟨-, g3, v3, k3⟩
  have oB : LvNO layout.ntfn.BOUND_TCB.val := Or.inl (by simp [layout.ntfn.BOUND_TCB])
  have oS : LvNO layout.ntfn.SC.val := Or.inr (by simp [layout.ntfn.SC])
  refine (WP.spec_ok _).2 ⟨((g1.trans g2).trans g3).mono ?_, (g3.n n hn _ oB id).trans v2,
    ((g3.n n hn _ oS id).trans (g2.n n hn _ oS ?_)).trans v1, v3,
    (BorK.of_lv (g1.trans g2) fun y k hk e => by
      subst e; simp [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk).trans k3⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x k hk <;>
      simp only [FinNtX, LvX.sts, LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none] at hk ⊢ <;> tauto
  · simp [LvX.u, LvX.nt, LvX.tc, LvX.none, layout.ntfn.SC]

/-- **A final notification cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the notification
dead** (Architect ruling of 2026-11-28 16:33Z, item 1). -/
theorem fin_ntfn.live (s : S) (a : A) (n b0 : U64) (b1 b2 : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hn : n ∈ H.ntfns)
    (hH : H n = some .ntfn) (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Notification n b0 b1 b2) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 n ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  refine WP.spec_mono (WP.spec_and (fin_ntfn.lv s a n b0 b1 b2 h hn hH)
    (K8.fin_ntfn.blk s a n b0 b1 b2 true h hn hH)) ?_
  rintro r ⟨⟨f, vb, vs, ve, kB⟩, -, -, -, fk⟩
  have kO : OSKeep st OS s r.2.1 := OSKeep.of_kw7 hOS h.1.choose_spec.choose_spec h.2.2.2.2.sub hSA
    (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact Or.inr hH) (WritesIn.mono fk fun _ hb => K8.KW.to7 hb)
  refine ⟨⟨Y.dbg.lv hz f fun y j hj => ?_, Y.yld.lv hX.2.2.yt f (fun y j hj => ?_) fun c j hj => ?_⟩,
    VR.lv hX.2.1 f (fun c j hj => ?_) (fun _ _ hj => hj) kB,
    Ly.of_ub f.ksb f.idle (f.idleSc h.1.choose_spec.choose_spec.idleT (by simp [FinNtX])) (UBm.keepO kO), ?_⟩
  · simp only [FinNtX] at hj; omega
  · simp only [FinNtX] at hj; omega
  · simp only [FinNtX] at hj; omega
  · simp only [FinNtX] at hj; omega
  · rintro (⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, hl⟩ | ⟨hk, -⟩ | ⟨⟨z, hk⟩, -⟩)
    · rw [hH] at hk; cases hk
    · rw [hH] at hk; cases hk
    · rcases hl with e | e | e
      · exact ve e
      · exact e vb
      · exact e vs
    · rw [hH] at hk; cases hk
    · rw [hH] at hk; cases hk

end ntTop

end ST
end R
end W7

end

end Fl4ProofsA64.P1
