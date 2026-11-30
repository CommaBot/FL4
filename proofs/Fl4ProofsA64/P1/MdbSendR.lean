/-
P1 (aarch64, gen 122): **IPC part 3, second half (first part) — `send_ipc`'s receive-branch tail steps on
MdbSendL's `SndT`** (gen-122 ruling item 1).

* **`ValidReplies.push`** (the new reply-stack step): a reply `i` on no stack (its `TCB` word null) pushed on top of
  the SC `c`'s stack — `i` names its caller `t` (blocked on reply), `c`'s `REPLY` word names `i`, `i`'s `NEXT` names
  `c` with the head bit, `i`'s `PREV` the old top `i2`, and `i2`'s `NEXT` names `i` without it; every other link
  word kept. A reply blocked at the start is not `i` (its `TCB` word is not null), so it stays blocked; the old top
  `i2` is blocked (S1), is not `i`, and carried the head bit (S1), so no other reply's `PREV` names it and no other
  SC's top is it; nothing named `i` before (every named reply is blocked). The rank: `i` at `0`, every other reply one
  above its old rank. **`ValidReplies.pushN`**: the same without the push (only `i`'s `TCB` word written).
* Builders: **`SndT.ofLv`** (an `LvF X` step writing only `STATE` words / reply `TCB` words of objects of `E`, with its
  `K8` footprint and `ValidReplies` after, is a `SndT E` step), **`SndT.ofNone`** (no liveness word written).
* Atomic frames: **`sched.schedule_tcb.lvn`**, **`sched.set_blocked_on_reply.lvv`** (`STATE`, `REPLY_OBJ`, the
  action word; with its `K8` footprint), **`ipc.reply_push.lvN`** (`reply_push` when no SC is donated: the reply's
  `TCB` word and the caller's `STATE` word).
* Tail steps: **`sched.set_thread_state.snd`** (any thread not blocked on reply: the caller `INACTIVE`, the receiver
  `RUNNING`), **`ipc.reply_push.sndN`** (`reply_push` with no donation: QueueIpc's `reply_push.ipc` for `BlkOK`,
  `ValidReplies.pushN`), **`endpoint.unblock_sporadic.snd`**, **`sched.possible_switch_to.snd`**.

The donating arm of `reply_push` (the caller's SC pushed and donated to the receiver) is not covered here:
`ValidReplies.push` is its stack step; its `K8` footprint needs `BlkOK` at the state before `schedcontext.donate`
(QueueFoot8's `K8.schedcontext.donate.kw8`), which QueueIpc's `reply_push.ipc` proves internally but does not export
(handoff §126).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbSendL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## Atomic frames (generic sets) -/

section atom
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Es : Set U64}
variable {A : Type _} {ar : machine.Arch A}
variable {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **`schedule_tcb t`** writes at most the action word: no liveness word. -/
theorem sched.schedule_tcb.lvn (t : U64) :
    sched.schedule_tcb st s t ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := by
  have ok0 : (ok s : Result S) ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ⦄ := (WP.spec_ok _).2 (LvF.refl _ _)
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, et1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec as ⟨b1, eb1⟩
      split
      · exact ok0
      · refine WP.spec_mono (sched.set_action.spec _ _) fun s2 e2 => ?_
        rw [e2]
        exact LvF.wrNd C (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)
    · exact ok0
  · exact ok0

/-- **`set_blocked_on_reply t r`, exactly**: the frame `tc t 3328` (the `REPLY_OBJ` word is no liveness word), `t`
blocked on reply, the `K8` footprint. -/
theorem sched.set_blocked_on_reply.lvv (t r : U64) (ht : t ∈ T) :
    sched.set_blocked_on_reply st s t r ⦃ s' => LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s s' ∧
      L.mem s' (stA t) = sched.TS_BLOCKED_ON_REPLY ∧ K8.Foot st T Cs Sg Scs Z Es s s' ⦄ := by
  have hT := C.tcb
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr _ t r) fun s2 e2 => ?_
  subst e2
  have g1 : LvF st T Cs Rp Scs Nt (LvX.tc t 3328) s (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) := by
    rw [stA_eq]; exact LvF.wrT C ht (K0 := 3328#u64) (by simp) (by simp) (by simp)
  have v1 : L.mem (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (stA t) = sched.TS_BLOCKED_ON_REPLY := by
    rw [stA_eq]; exact L.mem_wr_same (C.al_t ht (K := 3328#u64) (by unfold LvO; simp))
  have C1 := C.wr (stA t) sched.TS_BLOCKED_ON_REPLY
  have g2 : LvF st T Cs Rp Scs Nt LvX.none (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY)
      (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (wa t 3360#u64) r) :=
    (LvF.wrT C1 ht (K0 := 3360#u64) (v := r) (by simp) (by simp) (j := 3360) (by simp)).junk
      (fun _ _ e => by rw [e.2]; unfold LvO; decide) (fun _ _ e => (e : False).elim)
      (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)
  have C2 := C1.wr (wa t 3360#u64) r
  have f1 : K8.Foot st T Cs Sg Scs Z Es s (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) := by
    rw [stA_eq]; exact K8.foot_field hT ht (by simp) (by simp) (by simp) (by simp)
  have f2 : K8.Foot st T Cs Sg Scs Z Es (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY)
      (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (wa t 3360#u64) r) :=
    K8.foot_field (K := 3360#u64) hT ht (by simp) (by simp) (by simp) (by simp)
  refine WP.spec_mono (WP.spec_and (sched.schedule_tcb.lvn C2 t)
    (K8.sched.schedule_tcb.kw8 (Sg := Sg) (Scs := Scs) (Z := Z) (Es := Es) _ t (C2.nodes _ C2.cur) C2.cur))
    fun s3 ⟨g3, f3⟩ => ⟨((g1.trans g2).trans g3).mono (by
      refine ⟨fun y k hk => ?_, fun _ _ hk => ?_, fun _ _ hk => ?_, fun _ _ hk => ?_⟩
      · rcases hk with (hk | hk) | hk
        · exact hk
        · exact (hk : False).elim
        · exact (hk : False).elim
      all_goals rcases hk with (hk | hk) | hk <;> exact (hk : False).elim),
    (by rw [stA_eq, g3.t t ht 3328#u64 (by unfold LvO; simp) id, g2.t t ht 3328#u64 (by unfold LvO; simp) id,
      ← stA_eq]; exact v1),
    (f1.trans f2).trans f3⟩

/-- **`reply_push` when no SC is donated** (the caller has none, the callee has one, or no donation asked): the
reply's `TCB` word names the caller, which is blocked on reply; the frame and the `K8` footprint. -/
theorem ipc.reply_push.lvN (a : A) (caller callee r : U64) (cd : Bool) (hcl : caller ∈ T) (hce : callee ∈ T)
    (hr : r ∈ Rp) (hnd : L.mem s (scA caller) = 0#u64 ∨ L.mem s (scA callee) ≠ 0#u64 ∨ cd = false) :
    ipc.reply_push st ar s a caller callee r cd ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt ((LvX.rp r 0).u (LvX.tc caller 3328)) s s' ∧ L.mem s' (rTcbA r) = caller ∧
      L.mem s' (stA caller) = sched.TS_BLOCKED_ON_REPLY ∧ K8.Foot st T Cs Sg Scs Z Es s s' ⦄ := by
  have oT : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  unfold ipc.reply_push
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  step with obj.Reply.set_tcb.spec as ⟨s1, e1⟩
  subst e1
  have g1 : LvF st T Cs Rp Scs Nt (LvX.rp r 0) s (L.wr s (rTcbA r) caller) :=
    LvF.wrR C (v := caller) hr (o0 := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
      (j := 0) (by simp [layout.reply.TCB])
  have v1 : L.mem (L.wr s (rTcbA r) caller) (rTcbA r) = caller := L.mem_wr_same (C.al_r hr oT)
  have f1 : K8.Foot st T Cs Sg Scs Z Es s (L.wr s (rTcbA r) caller) :=
    K8.foot_wr (C.al_r hr oT) (K8.kw_sg (C.obj.tcbW hr))
  refine WP.spec_bind (sched.set_blocked_on_reply.lvv (C.wr _ _) (Es := Es) caller r hcl) fun s2 ⟨g2, v2, f2⟩ => ?_
  have g := g1.trans g2
  have post : (ok (s2, a) : Result (S × A)) ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt ((LvX.rp r 0).u (LvX.tc caller 3328)) s s' ∧ L.mem s' (rTcbA r) = caller ∧
      L.mem s' (stA caller) = sched.TS_BLOCKED_ON_REPLY ∧ K8.Foot st T Cs Sg Scs Z Es s s' ⦄ :=
    (WP.spec_ok _).2 ⟨g, (g2.r r hr _ oT id).trans v1, v2, f1.trans f2⟩
  have e2 : L.mem s2 (scA callee) = L.mem s (scA callee) := by
    rw [scA_eq]
    exact g.t callee hce 3464#u64 (by unfold LvO; simp)
      fun hk => hk.elim (fun e => (e : False).elim) fun e => by have := e.2; simp at this
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · exact post
  rename_i hb
  have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  split
  · rename_i hi1
    split
    · rename_i hcd
      exfalso
      rcases hnd with e | e | e
      · exact hi0 (by rw [ei]; exact e)
      · exact e (by rw [← e2, ← ei1, hi1])
      · rw [e] at hcd; exact absurd hcd (by decide)
    · exact post
  · exact post

end atom

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

/-! ## The reply-stack push -/

/-- **`ValidReplies` across a step writing only the reply `i`'s `TCB` word** (null at `s`), the other link words
kept and the threads blocked on reply kept so. -/
theorem ValidReplies.pushN {s s' : S} {i : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv0 st H.tcbs H.replies H.scs s) (ht0 : L.mem s (rTcbA i) = 0#u64)
    (ks : ∀ c ∈ H.scs, L.mem s' (scReplyA c) = L.mem s (scReplyA c))
    (kn : ∀ r ∈ H.replies, L.mem s' (rNextA r) = L.mem s (rNextA r))
    (kp : ∀ r ∈ H.replies, L.mem s' (rPrevA r) = L.mem s (rPrevA r))
    (kt : ∀ r ∈ H.replies, r ≠ i → L.mem s' (rTcbA r) = L.mem s (rTcbA r))
    (bk : BorK st H.tcbs s s') : ValidReplies st H s' :=
  VR.tr (RKeep.same hRI ks kn kp fun r hr _ hb => hb.keep hRI hr (kt r hr fun e => hb.tcb (by rw [e]; exact ht0)) bk)

/-- **The push of a reply on no stack onto an SC's stack** (module docstring). -/
theorem ValidReplies.push {s s' : S} {i c t i2 : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv0 st H.tcbs H.replies H.scs s) (hc : c ∈ H.scs)
    (ht0 : L.mem s (rTcbA i) = 0#u64) (h2 : L.mem s (scReplyA c) = i2)
    (et : L.mem s' (rTcbA i) = t) (t0 : t ≠ 0#u64) (bt : L.mem s' (stA t) = sched.TS_BLOCKED_ON_REPLY)
    (er : L.mem s' (scReplyA c) = i)
    (enh : headBit (L.mem s' (rNextA i)) = true) (enm : L.mem s' (rNextA i) &&& ~~~1#u64 = c)
    (epm : L.mem s' (rPrevA i) &&& ~~~1#u64 = i2)
    (en2 : i2 ≠ 0#u64 → headBit (L.mem s' (rNextA i2)) = false ∧ L.mem s' (rNextA i2) &&& ~~~1#u64 = i)
    (ks : ∀ c' ∈ H.scs, c' ≠ c → L.mem s' (scReplyA c') = L.mem s (scReplyA c'))
    (kn : ∀ r ∈ H.replies, r ≠ i → (i2 ≠ 0#u64 → r ≠ i2) → L.mem s' (rNextA r) = L.mem s (rNextA r))
    (kp : ∀ r ∈ H.replies, r ≠ i → L.mem s' (rPrevA r) = L.mem s (rPrevA r))
    (kt : ∀ r ∈ H.replies, r ≠ i → L.mem s' (rTcbA r) = L.mem s (rTcbA r))
    (bk : BorK st H.tcbs s s') : ValidReplies st H s' := by
  have nbi : ∀ r, RBlk st s r → r ≠ i := fun r hb e => hb.tcb (by rw [e]; exact ht0)
  have bl : ∀ r ∈ H.replies, RBlk st s r → RBlk st s' r := fun r hr hb =>
    hb.keep hRI hr (kt r hr (nbi r hb)) bk
  have bi : RBlk st s' i := ⟨by rw [et]; exact t0, by rw [et]; exact bt⟩
  -- the old top `i2`
  have top : i2 ≠ 0#u64 → i2 ∈ H.replies ∧ RBlk st s i2 ∧ i2 ≠ i ∧
      headBit (L.mem s (rNextA i2)) = true ∧ L.mem s (rNextA i2) &&& ~~~1#u64 = c := fun h0 => by
    have h0' : L.mem s (scReplyA c) ≠ 0#u64 := by rw [h2]; exact h0
    have hb := VR.screp c hc h0'
    have hs := VR.schd c hc h0'
    have hm := hRI.screp c hc h0'
    rw [h2] at hb hs hm
    exact ⟨hm, hb, nbi _ hb, hs.1, hs.2⟩
  obtain ⟨f, hf⟩ := VR.rank
  refine ⟨fun c' hc' h0 => ?_, fun r hr h0 hb => ?_, fun r hr h0 => ?_, fun c' hc' h0 => ?_,
    fun r hr h0 hb => ?_, fun r hr h0 => ?_, ⟨fun x => if x = i then 0 else f x + 1, fun r hr h0 hb => ?_⟩⟩
  · -- S0: an SC's top is blocked
    by_cases e : c' = c
    · rw [e, er]; exact bi
    · rw [ks c' hc' e] at h0 ⊢
      exact bl _ (hRI.screp c' hc' h0) (VR.screp c' hc' h0)
  · -- a reply's non-head `NEXT` is blocked
    by_cases e : r = i
    · rw [e, enh] at hb; exact absurd hb (by decide)
    by_cases e2 : i2 ≠ 0#u64 ∧ r = i2
    · obtain ⟨h0', e2⟩ := e2
      rw [e2, (en2 h0').2]; exact bi
    · have hne : i2 ≠ 0#u64 → r ≠ i2 := fun a b => e2 ⟨a, b⟩
      rw [kn r hr e hne] at h0 hb ⊢
      exact bl _ ((hRI.next r hr h0).2 hb) (VR.rnext r hr h0 hb)
  · -- a reply's `PREV` is blocked
    by_cases e : r = i
    · rw [e, epm] at h0 ⊢
      obtain ⟨hp, hb, -⟩ := top h0
      exact bl _ hp hb
    · rw [kp r hr e] at h0 ⊢
      exact bl _ (hRI.prev r hr h0) (VR.rprev r hr h0)
  · -- S1
    by_cases e : c' = c
    · rw [e, er]; exact ⟨enh, enm⟩
    · rw [ks c' hc' e] at h0 ⊢
      have hv := VR.screp c' hc' h0
      have hs := VR.schd c' hc' h0
      rw [kn _ (hRI.screp c' hc' h0) (nbi _ hv) fun h0' ev => e ?_]
      · exact hs
      · obtain ⟨-, -, -, -, m⟩ := top h0'
        rw [← ev] at m
        exact hs.2.symm.trans m
  · -- S2
    by_cases e : r = i
    · rw [e, enh] at hb; exact absurd hb (by decide)
    by_cases e2 : i2 ≠ 0#u64 ∧ r = i2
    · obtain ⟨h0', e2⟩ := e2
      rw [e2, (en2 h0').2, epm]
    · have hne : i2 ≠ 0#u64 → r ≠ i2 := fun a b => e2 ⟨a, b⟩
      rw [kn r hr e hne] at h0 hb ⊢
      have hw := VR.rnext r hr h0 hb
      rw [kp _ ((hRI.next r hr h0).2 hb) (nbi _ hw)]
      exact VR.nxpv r hr h0 hb
  · -- S3
    by_cases e : r = i
    · rw [e, epm] at h0 ⊢
      exact en2 h0
    · rw [kp r hr e] at h0 ⊢
      have hpb := VR.rprev r hr h0
      have hs := VR.pvnx r hr h0
      rw [kn _ (hRI.prev r hr h0) (nbi _ hpb) fun h0' ep => ?_]
      · exact hs
      · obtain ⟨-, -, -, hh, -⟩ := top h0'
        rw [← ep, hs.1] at hh
        exact absurd hh (by decide)
  · -- the rank
    dsimp only
    by_cases e : r = i
    · rw [e, enh] at hb; exact absurd hb (by decide)
    by_cases e2 : i2 ≠ 0#u64 ∧ r = i2
    · obtain ⟨h0', e2⟩ := e2
      rw [e2, (en2 h0').2, if_pos rfl, if_neg (top h0').2.2.1]
      omega
    · have hne : i2 ≠ 0#u64 → r ≠ i2 := fun a b => e2 ⟨a, b⟩
      rw [kn r hr e hne] at h0 hb ⊢
      have hw := VR.rnext r hr h0 hb
      rw [if_neg e, if_neg (nbi _ hw)]
      have := hf r hr h0 hb
      omega

/-! ## Tail-step builders -/

/-- **An `LvF X` step writing only `STATE` words of threads in `E` and reply `TCB` words of replies in `E`**, with
its `K8` footprint and `ValidReplies` after, is a tail step. -/
theorem SndT.ofLv {X : LvX} {E : U64 → Prop} {Xq : Set U64} {s s' : S} (h : BX Xq, s) (Y : SymL st H Cs s)
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s')
    (hXt : ∀ y k, X.t y k → k = 3328 ∧ E y) (hXc : ∀ c k, ¬ X.c c k) (hXn : ∀ n k, ¬ X.n n k)
    (hXr : ∀ r k, X.r r k → k = 0 ∧ E r)
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s') (VR' : ValidReplies st H s') :
    SndT st H Cs E s s' := by
  have hX := h.2.2.1
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  exact ⟨f, LvK.ofLv g (fun y k hk => (hXt y k hk).2) (fun c k hk => (hXc c k hk).elim)
      (fun n k hk => (hXn n k hk).elim) (fun r hk => (hXr r 0 hk).2), VR',
    ⟨Y.dbg.lv (XInv.dbg hX) g fun y k hk => by rw [(hXt y k hk).1]; decide,
      Y.yld.lv hX.2.2.yt g (fun y k hk => by rw [(hXt y k hk).1]; decide) (fun c k hk => (hXc c k hk).elim)⟩,
    g.idle, g.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => by have := (hXt _ _ hk).1; simp at this⟩

/-- **A step writing no liveness word** is a tail step. -/
theorem SndT.ofNone {E : U64 → Prop} {Xq : Set U64} {s s' : S} (h : BX Xq, s) (VR : ValidReplies st H s)
    (Y : SymL st H Cs s) (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s') : SndT st H Cs E s s' :=
  SndT.ofLv h Y g (fun _ _ e => (e : False).elim) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => (e : False).elim) f
    (ValidReplies.lv VR h.2.2.1.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
      (fun t ht e => by rw [stA_eq, g.t t ht 3328#u64 (by unfold LvO; simp) id, ← stA_eq]; exact e))

/-! ## Tail steps -/

/-- **`set_thread_state t v` of a thread not blocked on reply** is a tail step over `{t}`. -/
theorem sched.set_thread_state.snd {Xq : Set U64} {s : S} (t v : U64) (h : BX Xq, s) (VR : ValidReplies st H s)
    (Y : SymL st H Cs s) (ht : t ∈ H.tcbs) (hnr : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY) :
    sched.set_thread_state st s t v ⦃ s' => SndT st H Cs (fun q => q = t) s s' ∧ L.mem s' (stA t) = v ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, -, hX, -, -⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.lvv C t v ht)
    (K8.sched.set_thread_state.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := EH H) s t v q ht))
    fun s' ⟨⟨g, e⟩, f⟩ => ⟨SndT.ofLv h Y g (fun _ _ hk => ⟨hk.2, hk.1⟩) (fun _ _ e => e) (fun _ _ e => e)
      (fun _ _ e => (e : False).elim) (K8.Foot.d f)
      (ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
        (BorK.of_eq t hnr fun z hz hzt => by
          rw [stA_eq]; exact g.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)), e⟩

set_option maxHeartbeats 2000000 in
/-- **`reply_push` with no donation** (module docstring): a tail step over `{r, caller}` reaching `BlkOK`
(QueueIpc's `reply_push.ipc`), the other threads' `STATE` words and the callee's `SC` word kept. -/
theorem ipc.reply_push.sndN (hA : P0.ArchTotal ar) {Xq : Set U64} {s : S} (a : A) (caller callee r : U64)
    (cd : Bool) (h : BX Xq, s) (VR : ValidReplies st H s) (Y : SymL st H Cs s)
    (hXc : ExcT Xq caller) (hx : caller ∈ Xq ∨ ¬ Blocked (L.mem s (stA caller)))
    (hcl : caller ∈ H.tcbs) (hcq : (L.mem s (inqA caller) &&& sched.Q_QUEUED) = 0#u64)
    (hcr : (L.mem s (inqA caller) &&& sched.Q_RELEASE) = 0#u64) (hca : L.actionW s ≠ caller)
    (hci : L.idleW s ≠ caller)
    (hcold : L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_RECV)
    (hr : r ∈ H.replies) (hr00 : r ≠ 0#u64) (hr0 : L.mem s (rTcbA r) = 0#u64)
    (hce : callee ∈ H.tcbs) (hne : callee ≠ caller) (heq : (L.mem s (inqA callee) &&& sched.Q_QUEUED) = 0#u64)
    (her : (L.mem s (inqA callee) &&& sched.Q_RELEASE) = 0#u64) (hea : L.actionW s ≠ callee)
    (hcei : L.idleW s ≠ callee)
    (hcA : L.mem s (scA caller) ≠ 0#u64 → L.mem s (scA caller) ∈ Ac)
    (hcrv : L.mem s (runVcpuA callee) = 0#u64)
    (hnd : L.mem s (scA caller) = 0#u64 ∨ L.mem s (scA callee) ≠ 0#u64 ∨ cd = false) :
    ipc.reply_push st ar s a caller callee r cd ⦃ s' _ => SndT st H Cs (fun q => q = r ∨ q = caller) s s' ∧
      (BK s') ∧ (∀ y ∈ H.tcbs, y ≠ caller → L.mem s' (stA y) = L.mem s (stA y)) ∧
      L.mem s' (scA callee) = L.mem s (scA callee) ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (ipc.reply_push.ipc hA s a caller callee r cd Q R q hXc hx hB hX hS hSg hcl hcq
    hcr hca hci hcold hr hr00 hr0 hce hne heq her hea hcei hcA hcrv)
    (ipc.reply_push.lvN C (Es := EH H) a caller callee r cd hcl hce hr hnd)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨b', st', -⟩, g, -, -, f⟩ := hh
  have vr : ValidReplies st H s' := VR.pushN hX.2.1.toReplyInv0 hr0
    (fun c hc => g.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) fun hk => hk.elim id id)
    (fun r' hr' => g.r r' hr' _ (by unfold LvRO; simp [layout.reply.NEXT])
      fun hk => hk.elim (fun e => by have := e.2; simp [layout.reply.NEXT] at this) fun e => (e : False).elim)
    (fun r' hr' => g.r r' hr' _ (by unfold LvRO; simp [layout.reply.PREV])
      fun hk => hk.elim (fun e => by have := e.2; simp [layout.reply.PREV] at this) fun e => (e : False).elim)
    (fun r' hr' hne' => g.r r' hr' _ (by unfold LvRO; simp [layout.reply.TCB])
      fun hk => hk.elim (fun e => hne' e.1) fun e => (e : False).elim)
    (BorK.of_eq caller hcold.1 st')
  refine ⟨SndT.ofLv h Y g (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => ⟨e.2, Or.inr e.1⟩)
      (fun _ _ hk => hk.elim id id) (fun _ _ hk => hk.elim id id)
      (fun _ _ hk => hk.elim (fun e => ⟨e.2, Or.inl e.1⟩) fun e => (e : False).elim) (K8.Foot.d f) vr,
    b', st', ?_⟩
  rw [scA_eq]
  exact g.t callee hce 3464#u64 (by unfold LvO; simp)
    fun hk => hk.elim (fun e => (e : False).elim) fun e => by have := e.2; simp at this

/-- **`unblock_sporadic t`** is a tail step (any `E`), the queue invariant kept with its exclusion. -/
theorem endpoint.unblock_sporadic.snd {E : U64 → Prop} {Xq : Set U64} {s : S} (t : U64) (h : BX Xq, s)
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) (ht : t ∈ H.tcbs) :
    endpoint.unblock_sporadic st s t ⦃ s' => SndT st H Cs E s s' ∧ (BX Xq, s') ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (endpoint.unblock_sporadic.all s t q hB hX hS hSg ht)
    (WP.spec_and (endpoint.unblock_sporadic.lv s t C q hX hS ht)
      (K8.endpoint.unblock_sporadic.kw8 (Es := EH H) s t q hX hS ht))) ?_
  rintro s' ⟨⟨q', hB', hX', hS', hSg', -⟩, g, f⟩
  exact ⟨SndT.ofNone h VR Y g (K8.Foot.d f), ⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩⟩

/-- **`possible_switch_to t`** of a runnable thread is a tail step (any `E`). -/
theorem sched.possible_switch_to.snd {E : U64 → Prop} {s : S} (t : U64) (h : BK s) (VR : ValidReplies st H s)
    (Y : SymL st H Cs s) (ht : t ∈ H.tcbs) (hrun : Runnable (L.mem s (stA t)))
    (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac) :
    sched.possible_switch_to st s t ⦃ s' => SndT st H Cs E s s' ∧ (BK s') ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.possible_switch_to.sch s t Q R q hB hSg ht hrun hta)
    (K8.sched.possible_switch_to.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := EH H) s t q ht)) ?_
  rintro s' ⟨⟨p', -, -⟩, f⟩
  exact ⟨SndT.ofNone (Xq := ∅) h VR Y (LvF.of_fr C p'.fr) (K8.Foot.d f),
    ⟨p'.inv, p'.bnd, hX.fr p'.fr, hS.fr p'.fr, hSg.fr p'.fr⟩⟩

end

end ST
end R
end W7

end Fl4ProofsA64.P1
