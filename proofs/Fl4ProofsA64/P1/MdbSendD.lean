/-
P1 (aarch64, gen 123): **IPC part 3, second half (second part) — the donating arm of `reply_push`** (gen-123
ruling item 1, option (a) of handoff §126), on MdbSendL's `SndT`.

* **`K8.schedcontext.donate.kwI8`**: QueueIpcFoot's `schedcontext.donate.kwI` (the donation's footprint from the
  queue invariant alone, the SC's bound thread in no ready or release queue) over QueueFoot8's `K8` words: the stall
  by MdbSigL's `K8.Foot.ofQ` (QueueIpcFoot's `ipiW_q` keeps every TCB field), the old thread's `SC` field by
  `K8.foot_field`, the reschedule by `K8.sched.reschedule_required.kw8`, the tail (QueueIpc's `donate_tail.frame`)
  by `K8.kw_sg` / `K8.kw_field`; with **every other thread's `SC` field kept** (the old thread's and the receiver's
  excepted: the reschedule by MdbLiveR's `sched.reschedule_required.lvq`, the tail by QueueIpc's `donW_keeps`) — for
  `SndT`'s idle `SC` word. `K8.Foot.of0` (QueueFoot's `Foot.of0` over `K8`).
* **`ipc.reply_push.sndD`**: `reply_push caller callee r true` when the caller has an SC `i` and the callee none —
  the reply's `TCB` word, `set_blocked_on_reply` (MdbSendR's `lvv`, QueueIpc's `set_blocked_on_reply.ipc` for the
  queue invariant), the four reply-stack writes (the old top's `NEXT`, the reply's `PREV`, `i`'s `REPLY`, the
  reply's `NEXT` with the head bit: each an `LvF` step by `LvF.wrR` / `LvF.wrC`, a `K8` step by `K8.kw_sg`, the queue
  invariant by `omega_wr`), then `schedcontext.donate i callee` (MdbLiveR's `schedcontext.donate.don` at the state
  after the four writes — `DonP`'s queue invariant without exclusion, `set_blocked_on_reply.ipc` having cleared it —
  and `kwI8`). `ValidReplies` by MdbSendR's `ValidReplies.push` from the start state, the words at the end read
  through `DonK`. A tail step over `{r, caller, callee, i}` and the debug-list members.
* **`ipc.reply_push.snd`**: every arm (`sndN` when no SC is donated, `sndD` otherwise), with QueueIpc's
  `reply_push.ipc` (`BlkOK` after, the other threads' `STATE` words kept, the callee's `SC` word kept or the caller's).
* **`endpoint.send_tail.snd`**: the receiver `RUNNING`, `unblock_sporadic`, `possible_switch_to` (QueueIpc's
  `send_tail` on `SndT`), reaching `BlkOK`.

Not here (handoff §127): the non-call donation of `send_ipc` (`can_donate`, the receiver without SC; needs an `X`
form of MdbLiveR's `donate.don`), the close and the receive-branch top (the transfer's frame beyond `LvF`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbSendR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- A liveness word off a written set (unfolding; the remaining disequalities from the context). -/
local macro "nm_x" : tactic =>
  `(tactic| (simp [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, layout.sc.TCB, layout.sc.REPLY,
    layout.reply.NEXT, layout.reply.TCB, layout.reply.PREV]; try tauto))

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Es : Set U64}
variable {A : Type _} {ar : machine.Arch A}

/-- A `K8` footprint over the empty word sets, widened. -/
theorem K8.Foot.of0 {s1 s2 : S} (f : K8.Foot st T Cs ∅ ∅ Z ∅ s1 s2) : K8.Foot st T Cs Sg Scs Z Es s1 s2 :=
  WritesIn.mono f fun b hb => by
    rcases hb with h | h | hm | ⟨c, hc, -⟩ | ⟨e, he, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd hm (Set.notMem_empty _)
    · exact absurd hc (Set.notMem_empty _)
    · exact absurd he (Set.notMem_empty _)

variable {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

set_option maxHeartbeats 2000000 in
/-- **`donate`'s `K8` footprint from the queue invariant alone**, every other thread's `SC` field kept (module
docstring). -/
theorem K8.schedcontext.donate.kwI8 (hA : P0.ArchTotal ar) (a : A) (sc dst : U64) {X : Set U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} (h : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hSg : SgOK st Ω Sg s) (hD : DbgTz st T Cs s) (hcore : L.mem s (scCoreA sc) ∈ Cs) (hsc : sc ∈ Scs)
    (hdst : dst ∈ T)
    (hi : L.mem s (scTcbA sc) ≠ 0#u64 → L.mem s (scTcbA sc) ∈ T ∧
      (L.mem s (inqA (L.mem s (scTcbA sc))) &&& sched.Q_QUEUED) = 0#u64 ∧
      (L.mem s (inqA (L.mem s (scTcbA sc))) &&& sched.Q_RELEASE) = 0#u64)
    (hrv : L.mem s (runVcpuA dst) = 0#u64) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => K8.FootD st T Cs Sg Scs Z Es s s' ∧
      ∀ y ∈ T, y ≠ L.mem s (scTcbA sc) → y ≠ dst → L.mem s' (scA y) = L.mem s (scA y) ⦄ := by
  have hT := C.tcb
  have hO := C.obj
  have hsub := C.sub
  have hcO : scCoreA sc ∈ Ω := ((objs_omega hO hsub).2 sc hsc).2.1
  have hm : scTcbA sc ∈ Ω := ((objs_omega hO hsub).2 sc hsc).1
  unfold schedcontext.donate
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => K8.Foot st T Cs ∅ ∅ Z ∅ s r.1 ∧
      (∃ Q1 R1, SchedQueuesInvX st T Cs Ω H X r.1 Q1 R1) ∧
      L.mem r.1 (runVcpuA dst) = L.mem s (runVcpuA dst) ∧
      ∀ y ∈ T, y ≠ i → L.mem r.1 (scA y) = L.mem s (scA y)) ?_ ?_
  · split
    · exact (WP.spec_ok _).2 ⟨K8.Foot.refl _, ⟨Q, R, h⟩, rfl, fun _ _ _ => rfl⟩
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hiT, hiq, hir⟩ := hi (by rw [← ei]; exact hi0)
    rw [← ei] at hiT hiq hir
    refine WP.spec_bind (smp.remote_tcb_stall.ipi hA s a i) ?_
    rintro ⟨s2, a2⟩ ⟨s1', w1, w2⟩
    try simp only [WP.uncurry'_pair]
    obtain ⟨q1, f1', k1⟩ := ipiW_q (Z := Z) h w1
    obtain ⟨q2, f2', k2⟩ := ipiW_q (Z := Z) q1 w2
    have kf : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s2 (wa y K) = L.mem s (wa y K) :=
      fun y hy K hK hK8 => (k2 y hy K hK hK8).trans (k1 y hy K hK hK8)
    have f2 : K8.Foot st T Cs ∅ ∅ Z ∅ s s2 :=
      K8.Foot.trans (K8.Foot.ofQ hT f1' fun y hy K h1 h2 _ => k1 y hy K h1 h2)
        (K8.Foot.ofQ hT f2' fun y hy K h1 h2 _ => k2 y hy K h1 h2)
    have iq2 : L.mem s2 (inqA i) = L.mem s (inqA i) := by rw [inqA_eq]; exact kf i hiT _ (by simp) (by simp)
    have rv2 : L.mem s2 (runVcpuA dst) = L.mem s (runVcpuA dst) := by
      rw [runVcpuA]; exact kf dst hdst _ (by simp) (by simp)
    refine WP.spec_bind (sched.dequeue.noop s2 i (by rw [iq2]; exact hiq)) fun s3 e3 => ?_
    subst s3
    refine WP.spec_bind (sched.release_remove.noop s2 i (by rw [iq2]; exact hir)) fun s4 e4 => ?_
    subst s4
    step with obj.Tcb.set_sc.wr as ⟨s5, e5⟩
    subst e5
    have q5 := inv_wr_field (K := 3464#u64) (v := 0#u64) q2 hiT (by simp) (by simp) (by simp)
    have f5 : K8.Foot st T Cs ∅ ∅ Z ∅ s2 (L.wr s2 (scA i) 0#u64) := by
      rw [scA_eq]; exact K8.foot_field hT hiT (by simp) (by simp) (by simp) (by simp)
    have rv5 : L.mem (L.wr s2 (scA i) 0#u64) (runVcpuA dst) = L.mem s (runVcpuA dst) := by
      rw [scA_eq, runVcpuA, L.mem_wr_ne (field_aligned (K := 3464#u64) (hT i hiT) (by simp) (by simp))
        (field_aligned (K := 3672#u64) (hT dst hdst) (by simp) (by simp))
        (fun e => field_ne (K1 := 3464#u64) (K2 := 3672#u64) (hT i hiT) (hT dst hdst) (by simp) (by simp)
          (fun _ => by simp) (UScalar.eq_of_val_eq e))]
      exact rv2
    have sc5 : ∀ y ∈ T, y ≠ i → L.mem (L.wr s2 (scA i) 0#u64) (scA y) = L.mem s (scA y) := fun y hy hyi => by
      rw [scA_eq, scA_eq, rd_ne (field_aligned (K := 3464#u64) (hT i hiT) (by simp) (by simp))
        (field_aligned (K := 3464#u64) (hT y hy) (by simp) (by simp))
        (field_ne (hT i hiT) (hT y hy) (by simp) (by simp) fun e => absurd e.symm hyi)]
      exact kf y hy _ (by simp) (by simp)
    have hk5 : L.ksb (L.wr s2 (scA i) 0#u64) = L.ksb s := (L.ksb_wr _ _ _).trans f2.1
    have C5 : LvC st T Cs Ω Sg Rp Scs Nt Z (L.wr s2 (scA i) 0#u64) := C.of_ksb hk5 ((L.cpu_wr _ _ _).trans f2.2.1)
    have RR : sched.reschedule_required st (L.wr s2 (scA i) 0#u64) ⦃ s6 =>
        K8.Foot st T Cs ∅ ∅ Z ∅ (L.wr s2 (scA i) 0#u64) s6 ∧ (∃ Q1 R1, SchedQueuesInvX st T Cs Ω H X s6 Q1 R1) ∧
        L.mem s6 (runVcpuA dst) = L.mem (L.wr s2 (scA i) 0#u64) (runVcpuA dst) ∧
        ∀ y ∈ T, L.mem s6 (scA y) = L.mem (L.wr s2 (scA i) 0#u64) (scA y) ⦄ :=
      WP.spec_mono (WP.spec_and (WP.spec_and (K8.sched.reschedule_required.kw8 (Sg := ∅) (Scs := ∅) (Es := ∅) _ q5)
          (sched.reschedule_required.inv _ _ _ q5)) (sched.reschedule_required.lvq C5 q5 (hSg.ksb' hk5)))
        fun s6 ⟨⟨f6, ⟨Q6, h6⟩, _, _⟩, g6, _, r6⟩ => ⟨f6, ⟨_, _, h6⟩, r6 dst hdst,
          fun y hy => by rw [scA_eq]; exact g6.t y hy 3464#u64 (by unfold LvO; simp) id⟩
    step with sched.cur_thread.spec as ⟨t1, et1⟩
    step with tcb_eq.blk as ⟨b1, eb1⟩
    refine WP.spec_bind (Pₘ := fun s6 => K8.Foot st T Cs ∅ ∅ Z ∅ (L.wr s2 (scA i) 0#u64) s6 ∧
        (∃ Q1 R1, SchedQueuesInvX st T Cs Ω H X s6 Q1 R1) ∧
        L.mem s6 (runVcpuA dst) = L.mem (L.wr s2 (scA i) 0#u64) (runVcpuA dst) ∧
        ∀ y ∈ T, L.mem s6 (scA y) = L.mem (L.wr s2 (scA i) 0#u64) (scA y)) ?_
      fun s6 ⟨f6, q6, r6, c6⟩ => (WP.spec_ok _).2 ⟨K8.Foot.trans (K8.Foot.trans f2 f5) f6, q6, r6.trans rv5,
        fun y hy hyi => (c6 y hy).trans (sc5 y hy hyi)⟩
    split
    · exact RR
    · step with sched.action.spec as ⟨i1, ei1⟩
      split
      · exact RR
      · exact (WP.spec_ok _).2 ⟨K8.Foot.refl _, ⟨_, _, q5⟩, rfl, fun _ _ => rfl⟩
  rintro ⟨s1, a1⟩ ⟨f1, ⟨Q1, R1, h1⟩, rv1, sc1⟩
  try simp only [WP.uncurry'_pair]
  have D1 : DbgTz st T Cs s1 := K8.Foot0.dbg hT h.nodes f1 hD
  have c1 : L.mem s1 (scCoreA sc) = L.mem s (scCoreA sc) := K8.Foot0.out hT h.nodes f1 (h.omega _ hcO)
  refine WP.spec_mono (donate_tail.frame hA s1 a1 sc dst h1 D1 hO.ksb hsub hsc hdst (by rw [c1]; exact hcore)
    (rv1.trans hrv)) ?_
  rintro ⟨s', a'⟩ ⟨w, -⟩
  try simp only [WP.uncurry'_pair] at w ⊢
  refine ⟨K8.FootD.trans (K8.Foot.d (K8.Foot.of0 f1)) (w.mono fun b hb => ?_), fun y hy hyi hyd => ?_⟩
  · rcases hb with rfl | rfl | rfl | hb
    · exact Or.inl (K8.kw_sg (hO.fixW sc hsc).1)
    · exact Or.inl (by rw [scA_eq]; exact K8.kw_field hdst (by simp) (by simp) (by simp))
    · exact Or.inl (by rw [affA_eq]; exact K8.kw_field hdst (by simp) (by simp) (by simp))
    · exact Or.inr hb
  · rw [scA_eq, (donW_keeps h1.tcbs h1.nodes h1.cur (h1.omega _ hm) hdst w).2.2.2.2 y hy 3464#u64 (by simp)
      (by simp) (by simp) (by simp) (fun e => absurd e hyd), ← scA_eq]
    exact sc1 y hy (by rw [ei]; exact hyi)

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

/-- A reply address or null is even. -/
theorem rp_even {s : S} {Rp : Set U64} {Ω Sg Scs Nt : Set U64} {Z : U64 → Nat} (hO : ObjsOK st Ω Sg Rp Scs Nt Z s)
    {x : U64} (hx : x ≠ 0#u64 → x ∈ Rp) : x.val % 2 = 0 := by
  by_cases h0 : x = 0#u64
  · subst h0; rfl
  · have := (rp_facts hO (hx h0)).1; omega

set_option maxHeartbeats 4000000 in
/-- **`reply_push` with the caller's SC donated to the callee** (module docstring): a tail step over the reply,
the caller, the callee, the caller's SC and the debug-list members. -/
theorem ipc.reply_push.sndD (hA : P0.ArchTotal ar) {Xq : Set U64} {s : S} (a : A) (caller callee r : U64)
    (h : BX Xq, s) (VR : ValidReplies st H s) (Y : SymL st H Cs s)
    (hXc : ExcT Xq caller) (hx : caller ∈ Xq ∨ ¬ Blocked (L.mem s (stA caller)))
    (hcl : caller ∈ H.tcbs) (hcq : (L.mem s (inqA caller) &&& sched.Q_QUEUED) = 0#u64)
    (hcr : (L.mem s (inqA caller) &&& sched.Q_RELEASE) = 0#u64) (hca : L.actionW s ≠ caller)
    (hci : L.idleW s ≠ caller)
    (hcold : L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA caller) ≠ sched.TS_BLOCKED_ON_RECV)
    (hr : r ∈ H.replies) (hr00 : r ≠ 0#u64) (hr0 : L.mem s (rTcbA r) = 0#u64)
    (hce : callee ∈ H.tcbs) (hne : callee ≠ caller) (hcei : L.idleW s ≠ callee)
    (hcA : L.mem s (scA caller) ≠ 0#u64 → L.mem s (scA caller) ∈ Ac)
    (hcrv : L.mem s (runVcpuA callee) = 0#u64)
    (hsd : L.mem s (scA caller) ≠ 0#u64) (hse : L.mem s (scA callee) = 0#u64) :
    ipc.reply_push st ar s a caller callee r true ⦃ s' _ => SndT st H Cs (fun q => q = r ∨ q = caller ∨
      q = callee ∨ q = L.mem s (scA caller) ∨ DbgIT st H.tcbs Cs s q) s s' ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hT := q.tcbs
  have hO := hX.1
  have hz : DbgTz st H.tcbs Cs s := XInv.dbg hX
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  obtain ⟨hiS, hitc, hicr⟩ := hX.2.2.bound caller hcl hsd
  obtain ⟨r32, rt0, rp8, rn16⟩ := rp_facts hO hr
  have oT : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oTc : LvSO layout.sc.TCB.val := by unfold LvSO; simp [layout.sc.TCB]
  unfold ipc.reply_push
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  rw [← ei] at hiS hitc hicr hsd
  step with obj.Reply.set_tcb.spec as ⟨s1, e1⟩
  subst e1
  have g1 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.rp r 0) s (L.wr s (rTcbA r) caller) :=
    LvF.wrR C (v := caller) hr (o0 := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
      (j := 0) (by simp [layout.reply.TCB])
  have v1 : L.mem (L.wr s (rTcbA r) caller) (rTcbA r) = caller := L.mem_wr_same (C.al_r hr oT)
  have f1 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s (L.wr s (rTcbA r) caller) :=
    K8.foot_wr (C.al_r hr oT) (K8.kw_sg (C.obj.tcbW hr))
  refine WP.spec_bind (WP.spec_and (sched.set_blocked_on_reply.lvv (C.wr _ _) (Es := EH H) caller r hcl)
    (sched.set_blocked_on_reply.ipc s caller r Q R q hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00 hr0
      hcA)) fun s2 hh2 => ?_
  obtain ⟨⟨g2, v2, f2⟩, h2, -, hX2, -, hSg2, f2', o2, -, -, -, -⟩ := hh2
  have G2 := g1.trans g2
  have C2 := C.of_lv G2
  have fk2 : ∀ y ∈ H.tcbs, y ≠ caller → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s2 (wa y K) = L.mem s (wa y K) := fun y hy hyc K hK hK8 => f2' y hy K hK hK8 fun e => absurd e hyc
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb; exfalso; rw [eb] at hb; exact hsd (of_decide_eq_true hb)
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  have e1 : i1 = 0#u64 := by rw [ei1, scA_eq, fk2 callee hce hne _ (by simp) (by simp), ← scA_eq]; exact hse
  split
  swap
  · rename_i h1; exact absurd e1 h1
  split
  swap
  · rename_i h1; exact absurd trivial h1
  step with obj.Sc.reply.val as ⟨i2, ei2⟩
  have ei2' : i2 = L.mem s (scReplyA i) := by
    rw [ei2, scReplyA]; exact G2.c i hiS _ oR (by nm_x)
  have hi2 : i2 ≠ 0#u64 → i2 ∈ H.replies := fun h0 => by
    rw [ei2'] at h0 ⊢; exact hX.2.1.screp i hiS h0
  have hi2r : i2 ≠ 0#u64 → i2 ≠ r := fun h0 e => by
    have hb := VR.screp i hiS (by rw [← ei2']; exact h0)
    rw [← ei2', e] at hb; exact hb.tcb hr0
  -- the four stack writes: queue invariant, `K8` footprint, TCB fields, `i`'s core word
  let P : S → Prop := fun u => SchedQueuesInv st H.tcbs Cs H.omega H u Q R ∧
    K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s2 u ∧
    (∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem u (wa y K) = L.mem s2 (wa y K)) ∧
    L.mem u (scCoreA i) = L.mem s2 (scCoreA i)
  have hcal : Aligned (scCoreA i) := (h2.omega _ ((objs_omega hO hSg.sub).2 i hiS).2.1).1
  have W : ∀ (u : S) (b v : U64), P u → b ∈ H.frame → (scCoreA i).val ≠ b.val → P (L.wr u b v) := by
    intro u b v ⟨qu, fu, ku, cu⟩ hb hne'
    obtain ⟨q', -, k'⟩ := omega_wr (v := v) qu (hSg.sub b hb)
    have hba := (qu.omega _ (hSg.sub b hb)).1
    exact ⟨q', K8.Foot.trans fu (K8.foot_wr hba (K8.kw_sg hb)),
      fun y hy K h1 h2 => (k' y hy K h1 h2).trans (ku y hy K h1 h2),
      by rw [L.mem_wr_ne hba hcal (Ne.symm hne')]; exact cu⟩
  have P2 : P s2 := ⟨h2, K8.Foot.refl _, fun _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨-, hct, hcc, -, -, -, hcrp, -⟩ := sc_facts hO hiS
  have hrc : ∀ x ∈ H.replies, ∀ a : U64, x.val ≤ a.val → a.val < x.val + 32 → (scCoreA i).val ≠ a.val :=
    fun x hx a h1 h2 => ((rword_ne_sc hO hx (a := a) ⟨h1, h2⟩ i hiS).2.1).symm
  -- the old top's `NEXT`
  let X3 : LvX := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun a k => i2 ≠ 0#u64 ∧ a = i2 ∧ k = 16⟩
  refine WP.spec_bind (Pₘ := fun s3 => P s3 ∧ LvF st H.tcbs Cs H.replies H.scs H.ntfns X3 s2 s3 ∧
      (i2 ≠ 0#u64 → L.mem s3 (rNextA i2) = (r &&& ~~~1#u64) ||| 0#u64)) ?_ fun s3 ⟨p3, g3, v3⟩ => ?_
  · split
    · rename_i hne0
      have h0 : i2 ≠ 0#u64 := by simpa using hne0
      have hp := hi2 h0
      refine WP.spec_mono (obj.Reply.set_next.val0 s2 i2 r) fun s3 e3 => ?_
      subst e3
      obtain ⟨-, -, -, n16⟩ := rp_facts hO hp
      exact ⟨W _ _ _ P2 (hO.nextW hp) (hrc i2 hp _ (by omega) (by omega)),
        (LvF.wrR C2 hp (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
          (j := 16) (by simp [layout.reply.NEXT])).mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
            fun _ _ h => ⟨h0, h⟩⟩,
        fun _ => L.mem_wr_same (C2.al_r hp oN)⟩
    · rename_i hne0
      have h0 : i2 = 0#u64 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne0; exact hne0
      exact (WP.spec_ok _).2 ⟨P2, (LvF.refl _ _).mono (LvF.none_le _), fun h' => absurd h0 h'⟩
  have C3 := C2.of_lv g3
  refine WP.spec_bind (obj.Reply.set_prev.val s3 r i2) fun s4 e4 => ?_
  subst e4
  have p4 := W _ _ (i2 &&& ~~~1#u64) p3 (hO.prevW hr) (hrc r hr _ (by omega) (by omega))
  have g4 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.rp r 8) s3 (L.wr s3 (rPrevA r) (i2 &&& ~~~1#u64)) :=
    LvF.wrR C3 hr (o0 := layout.reply.PREV) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])
      (j := 8) (by simp [layout.reply.PREV])
  have C4 := C3.of_lv g4
  refine WP.spec_bind (obj.Sc.set_reply.spec _ i r) fun s5 e5 => ?_
  subst e5
  have p5 := W _ _ r p4 (hO.repW i hiS) (by rw [hcc, hcrp]; omega)
  have g5 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.sc i 32) (L.wr s3 (rPrevA r) (i2 &&& ~~~1#u64))
      (L.wr (L.wr s3 (rPrevA r) (i2 &&& ~~~1#u64)) (scReplyA i) r) :=
    LvF.wrC C4 hiS (o0 := layout.sc.REPLY) (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])
      (j := 32) (by simp [layout.sc.REPLY])
  have C5 := C4.of_lv g5
  refine WP.spec_bind (obj.Reply.set_next.val1 _ r i) fun s6 e6 => ?_
  have p6 : P s6 := by
    rw [e6]; exact W _ _ ((i &&& ~~~1#u64) ||| 1#u64) p5 (hO.nextW hr) (hrc r hr _ (by omega) (by omega))
  have g6 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.rp r 16)
      (L.wr (L.wr s3 (rPrevA r) (i2 &&& ~~~1#u64)) (scReplyA i) r) s6 := by
    rw [e6]
    exact LvF.wrR C5 hr (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
      (j := 16) (by simp [layout.reply.NEXT])
  obtain ⟨X, G, hXt, hXc, hXr, hXn⟩ : ∃ X : LvX, LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s6 ∧
      (∀ y k, X.t y k → y = caller ∧ k = 3328) ∧ (∀ c k, X.c c k → c = i ∧ k = 32) ∧
      (∀ x k, X.r x k → x = r ∨ (i2 ≠ 0#u64 ∧ x = i2 ∧ k = 16)) ∧ (∀ n k, ¬ X.n n k) :=
    ⟨_, ((((G2.trans g3).trans g4).trans g5).trans g6),
      fun y k hk => by simp only [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none, false_or, or_false] at hk; exact hk,
      fun c k hk => by simp only [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none, false_or, or_false] at hk; exact hk,
      fun x k hk => by
        simp only [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none, false_or, or_false] at hk
        rcases hk with ((h | h) | h) | h <;> first | exact Or.inl h.1 | exact Or.inr h,
      fun n k hk => by simp only [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none, false_or, or_false] at hk⟩
  have C6 := C.of_lv G
  obtain ⟨q6, f26, k6, c6⟩ := p6
  -- the values at `s6`
  have vt6 : L.mem s6 (rTcbA r) = caller :=
    (((((g2.trans g3).trans g4).trans g5).trans g6).r r hr _ oT
      (by simp [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none, layout.reply.TCB])).trans v1
  have vs6 : L.mem s6 (stA caller) = sched.TS_BLOCKED_ON_REPLY := by
    rw [stA_eq, (((g3.trans g4).trans g5).trans g6).t caller hcl 3328#u64 (by unfold LvO; simp)
      (by simp [X3, LvX.u, LvX.tc, LvX.rp, LvX.sc, LvX.none]), ← stA_eq]
    exact v2
  have vr6 : L.mem s6 (scReplyA i) = r := (g6.c i hiS _ oR (by nm_x)).trans (L.mem_wr_same (C4.al_c hiS oR))
  have vn6 : L.mem s6 (rNextA r) = (i &&& ~~~1#u64) ||| 1#u64 := by rw [e6]; exact L.mem_wr_same (C5.al_r hr oN)
  have vp6 : L.mem s6 (rPrevA r) = i2 &&& ~~~1#u64 :=
    ((g5.trans g6).r r hr _ oP (by nm_x)).trans (L.mem_wr_same (C3.al_r hr oP))
  have vq6 : i2 ≠ 0#u64 → L.mem s6 (rNextA i2) = (r &&& ~~~1#u64) ||| 0#u64 := fun h0 => by
    have := hi2r h0
    exact (((g4.trans g5).trans g6).r i2 (hi2 h0) _ oN fun hk => by
      simp only [LvX.u, LvX.rp, LvX.sc, LvX.none, or_false] at hk
      rcases hk with ⟨e, -⟩ | ⟨e, -⟩ <;> exact this e).trans (v3 h0)
  have vtc6 : L.mem s6 (scTcbA i) = caller := (G.c i hiS _ oTc fun hk => by have := (hXc _ _ hk).2; simp [layout.sc.TCB] at this).trans hitc
  have vcr6 : L.mem s6 (scCoreA i) = L.mem s (scCoreA i) := c6.trans (o2 _ ((objs_omega hO hSg.sub).2 i hiS).2.1
    fun e => hrc r hr _ (by omega) (by omega) (congrArg UScalar.val e))
  have vrv6 : L.mem s6 (runVcpuA callee) = 0#u64 := by
    rw [runVcpuA, k6 callee hce _ (by simp) (by simp), fk2 callee hce hne _ (by simp) (by simp)]; exact hcrv
  have viq6 : L.mem s6 (inqA caller) = L.mem s (inqA caller) := by
    rw [inqA_eq, k6 caller hcl _ (by simp) (by simp)]
    exact f2' caller hcl _ (by simp) (by simp) fun _ => ⟨by simp, by simp, by simp, by simp, by simp⟩
  have D6 : DbgS st H.tcbs Cs s6 := Y.dbg.lv hz G fun y k hk => by rw [(hXt y k hk).2]; decide
  have z6 : DbgTz st H.tcbs Cs s6 := DbgTz.lv hz G fun y k hk => by rw [(hXt y k hk).2]; decide
  have hk6 : L.ksb s6 = L.ksb s := f26.1.trans G2.ksb
  have P6 : DonP st H.tcbs Cs H.omega H.frame H i callee s6 :=
    ⟨⟨Q, R, q6⟩, hSg.ksb' hk6, fun _ => by rw [vtc6]; exact hcl, by rw [vcr6]; exact hicr, vrv6, D6, z6⟩
  refine WP.spec_mono (WP.spec_and (schedcontext.donate.don C6 hA a i callee P6 hiS hce)
    (K8.schedcontext.donate.kwI8 C6 (Es := EH H) hA a i callee q6 (hSg.ksb' hk6) z6 (by rw [vcr6]; exact hicr)
      hiS hce (fun _ => by rw [vtc6, viq6]; exact ⟨hcl, hcq, hcr⟩) vrv6)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨dk, D', -, K'⟩, fd, sk⟩ := hh
  -- the words at the end
  have ks : ∀ c ∈ H.scs, c ≠ i → L.mem s' (scReplyA c) = L.mem s (scReplyA c) := fun c hc hci' =>
    (dk.rep c hc).trans (by rw [scReplyA]; exact G.c c hc _ oR fun hk => hci' (hXc _ _ hk).1)
  have kr : ∀ x ∈ H.replies, ∀ o : U64, LvRO o.val → ¬ X.r x o.val →
      L.mem s' (wa x o) = L.mem s (wa x o) := fun x hx o ho hn => (dk.rp x hx o ho).trans (G.r x hx o ho hn)
  have vr : ValidReplies st H s' := by
    refine VR.push hX.2.1.toReplyInv0 hiS hr0 ei2'.symm ((dk.rp r hr _ oT).trans vt6)
      (fun e => (hT caller hcl).ne0 (by rw [e]; rfl))
      ((dk.sts caller hcl).trans vs6) ((dk.rep i hiS).trans vr6) ?_ ?_ ?_ ?_ ks ?_ ?_ ?_ ?_
    · rw [show rNextA r = wa r layout.reply.NEXT from rfl, dk.rp r hr _ oN, ← show rNextA r = wa r layout.reply.NEXT
        from rfl, vn6]; exact nx_head1 i
    · rw [show rNextA r = wa r layout.reply.NEXT from rfl, dk.rp r hr _ oN, ← show rNextA r = wa r layout.reply.NEXT
        from rfl, vn6, nx_mask i 1#u64 (Or.inr rfl)]
      exact mask1_of_even (by have := (C.scv hiS (o := 0#u64) (by simp)).2.2; omega)
    · rw [show rPrevA r = wa r layout.reply.PREV from rfl, dk.rp r hr _ oP, ← show rPrevA r = wa r layout.reply.PREV
        from rfl, vp6, mask1_of_even (rp_even hO hi2), mask1_of_even (rp_even hO hi2)]
    · intro h0
      rw [show rNextA i2 = wa i2 layout.reply.NEXT from rfl, dk.rp i2 (hi2 h0) _ oN,
        ← show rNextA i2 = wa i2 layout.reply.NEXT from rfl, vq6 h0, nx_mask r 0#u64 (Or.inl rfl)]
      exact ⟨nx_head0 r, mask1_of_even (rp_even hO fun _ => hr)⟩
    · intro x hx hxr hx2
      exact kr x hx _ oN fun hk => (hXr _ _ hk).elim hxr fun hh => hx2 hh.1 hh.2.1
    · intro x hx hxr
      exact kr x hx _ oP fun hk => (hXr _ _ hk).elim hxr fun ⟨_, _, e⟩ => by simp [layout.reply.PREV] at e
    · intro x hx hxr
      exact kr x hx _ oT fun hk => (hXr _ _ hk).elim hxr fun ⟨_, _, e⟩ => by simp [layout.reply.TCB] at e
    · exact BorK.of_eq caller hcold.1 fun y hy hyc => (dk.sts y hy).trans (by
        rw [stA_eq]; exact G.t y hy 3328#u64 (by unfold LvO; simp) fun hk => hyc (hXt _ _ hk).1)
  have yk : YKeep st H.tcbs H.scs s s' :=
    (YKeep.of_lv G (fun y k hk => by rw [(hXt y k hk).2]; decide) (fun c k hk => by rw [(hXc c k hk).2]; decide)).trans
      dk.toYKeep
  refine ⟨K8.FootD.trans (K8.Foot.d (K8.Foot.trans (K8.Foot.trans f1 f2) f26)) fd, ?_, vr,
    ⟨D', YieldS.yk Y.yld hX.2.2.yt yk⟩, yk.idle, ?_⟩
  · refine (LvK.ofLv G (fun y k hk => Or.inr (Or.inl (hXt y k hk).1)) (fun c k hk => ?_)
      (fun _ _ hk => (hXn _ _ hk).elim)
      (fun x hk => ?_)).trans (K'.mono fun q' hq => ?_)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hXc c k hk).1.trans ei))))
    · exact (hXr x 0 hk).elim Or.inl fun ⟨_, _, e⟩ => absurd e (by decide)
    · rcases hq with e | e | e | hq
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e.trans ei))))
      · exact Or.inr (Or.inl (e.trans vtc6))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (DbgIT.lv G (fun y k hk => by rw [(hXt y k hk).2]; decide) hq))))
  · rw [sk _ hI (by rw [vtc6]; exact hci) hcei, scA_eq]
    exact G.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => hci (hXt _ _ hk).1

set_option maxHeartbeats 2000000 in
/-- **`reply_push`, every arm** (module docstring): a tail step over the reply, the caller, the callee, the caller's
SC and the debug-list members, reaching `BlkOK` (QueueIpc's `reply_push.ipc`), the other threads' `STATE` words
kept, the callee's `SC` word kept or the caller's. -/
theorem ipc.reply_push.snd (hA : P0.ArchTotal ar) {Xq : Set U64} {s : S} (a : A) (caller callee r : U64)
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
    (hcrv : L.mem s (runVcpuA callee) = 0#u64) :
    ipc.reply_push st ar s a caller callee r cd ⦃ s' _ => SndT st H Cs (fun q => q = r ∨ q = caller ∨
      q = callee ∨ q = L.mem s (scA caller) ∨ DbgIT st H.tcbs Cs s q) s s' ∧ (BK s') ∧
      (∀ y ∈ H.tcbs, y ≠ caller → L.mem s' (stA y) = L.mem s (stA y)) ∧
      (L.mem s' (scA callee) = L.mem s (scA callee) ∨ L.mem s' (scA callee) = L.mem s (scA caller)) ⦄ := by
  by_cases hnd : L.mem s (scA caller) = 0#u64 ∨ L.mem s (scA callee) ≠ 0#u64 ∨ cd = false
  · refine WP.spec_mono (ipc.reply_push.sndN hA a caller callee r cd h VR Y hXc hx hcl hcq hcr hca hci hcold hr
      hr00 hr0 hce hne heq her hea hcei hcA hcrv hnd) ?_
    rintro ⟨s', a'⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨T', b', st', sc'⟩ := hh
    exact ⟨T'.mono fun q hq => hq.elim Or.inl fun e => Or.inr (Or.inl e), b', st', Or.inl sc'⟩
  · simp only [not_or, not_not, Bool.not_eq_false] at hnd
    obtain ⟨hsd, hse, rfl⟩ := hnd
    obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
    refine WP.spec_mono (WP.spec_and (ipc.reply_push.sndD hA a caller callee r h VR Y hXc hx hcl hcq hcr hca hci
      hcold hr hr00 hr0 hce hne hcei hcA hcrv hsd hse)
      (ipc.reply_push.ipc hA s a caller callee r true Q R q hXc hx hB hX hS hSg hcl hcq hcr hca hci hcold hr hr00
        hr0 hce hne heq her hea hcei hcA hcrv)) ?_
    rintro ⟨s', a'⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    exact ⟨hh.1, hh.2⟩

set_option maxHeartbeats 2000000 in
/-- **The end of `send_ipc`'s receive branch** (QueueIpc's `send_tail` on `SndT`): the receiver `RUNNING`
(`sched.set_thread_state.snd`, QueueIpc's `sts_all` for the queue invariant, the receiver leaving the exclusion),
`unblock_sporadic`, `possible_switch_to` — a tail step over any `E` holding the receiver, reaching `BlkOK`. -/
theorem endpoint.send_tail.snd {E : U64 → Prop} {X : Set U64} {s4 : S} (a1 : A) (hd : U64) (h4 : BX X, s4)
    (VR : ValidReplies st H s4) (Y : SymL st H Cs s4) (hdT : hd ∈ H.tcbs) (hE : E hd) (hXc : ExcT X hd)
    (hx : hd ∈ X ∨ ¬ Blocked (L.mem s4 (stA hd))) (hnr : ∀ r ∈ H.replies, L.mem s4 (rTcbA r) ≠ hd)
    (hbr : L.mem s4 (stA hd) ≠ sched.TS_BLOCKED_ON_REPLY)
    (hdA : L.mem s4 (scA hd) ≠ 0#u64 → L.mem s4 (scA hd) ∈ Ac) :
    (do
      let s5 ← sched.set_thread_state st s4 hd sched.TS_RUNNING
      let s6 ← endpoint.unblock_sporadic st s5 hd
      let s7 ← sched.possible_switch_to st s6 hd
      ok (s7, a1)) ⦃ s' _ => SndT st H Cs E s4 s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h4
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.snd hd _ h4 VR Y hdT hbr)
    (sts_all s4 hd _ Q R q hB hX hS hSg hdT not_blocked_running running_ne hx hnr
      ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩)) fun s5 hh => ?_
  obtain ⟨⟨T5, -⟩, h5, hB5, hX5, hS5, hSg5, e5, k5⟩ := hh
  have h5' := h5.congrX (excT_congr hXc)
  have b5 : BK s5 := ⟨⟨Q, R, h5'⟩, hB5, hX5, hS5, hSg5⟩
  refine WP.spec_bind (WP.spec_and (endpoint.unblock_sporadic.snd (E := E) (Xq := ∅) hd b5 T5.vr T5.sym hdT)
    (endpoint.unblock_sporadic.all s5 hd h5' hB5 hX5 hS5 hSg5 hdT)) fun s6 hh => ?_
  obtain ⟨⟨T6, b6⟩, -, -, -, -, -, -, -, -, f6, -⟩ := hh
  have e6 : L.mem s6 (stA hd) = sched.TS_RUNNING := by
    rw [stA_eq, f6 hd hdT _ (by simp) (by simp), ← stA_eq]; exact e5
  have sc6 : L.mem s6 (scA hd) = L.mem s4 (scA hd) := by
    rw [scA_eq, f6 hd hdT _ (by simp) (by simp), ← scA_eq]; exact k5.scf hdT
  refine WP.spec_bind (sched.possible_switch_to.snd (E := E) hd b6 T6.vr T6.sym hdT
    (by rw [e6]; exact runnable_running) (fun h0 => by rw [sc6] at h0 ⊢; exact hdA h0)) fun s7 hh => ?_
  exact (WP.spec_ok _).2 ⟨SndT.trans (SndT.trans (T5.mono fun q e => by rw [e]; exact hE) T6) hh.1, hh.2⟩

end

end ST
end R
end W7

end Fl4ProofsA64.P1
