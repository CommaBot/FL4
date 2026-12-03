/-
P1 (aarch64, A64-P1 completion, stage 1 (a12)): **SchedContext YieldTo keeps every capability** (schedcontext.rs
`decode`, `yield_to`, `yield_switches`, `complete_yield_to`).

Every step of `yield_to` is a MdbDfM `DM sc` step (`sc` the invoked SC), so the whole call is one `DmPost` from the
caller's restart:
* **`schedcontext.complete_yield_to.dmS`**: the previous yielder's `set_consumed` and `cancel_yield_to` (QueueFoot8's
  `complete_yield_to.blkS`, QueueYield's `.yw`, MdbLiveF's `.lv`): the cut links are of `sc` and of the yielder,
  which is live before (its `YIELD_TO` is `sc`), so MdbSigL's `DMD.ofK`; `YieldS` by MdbLiveT's `YieldS.cut`.
* `resume` (MdbSigL's `resume.dmd`, S1aCRestart's `resume.footK8`, QueueYield's `resume.allF` for the frame).
* **`schedcontext.yield_switches.dm`**: QueueYield's `yield_switches.blkY` walk with each queue step a
  `DMD.ofNone` (`Post.fr`, QueueFoot8's `K8` footprints); the switch's two link writes (the caller's `YIELD_TO`, the
  SC's `YIELD_FROM`) let only the caller (live: not inactive) and `sc` change, and **establish the link in
  `YieldS`** (`yieldS_link`: the caller had no `YIELD_TO`, the SC no `YIELD_FROM` after `complete_yield_to`).
* The non-switching tail: `set_consumed` (MdbDfM's `DM.ofLv`, as SchedContext Consumed) and the caller set running
  (a `DF` step at the end state, `SysL.df`).
* **`schedcontext.yield_to.dmPost`**, **`schedcontext.decode.yieldToSAt`** (the stall, the checks, the restart,
  `yield_to`; MdbArmDm's `ArmQIAt.ofDMK`), **`syscall.decode_invocation.scYieldTo_armS`**.

Named premises: [P] `P0.ArchTotal`. Case facts: none new (`DecPre.cb` for the caller's SC, as QueueDecSc).
-/
import Fl4ProofsA64.P1.S1aCScBind
import Fl4ProofsA64.P1.QueueYield

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "FK" => K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H)

/-- An SC of the heap is not null. -/
theorem scs_ne0 (h0 : H 0#u64 = none) {c : U64} (hc : c ∈ H.scs) : c ≠ 0#u64 := ne0_of_heap h0 hc.choose_spec

/-- A scheduler-queue step (`Post`, a `K8` footprint): `BlkOK`, a `DMD p` step. -/
theorem qstep (p : U64) {s1 s2 : S} (b1 : BK s1) (h0 : H 0#u64 = none) (Y1 : SymL st H Cs s1)
    (V1 : ValidReplies st H s1) (P : Post st H.tcbs Cs H.omega H H.frame Ac s1 s2)
    (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s1 s2) :
    (BK s2) ∧ FK s1 s2 ∧ DMD st H Cs p s1 s2 := by
  obtain ⟨-, -, hX1, hS1, hSg1⟩ := id b1
  exact ⟨⟨P.inv, P.bnd, hX1.fr P.fr, hS1.fr P.fr, hSg1.fr P.fr⟩, WritesIn.mono f fun _ hb => kw8_es hb,
    DMD.ofNone b1 h0 Y1 V1 (K8.Foot.d f) (LvF.of_fr (LvC.of_blk b1) P.fr)⟩

set_option maxHeartbeats 2000000 in
/-- **`complete_yield_to y`** of the yielder `y` to `sc` is a `DMD sc` step; `sc`'s `YIELD_FROM` is null after. -/
theorem schedcontext.complete_yield_to.dmS (hA : P0.ArchTotal ar) {s : S} (a : A) (y sc : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hyT : y ∈ H.tcbs)
    (hysc : L.mem s (yieldA y) = sc) (hsc : sc ∈ H.scs) :
    schedcontext.complete_yield_to st ar s a y ⦃ s' _ => (BK s') ∧ FK s s' ∧ DMD st H Cs sc s s' ∧
      L.mem s' (scYieldFromA sc) = 0#u64 ∧ ANI st s s' ∧ L.mem s' (scTcbA sc) = L.mem s (scTcbA sc) ∧
      (∀ t ∈ H.tcbs, L.mem s' (scA t) = L.mem s (scA t) ∧ L.mem s' (stA t) = L.mem s (stA t) ∧
        L.mem s' (inqA t) = L.mem s (inqA t)) ∧
      (∀ t ∈ H.tcbs, t ≠ y → L.mem s' (yieldA t) = L.mem s (yieldA t)) ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have q0 := h.1.choose_spec.choose_spec
  have hy0 : y ≠ 0#u64 := ne0_of_heap h0 hyT
  have hsc0 : sc ≠ 0#u64 := scs_ne0 h0 hsc
  have hYS : LvSO layout.sc.YIELD_FROM.val := by unfold LvSO; simp [layout.sc.YIELD_FROM]
  refine WP.spec_mono (WP.spec_and (WP.spec_and (K8.schedcontext.complete_yield_to.blkS hA s a y sc h (fun _ => hyT) hsc)
      (schedcontext.complete_yield_to.yw hA s a y h (fun _ => hyT)))
    (schedcontext.complete_yield_to.lv hA s a y h (fun _ => hyT))) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨⟨h', f, n, k⟩, w⟩, g, yu, fu⟩ := hh
  rw [hysc] at g fu
  have kk := yw_keep q0 w
  have kt : ∀ t ∈ H.tcbs, t ≠ y → L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht hn =>
    g.t t ht 3472#u64 (by unfold LvO; simp) fun e => by
      rcases e with e | e
      · exact (e : False).elim
      · exact hn e.1
  have Y' : YieldS st H.tcbs H.scs s' := YieldS.cut Y.yld hX.2.2.yt (fun c hc => scs_ne0 h0 hc) hyT kt
    (fun c hc hn => g.c c hc _ hYS fun e => by
      rcases e with e | e
      · exact hn (by rw [hysc]; exact e.1)
      · exact (e : False).elim)
    (yu hy0) (fun hn => by rw [hysc]; exact fu hy0 hsc0)
  have D' := Y.dbg.lv hz g fun t k hk => by
    rcases hk with hk | hk
    · exact (hk : False).elim
    · rw [hk.2]; decide
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g
    (fun c k hk => by
      rcases hk with hk | hk
      · rw [hk.2]; decide
      · exact (hk : False).elim)
    (fun r k hk => by rcases hk with hk | hk <;> exact (hk : False).elim)
    (BorK.of_lv g fun t k hk => by
      rcases hk with hk | hk
      · exact (hk : False).elim
      · rw [hk.2]; decide)
  have Kk : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = sc ∨ q = y) s s' :=
    LvK.ofLv g (fun t k e => by
        rcases e with e | e
        · exact (e : False).elim
        · exact Or.inr e.1)
      (fun c k e => by
        rcases e with e | e
        · exact Or.inl e.1
        · exact (e : False).elim)
      (fun n k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim)
  have hE : ∀ q, (q = sc ∨ q = y) → q = sc ∨ q = 0#u64 ∨ LiveQ st H Cs s q := by
    rintro q (e | e)
    · exact Or.inl e
    · subst e
      exact Or.inr (Or.inr (LiveQ.tcb hyT (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hysc]; exact hsc0)))))))
  have F : FK s s' := WritesIn.mono f fun _ hb => kw8_es hb
  have d : DMD st H Cs sc s s' := DMD.ofK h h0 Y ⟨D', Y'⟩ VR' (K8.Foot.d F) Kk hE (EpM.ofK (ep_kept_kw h f))
    g.idle (g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by
      rcases e with e | e
      · exact (e : False).elim
      · exact absurd e.2 (by simp))
  exact ⟨h', F, d, fu hy0 hsc0, n, k.1, fun t ht => ⟨(kk t ht).1, (kk t ht).2.2.1, (kk t ht).2.2.2⟩, kt⟩

/-- **`YieldS` gains the link `t → c`** when `t` had no `YIELD_TO` and `c` no `YIELD_FROM`. -/
theorem yieldS_link {s s' : S} {t c : U64} (h0 : H 0#u64 = none) (Y : YieldS st H.tcbs H.scs s)
    (hy : YT st H.tcbs H.scs s) (ht : t ∈ H.tcbs) (hy0 : L.mem s (yieldA t) = 0#u64)
    (hf0 : L.mem s (scYieldFromA c) = 0#u64)
    (v1 : L.mem s' (yieldA t) = c) (v2 : L.mem s' (scYieldFromA c) = t)
    (kt : ∀ y ∈ H.tcbs, y ≠ t → L.mem s' (yieldA y) = L.mem s (yieldA y))
    (kc : ∀ d ∈ H.scs, d ≠ c → L.mem s' (scYieldFromA d) = L.mem s (scYieldFromA d)) :
    YieldS st H.tcbs H.scs s' := by
  refine ⟨fun d hd h1 => ?_, fun u hu h1 => ?_⟩
  · by_cases ed : d = c
    · rw [ed, v2, v1]
    · rw [kc d hd ed] at h1 ⊢
      have hft : L.mem s (scYieldFromA d) ∈ H.tcbs := hy.2.2 d hd h1
      have hnt : L.mem s (scYieldFromA d) ≠ t := fun e => by
        have := Y.fy d hd h1
        rw [e, hy0] at this
        exact scs_ne0 h0 hd this.symm
      rw [kt _ hft hnt]; exact Y.fy d hd h1
  · by_cases eu : u = t
    · rw [eu, v1, v2]
    · rw [kt u hu eu] at h1 ⊢
      have hcs : L.mem s (yieldA u) ∈ H.scs := hy.2.1 u hu h1
      have hnc : L.mem s (yieldA u) ≠ c := fun e => by
        have := Y.yf u hu h1
        rw [e, hf0] at this
        exact ne0_of_heap h0 (show H u = some .tcb from hu) this.symm
      rw [kc _ hcs hnc]; exact Y.yf u hu h1

set_option maxHeartbeats 8000000 in
/-- **`yield_switches`** is a `DMD sc` step with `BlkOK` (module docstring); when it does not switch, the caller's
state and the current thread are kept. -/
theorem schedcontext.yield_switches.dm {s : S} (sc ct : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (hsc : sc ∈ H.scs) (hct : ct ∈ H.tcbs) (hi0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ ct)
    (hrun : Runnable (L.mem s (stA ct))) (hbd : L.mem s (scA ct) ≠ 0#u64) (hba : L.mem s (scA ct) ∈ Ac)
    (hr : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hy0 : L.mem s (yieldA ct) = 0#u64) (hf0 : L.mem s (scYieldFromA sc) = 0#u64) :
    schedcontext.yield_switches st s sc ct ⦃ r => (BK r.2) ∧ FK s r.2 ∧ DMD st H Cs sc s r.2 ∧
      (r.1 = false → L.mem r.2 (stA ct) = L.mem s (stA ct) ∧ L.curW r.2 = L.curW s) ⦄ := by
  unfold schedcontext.yield_switches
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  have hiT : i ∈ H.tcbs := by rw [ei]; exact h.2.2.1.2.2.yt.1 sc hsc hi0
  have hic : i ≠ ct := by rw [ei]; exact hne
  step with sched.is_schedulable.spec' as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hrun_i, hbd_i, hr_i, hmx⟩ := hb hbt
    have hba_i : L.mem s (scA i) ∈ Ac := (h.2.2.2.1.act _ (h.2.2.1.2.2.bound i hiT hbd_i).1).2 hmx
    have rq : (do
        let s1 ← sched.dequeue st s i
        let s2 ← sched.enqueue st s1 i
        ok (false, s2)) ⦃ r => (BK r.2) ∧ FK s r.2 ∧ DMD st H Cs sc s r.2 ∧
          (r.1 = false → L.mem r.2 (stA ct) = L.mem s (stA ct) ∧ L.curW r.2 = L.curW s) ⦄ := by
      obtain ⟨⟨Q, R, q⟩, hB, -, -, hSg⟩ := id h
      refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.dequeue.blkY s i h hiT)
          (sched.dequeue.sch s i Q R q hB hSg hiT))
        (K8.sched.dequeue.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s i q hiT)) ?_
      rintro s1 ⟨⟨⟨-, -, r1, k1⟩, p1, -, c1⟩, f1⟩
      obtain ⟨b1, F1, d1⟩ := qstep sc h h0 Y VR p1 f1
      obtain ⟨⟨Q1, R1, q1⟩, hB1, -, -, hSg1⟩ := id b1
      refine WP.spec_bind (WP.spec_and (sched.enqueue.sch s1 i Q1 R1 q1 hB1 hSg1 hiT (fun _ => r1 hr_i)
          (fun _ => by rw [(k1 i hiT).1]; exact hrun_i) (fun _ => by rw [(k1 i hiT).2.1]; exact hbd_i)
          (fun _ => by rw [(k1 i hiT).2.1]; exact hba_i))
        (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 i q1 hiT)) ?_
      rintro s2 ⟨⟨p2, -, c2, kp2⟩, f2⟩
      obtain ⟨b2, F2, d2⟩ := qstep sc b1 h0 d1.sym d1.vr p2 (K8.FootB.foot f2)
      exact (WP.spec_ok _).2 ⟨b2, F1.trans F2, d1.trans d2, fun _ => ⟨(kp2.1 ct hct).trans (k1 ct hct).1,
        c2.trans c1⟩⟩
    step with obj.Sc.cpu.spec as ⟨i1, _⟩
    step with LawfulStore.cur_cpu_spec as ⟨i2, _⟩
    split
    · exact rq
    step with obj.Tcb.prio.spec as ⟨i3, _⟩
    step with obj.Tcb.prio.spec as ⟨i4, _⟩
    split
    · exact rq
    -- the switch: the two link writes
    refine WP.spec_bind (obj.Tcb.set_yield_to.spec s ct sc) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (obj.Sc.set_yield_from.spec _ sc ct) fun s2 e2 => ?_
    subst e2
    obtain ⟨h2, k2⟩ := yield_link.blk h hct hsc
    have C := LvC.of_blk h
    obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
    have hO := hX.1
    have hT := q.tcbs
    have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
    have hI : L.idleW s ∈ H.tcbs := q.idleT
    have hYT : LvO (3472#u64).val := by unfold LvO; simp
    have hYS : LvSO layout.sc.YIELD_FROM.val := by unfold LvSO; simp [layout.sc.YIELD_FROM]
    have hmY : scYieldFromA sc ∈ H.frame := hO.syW sc hsc
    have g1 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc ct 3472) s (L.wr s (yieldA ct) sc) :=
      LvF.wrT C (v := sc) hct (K0 := 3472#u64) (by simp) (by simp) (j := 3472) (by simp)
    have g2 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.sc sc 56) (L.wr s (yieldA ct) sc)
        (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct) :=
      LvF.wrC (C.wr _ _) (v := ct) hsc (o0 := layout.sc.YIELD_FROM) (by simp [layout.sc.YIELD_FROM])
        (by simp [layout.sc.YIELD_FROM]) (j := 56) (by simp [layout.sc.YIELD_FROM])
    have g := g1.trans g2
    have f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct) :=
      (K8.foot_field (K := 3472#u64) hT hct (by simp) (by simp) (by simp) (by simp)).trans
        (K8.foot_wr (q.omega _ (hSg.sub _ hmY)).1 (K8.kw_sg hmY))
    set sL := L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct with hsL
    have v1 : L.mem sL (yieldA ct) = sc :=
      (g2.t ct hct 3472#u64 hYT fun e => (e : False).elim).trans (L.mem_wr_same (C.al_t (K := 3472#u64) hct hYT))
    have v2 : L.mem sL (scYieldFromA sc) = ct := L.mem_wr_same ((C.wr (yieldA ct) sc).al_c hsc hYS)
    have kt : ∀ y ∈ H.tcbs, y ≠ ct → L.mem sL (yieldA y) = L.mem s (yieldA y) := fun y hy hn =>
      g.t y hy 3472#u64 hYT fun e => by
        rcases e with e | e
        · exact hn e.1
        · exact (e : False).elim
    have kc : ∀ d ∈ H.scs, d ≠ sc → L.mem sL (scYieldFromA d) = L.mem s (scYieldFromA d) := fun d hd hn =>
      g.c d hd _ hYS fun e => by
        rcases e with e | e
        · exact (e : False).elim
        · exact hn e.1
    have Y' : YieldS st H.tcbs H.scs sL := yieldS_link h0 Y.yld hX.2.2.yt hct hy0 hf0 v1 v2 kt kc
    have D' := Y.dbg.lv hz g fun y k hk => by
      rcases hk with hk | hk
      · rw [hk.2]; decide
      · exact (hk : False).elim
    have VR' : ValidReplies st H sL := ValidReplies.lv VR hX.2.1 g
      (fun c k hk => by
        rcases hk with hk | hk
        · exact (hk : False).elim
        · rw [hk.2]; decide)
      (fun r k hk => by rcases hk with hk | hk <;> exact (hk : False).elim)
      (BorK.of_lv g fun y k hk => by
        rcases hk with hk | hk
        · rw [hk.2]; decide
        · exact (hk : False).elim)
    have Kk : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = sc ∨ q = ct) s sL :=
      LvK.ofLv g (fun y k e => by
          rcases e with e | e
          · exact Or.inr e.1
          · exact (e : False).elim)
        (fun c k e => by
          rcases e with e | e
          · exact (e : False).elim
          · exact Or.inl e.1)
        (fun n k e => by rcases e with e | e <;> exact (e : False).elim)
        (fun r e => by rcases e with e | e <;> exact (e : False).elim)
    have hE : ∀ q, (q = sc ∨ q = ct) → q = sc ∨ q = 0#u64 ∨ LiveQ st H Cs s q := by
      rintro q (e | e)
      · exact Or.inl e
      · subst e
        exact Or.inr (Or.inr (LiveQ.tcb hct (Or.inl fun e => not_runnable_inactive (by rw [← e]; exact hrun))))
    have FL : FK s sL := WritesIn.mono f fun _ hb => kw8_es hb
    have dL : DMD st H Cs sc s sL := DMD.ofK h h0 Y ⟨D', Y'⟩ VR' (K8.Foot.d FL) Kk hE (EpM.ofK (ep_kept_kw h f))
      g.idle (g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by
        rcases e with e | e
        · exact absurd e.2 (by simp)
        · exact (e : False).elim)
    -- dequeue the SC's thread, queue the caller and the SC's thread, reschedule
    obtain ⟨⟨Q2, R2, q2⟩, hB2, -, -, hSg2⟩ := id h2
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.dequeue.blkY _ i h2 hiT)
        (sched.dequeue.sch _ i Q2 R2 q2 hB2 hSg2 hiT))
      (K8.sched.dequeue.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) _ i q2 hiT)) ?_
    rintro s3 ⟨⟨⟨-, -, r3, k3⟩, p3, -, -⟩, f3⟩
    obtain ⟨b3, F3, d3⟩ := qstep sc h2 h0 dL.sym dL.vr p3 f3
    obtain ⟨⟨Q3, R3, q3⟩, hB3, -, -, hSg3⟩ := id b3
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.enqueue.blkY s3 ct b3 hct
        (by rw [(k3 ct hct).1, (k2 ct hct).2.1]; exact hrun)
        (by rw [(k3 ct hct).2.1, (k2 ct hct).1]; exact hbd)
        (by rw [(k3 ct hct).2.1, (k2 ct hct).1]; exact hba)
        (by rw [(k3 ct hct).2.2 (Ne.symm hic), (k2 ct hct).2.2]; exact hr))
        (sched.enqueue.sch s3 ct Q3 R3 q3 hB3 hSg3 hct
          (fun _ => by rw [(k3 ct hct).2.2 (Ne.symm hic), (k2 ct hct).2.2]; exact hr)
          (fun _ => by rw [(k3 ct hct).1, (k2 ct hct).2.1]; exact hrun)
          (fun _ => by rw [(k3 ct hct).2.1, (k2 ct hct).1]; exact hbd)
          (fun _ => by rw [(k3 ct hct).2.1, (k2 ct hct).1]; exact hba)))
      (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 ct q3 hct)) ?_
    rintro s4 ⟨⟨⟨-, k4⟩, p4, -, -, -⟩, f4⟩
    obtain ⟨b4, F4, d4⟩ := qstep sc b3 h0 d3.sym d3.vr p4 (K8.FootB.foot f4)
    obtain ⟨⟨Q4, R4, q4⟩, hB4, -, -, hSg4⟩ := id b4
    have ri : (L.mem s4 (inqA i) &&& sched.Q_RELEASE) = 0#u64 := by
      rw [(k4 i hiT).2.2 hic]; exact r3 (by rw [(k2 i hiT).2.2]; exact hr_i)
    have runi : Runnable (L.mem s4 (stA i)) := by rw [(k4 i hiT).1, (k3 i hiT).1, (k2 i hiT).2.1]; exact hrun_i
    have bdi : L.mem s4 (scA i) ≠ 0#u64 := by rw [(k4 i hiT).2.1, (k3 i hiT).2.1, (k2 i hiT).1]; exact hbd_i
    have bai : L.mem s4 (scA i) ∈ Ac := by rw [(k4 i hiT).2.1, (k3 i hiT).2.1, (k2 i hiT).1]; exact hba_i
    refine WP.spec_bind (WP.spec_and (sched.enqueue.sch s4 i Q4 R4 q4 hB4 hSg4 hiT (fun _ => ri) (fun _ => runi)
        (fun _ => bdi) (fun _ => bai))
      (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 i q4 hiT)) ?_
    rintro s5 ⟨⟨p5, -, -, -⟩, f5⟩
    obtain ⟨b5, F5, d5⟩ := qstep sc b4 h0 d4.sym d4.vr p5 (K8.FootB.foot f5)
    obtain ⟨⟨Q5, R5, q5⟩, hB5, -, -, hSg5⟩ := id b5
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s5 Q5 R5 q5 hB5 hSg5)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s5 q5)) ?_
    rintro s6 ⟨⟨p6, -, -, -⟩, f6⟩
    obtain ⟨b6, F6, d6⟩ := qstep sc b5 h0 d5.sym d5.vr p6 f6
    exact (WP.spec_ok _).2 ⟨b6, FL.trans (F3.trans (F4.trans (F5.trans F6))),
      dL.trans (d3.trans (d4.trans (d5.trans d6))), fun e => absurd e (by simp)⟩
  · exact (WP.spec_ok _).2 ⟨h, WritesIn.refl _ _, DMD.refl sc h h0 Y VR, fun _ => ⟨rfl, rfl⟩⟩

set_option maxHeartbeats 8000000 in
/-- **`yield_to sc`** after the caller's restart (an `RsR` state): one `DmPost` (module docstring). -/
theorem schedcontext.yield_to.dmPost (hA : P0.ArchTotal ar) {s0 s : S} (a : A) (sc : U64) (call : Bool)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot b : U64}
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s0 = ok (.SchedContext sc b)) (hsc : sc ∈ H.scs)
    (hst : L.mem s (stA (L.curW s)) = sched.TS_RESTART) (hi0 : L.mem s (scTcbA sc) ≠ 0#u64)
    (hne : L.mem s (scTcbA sc) ≠ L.curW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (hbd : L.mem s (scA (L.curW s)) ≠ 0#u64) (hba : L.mem s (scA (L.curW s)) ∈ Ac)
    (hnr : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64) :
    schedcontext.yield_to st ar s a sc call ⦃ r => DmPost st H Cs OS ia ie Ac s r.1 ⦄ := by
  have h := R.blk
  have h0 : H 0#u64 = none := R.sys.ly.h0
  have q0 := h.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have hct : L.curW s ∈ H.tcbs := q0.curT
  set ct := L.curW s with hctdef
  have hX := h.2.2.1
  have hO := hX.1
  unfold schedcontext.yield_to
  step with obj.Sc.yield_from.val as ⟨yf, eyf⟩
  step with obj.Tcb.is_null.spec as ⟨bn, ebn⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ FK s r.1 ∧ DMD st H Cs sc s r.1 ∧
      L.mem r.1 (scYieldFromA sc) = 0#u64 ∧ L.actionW r.1 = L.actionW s ∧ L.curW r.1 = L.curW s ∧
      L.mem r.1 (scTcbA sc) = L.mem s (scTcbA sc) ∧
      (∀ t ∈ H.tcbs, L.mem r.1 (scA t) = L.mem s (scA t) ∧ L.mem r.1 (stA t) = L.mem s (stA t) ∧
        L.mem r.1 (inqA t) = L.mem s (inqA t)) ∧
      L.mem r.1 (yieldA ct) = 0#u64) ?_ ?_
  · split
    · rename_i hb
      have e0 : L.mem s (scYieldFromA sc) = 0#u64 := by rw [← eyf]; simpa [ebn] using hb
      exact (WP.spec_ok _).2 ⟨h, WritesIn.refl _ _, DMD.refl sc h h0 R.sym R.sys.vr, e0, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl⟩, hy0⟩
    · rename_i hb
      have hyf0 : L.mem s (scYieldFromA sc) ≠ 0#u64 := fun e => hb (by rw [ebn, eyf, e]; rfl)
      have hyT : yf ∈ H.tcbs := by rw [eyf]; exact hX.2.2.yt.2.2 sc hsc hyf0
      have hysc : L.mem s (yieldA yf) = sc := by rw [eyf]; exact R.sym.yld.fy sc hsc hyf0
      have hne' : ct ≠ yf := fun e => scs_ne0 h0 hsc (by rw [← hysc, ← e]; exact hy0)
      refine WP.spec_mono (schedcontext.complete_yield_to.dmS hA a yf sc h h0 R.sym R.sys.vr hyT hysc hsc) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨b1, F1, d1, z1, n1, t1, k1, kt1⟩ := hh
      exact ⟨b1, F1, d1, z1, n1.1, n1.2.2, t1, k1, (kt1 ct hct hne').trans hy0⟩
  rintro ⟨s1, a1⟩ ⟨b1, F1, d1, z1, ea1, ec1, t1, k1, y1⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := id b1
  have hiT : L.mem s1 (scTcbA sc) ∈ H.tcbs := hX1.2.2.yt.1 sc hsc (by rw [t1]; exact hi0)
  have hres : sc ≠ 0#u64 → L.mem s1 (scTcbA sc) ≠ 0#u64 →
      L.mem s1 (scTcbA sc) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s1 (scCoreA sc) ∧ L.mem s1 (scCoreA sc) ∈ Cs ∧
        L.actionW s1 ≠ L.mem s1 (scTcbA sc) := fun _ _ =>
    ⟨hiT, q1.omega _ (hSg1.sub _ (hX1.1.fixW sc hsc).2), hX1.2.2.core sc hsc, by rw [ea1]; exact R.na _ hiT⟩
  refine WP.spec_bind (WP.spec_and (WP.spec_and (schedcontext.resume.dmd hA sc a1 sc b1 h0 d1.sym d1.vr hres)
      (schedcontext.resume.footK8 hA a1 sc b1 hres))
    (schedcontext.resume.allF hA s1 a1 sc Q1 R1 q1 hB1 hX1 hSg1 hS1 hres)) ?_
  rintro ⟨s2, a2⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨⟨d2, b2⟩, F2⟩, Q2, R2, q2, -, -, -, fr2, -, ec2, iq2⟩ := hh
  try simp only [WP.uncurry'_pair]
  have G2 := LvF.of_fr (Cs := Cs) (Rp := H.replies) (Nt := H.ntfns) (LvC.of_blk b1) fr2
  have ec : L.curW s2 = ct := ec2.trans ec1
  step with sched.cur_thread.spec as ⟨ct', ect'⟩
  have hc' : ct' = ct := by rw [ect']; exact ec
  subst hc'
  have t2 : L.mem s2 (scTcbA sc) = L.mem s (scTcbA sc) := (fr2.sig _ (hX1.1.fixW sc hsc).1).trans t1
  have hnei : ct ≠ L.mem s1 (scTcbA sc) := fun e => hne (by rw [← t1, ← e])
  have st2 : L.mem s2 (stA ct) = sched.TS_RESTART := by rw [fr2.st ct hct, (k1 ct hct).2.1, hst]
  refine WP.spec_bind (schedcontext.yield_switches.dm sc ct b2 h0 d2.sym d2.vr hsc hct
    (by rw [t2]; exact hi0) (by rw [t2]; exact hne) (by rw [st2]; exact runnable_restart)
    (by rw [fr2.sc ct hct, (k1 ct hct).1]; exact hbd) (by rw [fr2.sc ct hct, (k1 ct hct).1]; exact hba)
    (by rw [iq2 ct hct hnei, (k1 ct hct).2.2]; exact hnr)
    (by
      have e : L.mem s2 (yieldA ct) = L.mem s1 (yieldA ct) := G2.t ct hct 3472#u64 (by unfold LvO; simp) id
      rw [e]; exact y1)
    (by
      have e : L.mem s2 (scYieldFromA sc) = L.mem s1 (scYieldFromA sc) :=
        G2.c sc hsc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) id
      rw [e]; exact z1)) ?_
  rintro ⟨b3, s3⟩ ⟨h3, F3, d3, k3⟩
  simp only at h3 F3 d3 k3
  have D3 : DMD st H Cs sc s s3 := d1.trans (d2.trans d3)
  have FF3 : FK s s3 := F1.trans (F2.trans F3)
  have M3 : DM st H Cs sc s s3 := ⟨FF3, D3.lv, D3.idle, D3.isc, D3.vr, D3.sym⟩
  obtain ⟨B3, Y3⟩ := SysL.dfM R.pl h.bxi hSA (R.namedS hcap hsc) R.sys M3
  cases b3
  · try simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨st3, ec3⟩ := k3 rfl
    rw [st2] at st3
    rw [ec] at ec3
    have C3 := LvC.of_blk h3
    have hX3 := h3.2.2.1
    refine WP.spec_bind (WP.spec_and
      (K8.schedcontext.set_consumed.blkS hA s3 a2 sc ct sc call h3 hsc hct hsc)
      (schedcontext.set_consumed.lv hA s3 a2 sc ct call C3 hsc hct)) ?_
    rintro s4 ⟨⟨h4, f4, n4, -⟩, g4⟩
    have d4 : DM st H Cs sc s3 s4 :=
      DM.ofLv h3 h0 D3.sym (ValidReplies.lv D3.vr hX3.2.1 g4 (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
        (BorK.of_lv g4 fun _ _ hk => hk.elim)) f4 g4 (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
        (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
    have M4 : DM st H Cs sc s s4 := M3.trans d4
    obtain ⟨B4, Y4⟩ := SysL.dfM R.pl h.bxi hSA (R.namedS hcap hsc) R.sys M4
    have k4 : OSKeep st OS s s4 := by
      obtain ⟨Q, Rq, q⟩ := h.1
      exact OSKeep.of_kw7 R.pl.os q h.2.2.2.2.sub hSA (fun _ he => he)
        (WritesIn.mono M4.w fun _ hb => K8.KW.to7 hb)
    have P4 := R.pl.keepO k4 M4.w.1
    have ec4 : L.curW s4 = ct := n4.2.2.trans ec3
    have e4 : L.mem s4 (stA ct) = sched.TS_RESTART := by
      rw [stA_eq, g4.t _ hct 3328#u64 (by unfold LvO; simp) (fun e => False.elim e), ← stA_eq, st3]
    have run4 : Runnable (L.mem s4 (stA (L.curW s4))) := by rw [ec4, e4]; exact runnable_restart
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfA s4 ct _ h4 hct)
      (sched.set_thread_state.running_bxi h4.bxi hct e4)) fun s5 ⟨⟨f5, l5⟩, h5⟩ => ?_
    have d5 : DF st H Cs (L.curW s4) ∅ s4 s5 := by rw [ec4]; exact DF.ofKL f5 l5 (tc_le _ _)
    exact (WP.spec_ok _).2 (DmPost.mk'
      (SysL.df (Ko := ∅) P4 h4.bxi run4 (fun _ h => absurd h (Set.notMem_empty _)) B4 Y4 d5)
      h5.blk (DmW.trans (DmW.ofDM M4) (DmW.ofDF d5)))
  · try simp only [↓reduceIte]
    exact (WP.spec_ok _).2 (DmPost.mk' ⟨B3, Y3⟩ h3 (DmW.ofDM M3))

set_option maxHeartbeats 8000000 in
/-- **SchedContext YieldTo keeps every capability** (module docstring), at `schedcontext.decode`. -/
theorem schedcontext.decode.yieldToSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl p b : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b)) (hl : lbl = fl4_abi.label.SchedContextYieldTo) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨hp, hp0, hpi⟩ := D.cap.2.2 p b rfl
  have h := D.bxi
  have hct : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have Dm : ∀ {s' : S}, DmPost st H Cs OS ia ie Ac s s' →
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' :=
    fun d => (fun x => ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩)
      (ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk)
  unfold schedcontext.decode
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s r.1 ∧
        DF st H Cs (L.curW s) ∅ s r.1) ?_ ?_
  · split
    · refine WP.spec_mono (smp.remote_tcb_stall.stS hA a i D.bxi) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      exact hh
    · exact (WP.spec_ok _).2 ⟨Stalled.refl0 D, DF.refl _⟩
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
    DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      h1.bxi.blk (DmW.ofDF d1)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
  subst ect'
  iterate 4
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) (lbl_ne_of_val (by
      simp [fl4_abi.label.SchedContextConsumed, fl4_abi.label.SchedContextBind,
        fl4_abi.label.SchedContextUnbindObject, fl4_abi.label.SchedContextUnbind,
        fl4_abi.label.SchedContextYieldTo]))) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (obj.Sc.tcb.spec s1 p) fun i1 ei1 => ?_
  refine WP.spec_bind (obj.Tcb.is_null.spec i1) fun bn ebn => ?_
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
  rename_i hbn
  refine WP.spec_bind (tcb_eq.blk i1 (L.curW s)) fun be ebe => ?_
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
  rename_i hbe
  refine WP.spec_bind (obj.Tcb.prio.spec s1 i1) fun i2 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.mcp.p0 st (L.curW s) s1 hS) fun i3 _ => ?_
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
  refine WP.spec_bind (obj.Tcb.yield_to.spec s1 (L.curW s)) fun i4 ei4 => ?_
  split
  · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 (Dm E1)
  rename_i hi4
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartRK D P B Y h1 d1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) ?_
  rintro s2 ⟨⟨R, d2⟩, -, -, e2, k2⟩
  have hc2 : L.curW s2 = L.curW s := (KeepT.curW k2).trans h1.cur
  have t2 : L.mem s2 (scTcbA p) = i1 := (k2.fix p hp).1.trans ei1.symm
  have y2 : L.mem s2 (yieldA (L.curW s)) = 0#u64 := by
    unfold yieldA
    rw [k2.fld _ hct _ (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)]
    rw [← yieldA, ← ei4]; exact UScalar.eq_of_val_eq (by simpa using hi4)
  have sc2 : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [k2.scf hct, scA_eq, h1.fld _ hct _ (by simp) (by simp), ← scA_eq]
  refine WP.spec_bind (schedcontext.yield_to.dmPost hA a1 p call R hSA hcap hp
    (by rw [hc2]; exact e2)
    (by rw [t2]; intro e; exact hbn (by rw [ebn, e]; rfl))
    (by rw [t2, hc2]; intro e; exact hbe (by rw [ebe, e]; simp))
    (by rw [hc2]; exact y2)
    (by rw [hc2, sc2]; exact h.2.1.resume D.act)
    (by rw [hc2, sc2]; exact D.cb.ac (h.2.1.resume D.act))
    (by rw [hc2, inqA_eq, k2.fld _ hct _ (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩),
          h1.fld _ hct _ (by simp) (by simp), ← inqA_eq]; exact D.cb.nr)) ?_
  rintro ⟨s3, a3⟩ d3
  try simp only [uncurry_apply_pair]
  exact (WP.spec_ok _).2 (Dm (DmPost.mk' d3.sys d3.blk (DmW.trans (DmW.ofDF d2) d3.w)))

/-- **SchedContext YieldTo keeps every capability** (the SchedContext arm of `decode_invocation`, `*_armS`). -/
theorem syscall.decode_invocation.scYieldTo_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p b : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextYieldTo) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono (schedcontext.decode.yieldToSAt hA I D P B Y hks hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end Fl4ProofsA64.P1.W7.R.ST
