/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c1 part 2): **the end of a timeslice and the budget charge**.

* **`sched.append.kwB8`**: QueueFootS's `append.kw` over QueueFoot8's `K8` words (as `enqueue.kwB8`).
* **`end_suff.dmd`**: QueueBudget2's `end_suff` block (the current thread appended, or its SC postponed) is a `DMD p`
  step with `BlkOK` at its end (S1aCYieldTo's `qstep`; the postpone as S1aCReplyTl's `postpone.dmd`, from `CurOK`).
* **`sched.end_timeslice.s1a`** / **`.rpw`** (with its timeout fault IPC, S1aCReplyTo's `handle_timeout.rpw`),
  **`sched.charge_budget.rpw`** / **`.s1a`**, **`sched.check_budget_restart.rpw`** (its `.s1a` in S1aCYield; the Reply-walk post
  `RpPost`, closed by `S1aStepR2K.ofRpPost`).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5).
-/
import Fl4ProofsA64.P1.S1aCTime

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

theorem sched.append.kwB8 {T Ω Sg Scs Es X : Set U64} {Z : U64 → Nat} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (s : S) (t : obj.Tcb) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) :
    sched.append st s t ⦃ s' => K8.FootB st T Cs Sg Scs Z Es s s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hR1 := h.ready _ hc
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur) (hR1.1.rel _ hp)
    (fun h0 => h.notQ ht h0 hc hp)) fun s' hh =>
      K8.FootB.of hh.1 fun b hb => hb.kwB8 ?_ hc h.cur ht (fun o ho => by omega)
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ht
  · exact (hR1.1.rel _ hp).mem w hw

set_option maxHeartbeats 4000000 in
/-- **The SC's postpone from `CurOK`** is a `DMD p` step. -/
theorem end_postpone.dmd (p : U64) {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : CurOK st H.tcbs s) :
    sched.postpone st s (L.cscW s) ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
  rw [← hc.csc] at hSc htc hcore
  have hco : OutsideObjs st H.tcbs Cs s (scCoreA (L.cscW s)) := q.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
  have ht' : L.mem s (scTcbA (L.cscW s)) ∈ H.tcbs := by rw [htc]; exact hcT
  have hr0 : (L.mem s (inqA (L.mem s (scTcbA (L.cscW s)))) &&& sched.Q_RELEASE) = 0#u64 := by rw [htc]; exact hc.rel
  have F := spec_all (P := fun (K : {K : U64 // K.val < 4096 ∧ K.val % 8 = 0 ∧
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672)}) (s' : S) =>
      ∀ y ∈ H.tcbs, L.mem s' (wa y K.1) = L.mem s (wa y K.1))
    (WP.spec_mono (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0
      hco hcore) fun _ _ => trivial)
    fun K => sched.postpone.fld s _ Q R q ht' hr0 hco hcore K.2.1 K.2.2.1
      (by have := K.2.2.2; omega) (by have := K.2.2.2; omega)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.postpone.allF s _ Q R q ht' hB hX hSg hr0 hco hcore
    (by rw [htc]; exact hc.run) (by rw [htc]; exact hc.act) (by rw [htc]; exact hc.bnd)
    (by rw [htc]; exact (hS.act _ (hc.csc ▸ hSc)).2 hc.rmx))
    (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0 hco hcore)) F) ?_
  rintro s' ⟨⟨⟨Q', R', q', hB', hX', hSg', f5, -⟩, f⟩, k⟩
  exact ⟨DMD.ofNone h h0 Y VR (K8.Foot.d (K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 => k ⟨K, h1, h2, h3⟩ y hy))
    (LvF.of_fr C f5), ⟨⟨Q', R', q'⟩, hB', hX', hS.fr f5, hSg'⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`end_suff`'s block is a `DMD p` step** (module docstring). -/
theorem end_suff.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hc : CurOK st H.tcbs s) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcT : L.curW s ∈ H.tcbs := q.curT
  have PP : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ :=
    WP.spec_bind (end_postpone.dmd p h h0 Y VR hc) fun s1 h1 => (WP.spec_ok _).2 h1
  step with sporadic.ready.spec as ⟨b⟩
  split
  · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
    split
    · refine WP.spec_bind (WP.spec_and (sched.append.sch s _ Q R q hB hSg hcT (fun _ => hc.rel) (fun _ => hc.run)
        (fun _ => hc.bnd) (fun _ => (hS.act _ (hX.2.2.bound _ hcT hc.bnd).1).2 hc.rmx))
        (sched.append.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ q hcT)) ?_
      rintro s1 ⟨⟨p1, -, -, -⟩, f1⟩
      obtain ⟨b1', -, d1⟩ := qstep p h h0 Y VR p1 (K8.FootB.foot f1)
      exact (WP.spec_ok _).2 ⟨d1, b1'⟩
    · exact PP
  · exact PP

section top
variable {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}

/-- **A Reply-walk post gives the S1a step post** (S1aCAll's `S1aStepR2K.ofXfer2`). -/
theorem S1aStepR2K.ofRpPost {K : capability.Cap → Prop} {Ty : S → Prop} {s s' : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (P : RpPost st H Cs OS Vc ia ie Ac s s')
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n s' :=
  S1aStepR2K.ofXfer2 ((fun h => ⟨h.1, h.2, P.2.2.2.2.1.1, P.2.2.2.2.2⟩)
    (ArmQIAt.ofXC (Vc := Vc) ⟨P.1, P.2.1⟩ ⟨Ac, P.2.2.1⟩ P.2.2.2.1 P.2.2.2.2.1.1.toVs)) I.del.vr I.fu I.vcc C Df R sep KC

set_option maxHeartbeats 8000000 in
/-- **`end_timeslice` keeps the S1a step post**: the append / postpone block (`end_suff.dmd`) or the timeout fault IPC
(S1aCReplyTo's `handle_timeout.rpw`). Per-state facts: `CurOK`, the placement `Pz` (any extra slots and invoked slot),
the current thread can block, `RunVcpuInv`. -/
theorem sched.end_timeslice.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (cto : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BK s) (hks : HeapKsOff H (L.ksb s)) (hc : CurOK st H.tcbs s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hcb : CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have h0 := B.ly.h0
  have R0 : RpW st H Cs OS Vc ia ie Ac s s := RpW.start B Y h
  have E : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    WP.spec_mono (end_suff.dmd hA 0#u64 a h h0 Y B.vr hc) fun r d => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at d ⊢
      exact S1aStepR2K.ofRpPost I (R0.dmdK Pz.heap Pz.os I.del.sca Pz.core0 I.del.vr hks
        (fun k hk => by rw [h0] at hk; cases hk) d.1 d.2).1.post C Df R sep KC
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact P0.faults.valid_timeout_handler.p0 st s _ L.total
    · simp
  split
  · split
    · exact E
    · split
      · step with P0.obj.Sc.badge.p0 st _ s L.total as ⟨badge⟩
        exact WP.spec_mono (faults.handle_timeout.rpw hA a (L.curW s) _ Pz R0 I.del.sca I.ts hks I.del.vr hcb
          (fun e => not_runnable_inactive (e ▸ hc.run)) hRV) fun r P => by
            obtain ⟨s', a'⟩ := r
            simp only [WP.uncurry'_pair] at P ⊢
            exact S1aStepR2K.ofRpPost I P C Df R sep KC
      · exact E
  · exact E

end top

/-- **A `DMD p` step after the Reply-walk post keeps it** (S1aCReplyW's `RpW.dmdK` over `XferSlots2`). -/
theorem RpPost.dmdK {Vc' Ub' Pt' : Set U64} {p : U64} {s0 s s' : S} (P : RpPost st H Cs OS Vc ia ie Ac s0 s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt') (hks : HeapKsOff H (L.ksb s0))
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : RpPost st H Cs OS Vc ia ie Ac s0 s' ∧ OSKeep st OS s s' := by
  obtain ⟨Sy, Ym, bk, xc, xv, q, x1, v1, x2, v2⟩ := P
  obtain ⟨Q, Rq, qq⟩ := id bk.1
  have hk : L.ksb s = L.ksb s0 := xv.1.1
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt' := by rw [hk]; exact hvr
  have hks' : HeapKsOff H (L.ksb s) := by rw [hk]; exact hks
  obtain ⟨k, t, v⟩ := FootD.oskTabV (Vc := Vc) hH hO hSA hvr' hks' Sy.ly.ksw hc0 qq bk.2.2.2.2.sub
    (fun e he => he) d.w
  obtain ⟨S', Y'⟩ := SysL.dfMDOr (Xq := ∅) hH hO bk hSA hp Sy d
  exact ⟨⟨S', Y', b, xc.trans (XC.keep k t), xv.trans (XV.keep v k), q, x1, v1, x2.keep fun z hz => k.capA hz,
    v2.trans (XV.keep v k)⟩, k⟩

set_option maxHeartbeats 8000000 in
/-- **`end_timeslice` from a Reply-walk bundle state** to the walk's post (`sched.end_timeslice.s1a`'s body, from
`RpW s0 s`; `Pz` the placement at `s0`). -/
theorem sched.end_timeslice.rpw (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s0 s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (cto : Bool)
    (R : RpW st H Cs OS Vc ia ie Ac s0 s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s0))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt') (hc : CurOK st H.tcbs s)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have h0 := R.sys.ly.h0
  have E : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ :=
    WP.spec_mono (end_suff.dmd hA 0#u64 a R.blk h0 R.sym R.sys.vr hc) fun r d => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at d ⊢
      exact (R.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks (fun k hk => by rw [h0] at hk; cases hk) d.1 d.2).1.post
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact P0.faults.valid_timeout_handler.p0 st s _ L.total
    · simp
  split
  · split
    · exact E
    · split
      · step with P0.obj.Sc.badge.p0 st _ s L.total as ⟨badge⟩
        exact faults.handle_timeout.rpw hA a (L.curW s) _ Pz R hSA hTS hks hvr hcb
          (fun e => not_runnable_inactive (e ▸ hc.run)) hRV
      · exact E
  · exact E

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` to the Reply-walk post** (QueueBudget2's `charge_budget.all` walk with `RpW`: the ring and the SC's
`CONSUMED` word, the node's `CONSUMED` word, `end_timeslice.rpw`, `reschedule_required`, `set_reprogram`). Per-state
facts as `charge_budget.all`'s, the placement `Pz`, `RunVcpuInv`; the current thread's SC fact and `CanBlock` only
when it is runnable (they are read on the `is_schedulable` branch alone, so an idle current thread qualifies). -/
theorem sched.charge_budget.rpwC (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64) (cto : Bool)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have h0 := B.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  have hcT0 : L.curW s ∈ H.tcbs := q.curT
  have hW : RefillsWF st s (L.cscW s) (H.scBits (L.cscW s)) := hS.wf hcS hcA
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
  have R0 : RpW st H Cs OS Vc ia ie Ac s s := RpW.start B Y h
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  have dK : ∀ {s1 s2 : S}, RpW st H Cs OS Vc ia ie Ac s s1 → DMD st H Cs 0#u64 s1 s2 → (BK s2) →
      RpW st H Cs OS Vc ia ie Ac s s2 ∧ OSKeep st OS s1 s2 :=
    fun R d b => R.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks hp0 d b
  unfold sched.charge_budget
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  have e1 : sc = L.cscW s := sc_post
  subst e1
  step with sched.idle_sc.spec as ⟨s1⟩
  step with sc_ne.spec as ⟨b⟩
  -- the ring and the SC's `CONSUMED` word
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st s s2 (fun b => InRing (L.cscW s) (H.scBits (L.cscW s)) b ∨
      b = core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) ∧
        RefillsWF st s2 (L.cscW s) (H.scBits (L.cscW s))) ?_ ?_
  · split
    · step with sporadic.is_round_robin.spec as ⟨b1⟩
      refine WP.spec_bind (Pₘ := fun s3 => RefillsWF st s3 (L.cscW s) (H.scBits (L.cscW s)) ∧
          WritesIn st s s3 (InRing (L.cscW s) (H.scBits (L.cscW s)))) ?_ ?_
      · split
        · step with obj.Sc.refill_head.spec as ⟨hi, hi_post⟩
          step with obj.Sc.refill_tail.spec as ⟨ti, ti_post⟩
          step with sporadic.get.spec as ⟨hh, hh_post⟩
          step with sporadic.get.spec as ⟨tt, tt_post⟩
          step as ⟨i, _⟩
          step with sporadic.put.spec as ⟨s4, s4_post⟩
          subst hi_post ti_post s4_post
          have h4 := hW.putS (r := { hh with amount := i }) hW.head_lt
          have w4 := hW.frame_putS (r := { hh with amount := i }) hW.head_lt
          obtain ⟨h8, -, -⟩ := hW.bounds
          have hfit : (L.cscW s).val + 96 + 16 * (L.rhead s (L.cscW s)).val + 16 ≤ 2 ^ 64 := by
            have := hW.bounds.2.2; have := hW.inside; have := hW.head_lt; have := hW.le_abs
            have := absMax_lt (H.scBits (L.cscW s)); obtain ⟨-, hm, -⟩ := hW.bounds; omega
          have htl : (L.rtail s (L.cscW s)).val < (L.rmax (L.putS s (L.cscW s) (L.rhead s (L.cscW s))
              { hh with amount := i }) (L.cscW s)).val := by
            rw [rmax_putS h8 hfit]; exact hW.tail_lt
          step with sporadic.put.spec as ⟨s5, s5_post⟩
          subst s5_post
          exact ⟨h4.putS htl, w4.trans1 (h4.frame_putS htl)⟩
        · exact WP.spec_mono (WP.spec_and (sporadic.budget_check.wf hA a used hW rfl)
            (sporadic.budget_check.fr hA a used hW rfl)) fun s3 hh3 => hh3
      · rintro s3 ⟨h3, w3⟩
        step with obj.Sc.consumed.spec as ⟨ci⟩
        step as ⟨total, _⟩
        step with obj.Sc.set_consumed.spec as ⟨s4, s4_post⟩
        subst s4_post
        have hal : Aligned (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) := by
          obtain ⟨h8, -, -⟩ := sc_lo hP hz
          unfold Aligned; rw [sc_word_val hP hz (by simp [layout.sc.CONSUMED])]; simp [layout.sc.CONSUMED]; omega
        exact ⟨(w3.trans (writesIn_wr hal)).mono fun b hb => by
          rcases hb with hb | hb
          · exact Or.inl hb
          · exact Or.inr hb, h3.wr_cons⟩
    · simp only [WP.spec_ok]; exact ⟨WritesIn.refl _ _, hW⟩
  rintro s2 ⟨w2, wf2⟩
  have hS2 := SCsOK.ringc q hS hX hcS w2 wf2
  obtain ⟨h2, hB2, hX2, hSg2, ea2, ec2, ecs2, f2⟩ := ring_bx q hB hX hSg hcS w2
  have b2 : BK s2 := ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  have d2 : DMD st H Cs 0#u64 s s2 := DMD.ofNSc h h0 Y B.vr (w2.mono fun b hb => by
    rcases hb with hr | e
    · have hv80 := hr.1
      exact NScW.ofSC hcS hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hcS hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩)
  obtain ⟨R2, -⟩ := dK R0 d2 b2
  have rv2 : ∀ y ∈ H.tcbs, L.mem s2 (runVcpuA y) = L.mem s (runVcpuA y) := fun y hy =>
    w2.mem_eq (field_aligned (K := 3672#u64) (q.tcbs y hy) (by simp) (by simp)) fun hb => by
      have hal := field_aligned (K := 3672#u64) (q.tcbs y hy) (by simp) (by simp)
      rcases hb with hr | e
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal hr.inSC)) hy (q.tcbs y hy) (K := 3672#u64) (by simp) rfl
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal (by rw [show wa y 3672#u64 = _ from e]; exact inC))) hy (q.tcbs y hy) (K := 3672#u64)
          (by simp) rfl
  -- the node's `CONSUMED`
  step with sched.set_consumed.spec as ⟨s3, s3_post⟩
  rw [show L.nodeA s2 layout.node.CONSUMED = L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED from rfl] at s3_post
  obtain ⟨h3, hB3, hX3, hSg3, ea3, ec3, ecs3, f3⟩ := node_bx (o := layout.node.CONSUMED) (v := 0#u64) h2 hB2 hX2 hSg2
    (by simp [layout.node.CONSUMED, LowFree]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have hN2 := h2.nodes _ h2.cur
  have hco : (layout.node.CONSUMED).val = 40 := by simp [layout.node.CONSUMED]
  have hS3 : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac
      (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) := by
    obtain ⟨-, hc⟩ := objs_omega hX2.1 hS2.sub
    refine SCsOK.wr h2 hS2 hX2 (nodeAt_aligned hN2 (by rw [hco]; omega) (by rw [hco])) (fun y hy => ?_) ?_
      (fun c hc' => ?_) (fun c hc' => out_ne_node (h2.omega _ (spor_omega hX2.1 hc')) h2.cur hN2 (by rw [hco]; omega))
      (fun c hc' e => absurd e (out_ne_node (h2.omega _ (hS2.sub _ (hX2.1.repW c hc'))) h2.cur hN2 (by rw [hco]; omega)))
    · rw [scA_eq]; exact fun e => node_ne_field hN2 (by rw [hco]; omega) hy (h2.tcbs y hy) (by simp)
        (UScalar.eq_of_val_eq e)
    · intro e
      simp only [LawfulStore.nodeA] at e
      rw [nodeAt_val hN2 (by rw [hco]; omega), nodeAt_val hN2 (by simp [layout.node.CUR_SC]), hco] at e
      simp [layout.node.CUR_SC] at e
    · obtain ⟨-, -, c3, c4, c5⟩ := hc c hc'
      exact ⟨out_ne_node (h2.omega _ c3) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c4) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c5) h2.cur hN2 (by rw [hco]; omega)⟩
  have d3 : DMD st H Cs 0#u64 s2 (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) :=
    nodew_dmd b2 h0 R2.sym R2.sys.vr h2.cur (by rw [hco]; omega) (by rw [hco]) (by rw [hco]; omega)
      (fun _ => by rw [hco]; omega)
  have rv3 : ∀ y ∈ H.tcbs, L.mem (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) (runVcpuA y) =
      L.mem s2 (runVcpuA y) := fun y hy =>
    L.mem_wr_ne (nodeAt_aligned hN2 (by rw [hco]; omega) (by rw [hco]))
      (field_aligned (K := 3672#u64) (h2.tcbs y hy) (by simp) (by simp))
      (fun e => node_ne_field hN2 (by rw [hco]; omega) hy (h2.tcbs y hy) (K := 3672#u64) (by simp)
        (UScalar.eq_of_val_eq e))
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3 d3 rv3
  have b3 : BK s3 := ⟨⟨Q, R, h3⟩, hB3, hX3, hS3, hSg3⟩
  obtain ⟨R3, -⟩ := dK R2 d3 b3
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have hcT : L.curW s ∈ H.tcbs := hcT0
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec3, ec2, (f3 _ hcT).1, (f2 _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f3 _ hcT).2.1.trans (f2 _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec3, ec2, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 := ⟨hrun, hbd, hrl, by
      rw [ecs3, ecs2, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd), by rw [ea3, ea2, ec3, ec2]; exact hna, hrm⟩
    have hcb := hcb hrunS
    have eq' : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := (f3 _ hcT).2.2.trans (f2 _ hcT).2.2
    have esa : L.mem s3 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := (f3 _ hcT).1.trans (f2 _ hcT).1
    have hcb3 : CanBlock st H.tcbs Ac s3 (L.curW s3) := by
      rw [ec3, ec2]
      exact ⟨hcb.mem, by rw [est]; exact hcb.nb, by rw [est]; exact hcb.nrp, by rw [eq']; exact hcb.nq,
        by rw [eq']; exact hcb.nr, by rw [ea3, ea2]; exact hcb.na, by rw [d3.idle, d2.idle]; exact hcb.ni,
        by rw [esa]; exact hcb.ac⟩
    have hRV3 : RunVcpuInv st H.tcbs s3 :=
      hRV.keep (fun y hy => (f3 y hy).2.1.trans (f2 y hy).2.1) fun y hy => (rv3 y hy).trans (rv2 y hy)
    refine WP.spec_bind (sched.end_timeslice.rpw hA a cto R3 Pz hSA hTS hks hvr hc hcb3 hRV3) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id P4.2.2.1
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 h4)) ?_
    rintro s5 ⟨⟨p5, -, -, -⟩, f5⟩
    obtain ⟨b5, -, d5⟩ := qstep 0#u64 P4.2.2.1 h0 P4.2.1 P4.1.vr p5 f5
    have P5 := (RpPost.dmdK P4 Pz.heap Pz.os hSA Pz.core0 hvr hks hp0 d5 b5).1
    obtain ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩ := id b5
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    obtain ⟨b6, -⟩ := node_any_blk b5 h5.cur (by rw [rp]; unfold LowFree; omega) (by rw [rp]; omega) (by rw [rp]; omega)
    have d6 := nodew_dmd (p := 0#u64) (v := 1#u64) b5 h0 P5.2.1 P5.1.vr h5.cur (o := layout.node.REPROGRAM)
      (by rw [rp]; omega) (by rw [rp]) (by rw [rp]; omega) (fun _ => by rw [rp]; omega)
    exact (WP.spec_ok _).2 (RpPost.dmdK P5 Pz.heap Pz.os hSA Pz.core0 hvr hks hp0 d6 b6).1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact R3.post

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` to the Reply-walk post** (QueueBudget2's `charge_budget.all` walk with `RpW`: the ring and the SC's
`CONSUMED` word, the node's `CONSUMED` word, `end_timeslice.rpw`, `reschedule_required`, `set_reprogram`). Per-state
facts as `charge_budget.all`'s, the placement `Pz`, the current thread can block, `RunVcpuInv`. -/
theorem sched.charge_budget.rpw (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64) (cto : Bool)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s s' ⦄ :=
  sched.charge_budget.rpwC (Vc := Vc) hA a used cto B Y h Pz hSA hTS hks hvr (fun _ => hcsc) hna hcA
    (fun _ => hcb) hRV

section top2
variable {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}

/-- **`charge_budget` keeps the S1a step post** (`charge_budget.rpw`, `S1aStepR2K.ofRpPost`). -/
theorem sched.charge_budget.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64) (cto : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BK s) (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.charge_budget.rpw (Vc := Vc) hA a used cto B Y h Pz I.del.sca I.ts hks I.del.vr hcsc hna hcA
    hcb hRV) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact S1aStepR2K.ofRpPost I P C Df R sep KC

end top2

set_option maxHeartbeats 8000000 in
/-- **`check_budget` / `check_budget_restart` to the Reply-walk post** (`charge_budget.rpw`; the restart of a runnable
current thread as a `DMD ct` step, the thread named since live). -/
theorem sched.check_budget_restart.rpw (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) :
    sched.check_budget_restart st ar s a ⦃ r => RpPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ := by
  have h0 := B.ly.h0
  have CB : sched.check_budget st ar s a ⦃ r => RpPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ := by
    unfold sched.check_budget
    step with sched.cur_sc.spec as ⟨sc⟩
    step with sched.consumed.spec as ⟨c⟩
    step with sporadic.sufficient.ok (st := st) hA as ⟨b⟩
    split
    · unfold sched.is_cur_domain_expired
      simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
      have hnd : ¬ ((1#u64) > (1#u64)) := by simp
      simp only [hnd, ↓reduceIte, bind_ok, WP.spec_ok]
      exact (RpW.start (Vc := Vc) B Y h).post
    · refine WP.spec_bind (sched.charge_budget.rpw (Vc := Vc) hA a c true B Y h Pz hSA hTS hks hvr hcsc hna hcA
        hcb hRV) ?_
      rintro ⟨s1, a1⟩ P1
      simp only [WP.uncurry'_pair] at P1
      exact (WP.spec_ok _).2 P1
  unfold sched.check_budget_restart
  refine WP.spec_bind CB ?_
  rintro ⟨r, s1, a1⟩ P1
  try simp only [WP.uncurry'_pair]
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have hct : ct ∈ H.tcbs := by rw [ct_post]; exact P1.2.2.1.1.choose_spec.choose_spec.curT
  split
  · exact (WP.spec_ok _).2 P1
  step with sched.is_runnable.spec' as ⟨b, b_post⟩
  split
  · rename_i hb
    have hrun := b_post hb
    obtain ⟨hnb, hnr⟩ := runnable_ok hrun
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restart_blk (Es := ∅) s1 ct P1.2.2.1 hct hnb hnr)
      (sched.set_thread_state.dmdT ct _ P1.2.2.1 h0 P1.2.1 P1.1.vr hct hnr)) fun s2 hh => ?_
    obtain ⟨⟨b2, -, -, -⟩, d2⟩ := hh
    refine (WP.spec_ok _).2 (RpPost.dmdK P1 Pz.heap Pz.os hSA Pz.core0 hvr hks (fun k hk hia => ?_) d2 b2).1
    have e : H ct = some .tcb := hct
    rw [e] at hk; cases hk
    exact P1.1.ln ct .tcb hct (LiveQ.tcb hct (Or.inl fun e' => not_runnable_inactive (e' ▸ hrun))) hia
  · exact (WP.spec_ok _).2 P1

end Fl4ProofsA64.P1.W7.R.ST
