/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c1 part 2): **the end of a timeslice without a timeout fault**.

* **`sched.append.kwB8`**: QueueFootS's `append.kw` over QueueFoot8's `K8` words (as `enqueue.kwB8`).
* **`end_suff.dmd`**: QueueBudget2's `end_suff` block (the current thread appended, or its SC postponed) is a `DMD p`
  step with `BlkOK` at its end (S1aCYieldTo's `qstep`; the postpone as S1aCReplyTl's `postpone.dmd`, from `CurOK`).

Named premises: [P] `P0.ArchTotal`.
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

end Fl4ProofsA64.P1.W7.R.ST
