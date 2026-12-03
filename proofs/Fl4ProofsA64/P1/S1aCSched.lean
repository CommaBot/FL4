/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c2 part 2): **the scheduler's switch to a thread**.

* **`sched.switch_to_thread.dmd`**: `switch_to_thread t` (`set_vm_root` writes nothing, QueueSwitch's
  `set_vm_root_same`; `dequeue`; the current node's `CUR_THREAD` word) is a `DMD p` step with `BlkOK` at its end
  (S1aCYieldTo's `qstep`, QueueSchedule's `set_cur_thread.sch`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCBufAt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`switch_to_thread t` is a `DMD p` step** (module docstring). -/
theorem sched.switch_to_thread.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (t : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs)
    (hbd : L.mem s (scA t) ≠ 0#u64) (hta : L.mem s (scA t) ∈ Ac) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold sched.switch_to_thread
  refine WP.spec_bind (set_vm_root_same hA s a t) ?_
  rintro ⟨s1, a1⟩ e
  simp only [WP.uncurry'_pair] at e
  subst e
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s1 t Q R q hB hSg ht)
    (K8.sched.dequeue.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 t q ht)) ?_
  rintro s2 ⟨⟨p2, -, -⟩, f2⟩
  obtain ⟨b2, -, d2⟩ := qstep p h h0 Y VR p2 f2
  obtain ⟨⟨Q2, R2, q2⟩, hB2, -, -, hSg2⟩ := id b2
  refine WP.spec_bind (WP.spec_and (sched.set_cur_thread.sch s2 t Q2 R2 q2 hB2 hSg2 ht
    (fun _ => by rw [p2.fr.sc t ht]; exact hbd) (fun _ => by rw [p2.fr.sc t ht]; exact hta))
    (sched.set_cur_thread.spec s2 t)) ?_
  rintro s3 ⟨⟨p3, -, -⟩, e3⟩
  have f3 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s2 s3 := by
    rw [e3]; exact K8.foot_node (q2.nodes _ q2.cur) q2.cur (by rw [curth0]; omega) (by rw [curth0])
      (by rw [curth0]; omega)
  obtain ⟨b3, -, d3⟩ := qstep p b2 h0 d2.sym d2.vr p3 f3
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨d2.trans d3, b3⟩


set_option maxHeartbeats 4000000 in
/-- **`timer.remove t` is a `DMD p` step**: it writes the timer words of `t` and of the armed keys of `t`'s core's tree
(TimerRBRmv's `timer.remove.rb`); those keys are live by their nonzero deadline, `t`'s deadline word becomes null. -/
theorem timer.remove.dmd (p : U64) {s : S} (t : U64) (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) :
    timer.remove st s t ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (WP.spec_and (timer.remove.lv s t h ht)
    (K8.timer.remove.tf (s0 := s) s t (K8.TF.start h) ht)) (timer.remove.rb s t C.tcb ht (TInv.rb h) C.nodes)) ?_
  rintro s' ⟨⟨⟨h', g, -, -, -⟩, tf⟩, -, -, -, x⟩
  have f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' := K8.Foot.d tf.2.1
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g (fun y k hk => by
      have hk' : k = 3528 := hk
      exact ⟨by omega, by omega, by omega⟩),
    Y.yld.lv hX.2.2.yt g (fun y k hk => by have hk' : k = 3528 := hk; omega) (fun c k hk => (hk : False).elim)⟩
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
    (fun y hy e => by
      rw [stA_eq, g.t y hy 3328#u64 (by unfold LvO; simp) (show ¬ ((3328#u64 : U64).val = 3528) by simp), ← stA_eq]
      exact e)
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q ∈ H.tcbs ∧ L.mem s (tdA q) ≠ 0#u64) s s' := by
    refine ⟨fun y hy hE K hK => ?_, fun c hc _ o ho => g.c c hc o ho False.elim,
      fun n hn _ o ho => g.n n hn o ho False.elim,
      fun r hr _ => g.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) False.elim,
      fun c hc _ _ e => (g.hd c hc).symm.trans e⟩
    by_cases hk : K.val = 3528
    · rcases x with ⟨-, rfl⟩ | ⟨c, hc, W, hW, -, w⟩
      · rfl
      · have hyW : y ∉ W.keys := fun hyW => hE ⟨hy, hW.armed y hyW⟩
        exact (KeepOut.of_wi C.tcb (C.nodes c hc) w).fld y hy hyW K hK.lt.1 hK.lt.2
    · exact g.t y hy K hK hk
  exact ⟨DMD.ofK (E := fun q => q ∈ H.tcbs ∧ L.mem s (tdA q) ≠ 0#u64) h h0 Y Y' VR' (footD_es f) K
    (fun q hq => Or.inr (Or.inr (LiveQ.tcb hq.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq.2))))))))
    (EpM.ofK (ep_kept_kwd h f)) g.idle
    (g.t _ hI 3464#u64 (by unfold LvO; simp) (show ¬ ((3464#u64 : U64).val = 3528) by simp)), h'⟩

/-- A low state-block word (offset below 224) is an `Ω` word outside the frame words. -/
theorem ks_lo {s : S} (h : BK s) {o : U64} (ho : o.val < 224) (h8 : o.val % 8 = 0) :
    wa (L.ksb s) o ∈ H.omega ∧ wa (L.ksb s) o ∉ H.frame := by
  have h0 := h.1.choose_spec.choose_spec
  have hSg := h.2.2.2.2
  have hN := h0.nodes _ h0.cur
  refine ⟨hSg.ksΩ _ (by omega) h8, fun hs => ?_⟩
  have hk := hSg.ks _ hs
  have hf := hN.fits
  simp only [LawfulStore.nodeBase] at hf
  have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  rw [hv] at hk; omega

/-- The walk bundle of a non-transferring step (S1aCReplyW's `RpW` with every `OS` slot kept). -/
def SW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s0 s : S) : Prop :=
  RpW st H Cs OS Vc ia ie Ac s0 s ∧ OSKeep st OS s0 s

section sw
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

theorem SW.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s) :
    SW st H Cs OS Vc ia ie Ac s s :=
  ⟨RpW.start B Y h, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **A `DMD p` step keeps the walk bundle** (`p` named, or null or in the idle area). -/
theorem SW.dmd {p : U64} {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : SW st H Cs OS Vc ia ie Ac s0 s' :=
  have R := W.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  ⟨R.1, W.2.trans' R.2⟩

theorem SW.dmd0 {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (d : DMD st H Cs 0#u64 s s') (b : BK s') : SW st H Cs OS Vc ia ie Ac s0 s' :=
  W.dmd I hc0 hks (fun k hk => by rw [W.1.sys.ly.h0] at hk; cases hk) d b

set_option maxHeartbeats 4000000 in
/-- **A queue step writing `K8` words and low state-block words keeps the walk bundle** (S1aCTime's
`update_timestamp.keepS` route: `SysL.dfN`, `DFB.oskX`, `TabKeep.ofW`, `ArmVsK.ofFoot`; the state-block words are off
every slot by `A64Layout.kslo`). -/
theorem SW.dfK {Ko : Set Nat} {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hKo : ∀ o ∈ Ko, o < 224 ∧ o % 8 = 0)
    (P : Post st H.tcbs Cs H.omega H H.frame Ac s s')
    (w : WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits Ko s)) : SW st H Cs OS Vc ia ie Ac s0 s' := by
  have R := W.1
  obtain ⟨Q, Rq, q⟩ := R.blk.1
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt := by rw [R.ksb]; exact I.del.vr
  have hH := I.del.heap
  have hO := I.del.os
  have C := LvC.of_blk R.blk
  have l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' := LvF.of_fr C P.fr
  obtain ⟨-, -, hX1, hS1, hSg1⟩ := id R.blk
  have b' : BK s' := ⟨P.inv, P.bnd, hX1.fr P.fr, hS1.fr P.fr, hSg1.fr P.fr⟩
  have d : DFB st H Cs (L.curW s) ∅ (fun b => ∃ o : U64, o.val ∈ Ko ∧ b = wa (L.ksb s) o) s s' :=
    ⟨w.mono fun b hb => by
      rcases hb with hk | ⟨o, h1, -, -, e⟩
      · exact Or.inl (Or.inl hk)
      · exact Or.inr ⟨o, h1, e⟩, l.mono (LvF.none_le _)⟩
  have hBw : ∀ b, (∃ o : U64, o.val ∈ Ko ∧ b = wa (L.ksb s) o) → b ∈ H.omega ∧ b ∉ H.frame := by
    rintro b ⟨o, ho, rfl⟩
    exact ks_lo R.blk (hKo _ ho).1 (hKo _ ho).2
  have hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ ∃ o : U64, o.val ∈ Ko ∧ b = wa (L.ksb s) o := by
    rintro x hx b h1 h2 ⟨o, ho, rfl⟩
    exact R.sys.ly.kslo o (hKo _ ho).1 x hx ⟨h1, h2⟩
  have k : OSKeep st OS s s' := DFB.oskX (Xq := ∅) hO R.blk hBo d
  obtain ⟨S', Y'⟩ := SysL.dfN hH hO R.blk hBw hBo R.sys R.sym d l
  have F : TabF st H Cs OS s := TabF.of hvr q R.sys.ly.ksw hc0
  have nA : ∀ b, DfW st H.tcbs Cs H.frame H.scBits Ko s b → ¬ AsW (L.ksb s) b :=
    fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd
  have t : TabKeep st s s' := TabKeep.ofW hvr w nA
  have v : ArmVsK st H OS Vc s s' := ArmVsK.ofFoot hH q w (fun b hd => Or.inl hd) nA
  exact ⟨⟨S', Y', b', R.xc.trans (XC.keep k t), R.xv.trans (XV.keep v k), R.xs.keep fun z hz => k.capA hz⟩,
    W.2.trans' k⟩

end sw

set_option maxHeartbeats 4000000 in
/-- **A write of a free word of the current core's node** (`LowFree`, not a timer-tree word, not `CUR_SC`) from a
`BlkOK` state is a `DMD p` step to a `BlkOK` state (QueueSchedCtl's `node_any_blk` over a `WritesIn` footprint). -/
theorem nodeW_step (p : U64) {o : U64} {s s' : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (ho : LowFree o.val) (hto : o.val ≠ 88 ∧ o.val ≠ 104 ∧ o.val ≠ 112)
    (h24 : o.val ≠ 24) (w : WritesIn st s s' (· = L.nodeAt s (L.cpu s) o)) :
    DMD st H Cs p s s' ∧ BK s' := by
  obtain ⟨⟨Q, R, h1⟩, hB, hX, hS, hSg⟩ := id h
  have hO := hX.1
  have hN := h1.nodes _ h1.cur
  have ho' : o.val < 4288 := by unfold LowFree at ho; omega
  have h8 : o.val % 8 = 0 := by unfold LowFree at ho; omega
  have hi8 : o.val ≠ 8 := by unfold LowFree at ho; omega
  have wF : WritesIn st s s' (L.Free s H.omega Cs) := w.mono fun b hb => hb ▸ free_cur_node h1.cur ho
  obtain ⟨h2, hB2⟩ := free_step h1 hB wF
  have ki := (free_keys h1 wF).2.2.1
  have hcs : L.cscW s' = L.cscW s := by
    unfold LawfulStore.cscW; rw [cscW_eq w.1 w.2.1]; unfold LawfulStore.nodeA
    refine w.mem_eq (nodeAt_aligned hN (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])) ?_
    intro e; have := congrArg UScalar.val e
    rw [nodeAt_val hN (by simp [layout.node.CUR_SC]), nodeAt_val hN ho'] at this
    simp [layout.node.CUR_SC] at this; omega
  have hX2 := hX.writes h1.tcbs w (fun b hb => hb ▸ not_prot_node h1 hO hSg.sub h1.cur ho')
    (by rw [hcs]; exact hX.2.2.cur)
    (hX.tn_writes h1 w (fun b _ e => by
      subst e
      exact notTmW_node h1.tcbs h1.nodes (fun n hn => h1.omega _ (hSg.sub _ (hO.ntB n hn).2)) h1.cur ho' hto)) ki
  have hS2 := SCsOK.node (hi8 := hi8) h1 hS ho' h8 h24 hto w
  have b' : BK s' := ⟨⟨Q, R, h2⟩, hB2, hX2, hS2,
    ⟨hSg.sub, fun b hb => by rw [w.1]; exact hSg.ks b hb, fun o h1 h2 => by rw [w.1]; exact hSg.ksΩ o h1 h2⟩⟩
  exact ⟨DMD.ofNSc h h0 Y VR (w.mono fun b hb => Or.inl ⟨L.cpu s, h1.cur, o, ho', h8, hto.1, fun _ => hi8, hb⟩), b'⟩

end Fl4ProofsA64.P1.W7.R.ST
