/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c2 part 2): **the scheduler's switch to a thread**.

* **`sched.switch_to_thread.dmd`**: `switch_to_thread t` (`set_vm_root` writes nothing, QueueSwitch's
  `set_vm_root_same`; `dequeue`; the current node's `CUR_THREAD` word) is a `DMD p` step with `BlkOK` at its end
  (S1aCYieldTo's `qstep`, QueueSchedule's `set_cur_thread.sch`).
* **`timer.remove.dmd`**: the timer words written are those of the removed thread and of armed keys (live by their
  nonzero deadline, TimerRBRmv's `timer.remove.rb`), so `timer.remove` is a `DMD p` step.
* The walk bundle **`SW s0 s`** (`RpW` with every `OS` slot kept): `SW.dmd` (a `DMD p` step, `p` named),
  **`SW.dfK`** (a queue step writing `K8` words and low state-block words: S1aCTime's `update_timestamp` route, the
  words off every slot by `A64Layout.kslo`), `SW.q` (a queue step), **`nodeW_step`** (a free word of the current node,
  QueueSchedCtl's `node_any_blk` over a footprint).
* **`timer.fire.sw`** (each round: `timer.remove`, the bound notification's `send_signal` — named, live by its bound
  thread —, `REPROGRAM`), **`awaken.sw`**, **`next_domain.sw`** (`DfW KsLo`), **`choose_thread.sw`**,
  **`schedule_choose_new_thread.sw`**, **`switch_sched_context.sw`** (QueueSchedule's switch part as `blkW`; its words
  through `DMD.ofNSc`), **`cand_choose.sw`**.
* **`sched.schedule.sw`** / **`sched.schedule.s1a`**: QueueSchedule's `schedule.inv` walk with `SW`, ending in the S1a
  step post (S1aCStepD's `S1aStepR2K.ofRpW`).

Named premises: [P] `P0.ArchTotal`. Per-state fact: [J] `RunVcpuInv` (QueueFire's, `timer.fire`'s signal). `BufAt`
is not needed (`send_signal.tinv0`).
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

/-- The walk bundle of a non-transferring step (S1aCReplyW's `RpW` with every `OS` slot kept, and QueueVcTy's
`VKeep`: the VCPU words, the TCBs' VCPU links and buffer caps kept, so `VcTy` moves along). -/
def SW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s0 s : S) : Prop :=
  RpW st H Cs OS Vc ia ie Ac s0 s ∧ OSKeep st OS s0 s ∧ VKeep st H.tcbs Vc s0 s

/-- A `K8` word of an empty SC / endpoint set is one of any. -/
theorem kw8_scsE {T Sg Scs Es : Set U64} {Z : U64 → Nat} {s : S} {b : U64} (h : K8.KW st T Cs Sg ∅ Z ∅ s b) :
    K8.KW st T Cs Sg Scs Z Es s b := by
  rcases h with h | h | h | ⟨c, hc, -⟩ | ⟨e, he, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact hc.elim
  · exact he.elim

set_option maxHeartbeats 4000000 in
/-- **A `DfW` footprint keeps the `VcTy` words** (QueueVcTy's `VKeep.of_kwd8` with the low state-block words: off the
VCPU words by `VcTy.ks`, off the TCBs as `Ω` words, off the slots by `A64Layout.kslo`). -/
theorem VKeep.ofDfW {Ko : Set Nat} {OS Vc Ub : Set U64} {s s' : S} (h : BK s)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (w : WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits Ko s)) : VKeep st H.tcbs Vc s s' := by
  obtain ⟨Q, R, q⟩ := h.1
  have hob := h.2.2.1.1
  have hsub := h.2.2.2.2.sub
  have hE : ∀ e ∈ (∅ : Set U64), H e = some .ep ∨ H e = some .ntfn := fun _ he => he.elim
  have ksΩ : ∀ o : U64, o.val < 224 → o.val % 8 = 0 → OutsideObjs st H.tcbs Cs s (wa (L.ksb s) o) :=
    fun o ho h8 => q.omega _ (ks_lo h ho h8).1
  have lk : ∀ t ∈ H.tcbs, ∀ K' : U64, (K'.val = 3664 ∨ K'.val = 3672) → L.mem s' (wa t K') = L.mem s (wa t K') :=
    fun t ht K' hK => by
      have hn := lnk_not_kw8 (Scs := H.scs) (Es := ∅) q hob hsub hE ht hK
      refine WritesIn.mem_eq w (field_aligned (q.tcbs t ht) (by omega) (by omega)) fun hF => ?_
      rcases hF with hk | ⟨o, -, ho, h8, e⟩
      · exact hn.1 (kw8_scsE hk)
      · have hK1 : K'.val < 4096 := by omega
        exact out_ne_field (ksΩ o ho h8) ht (q.tcbs t ht) hK1 (by rw [e])
  have cw : ∀ y ∈ OS, ∀ b, W7.CapW H.tcbs H.omega H.frame b → y.val ≤ b.val → b.val < y.val + 32 → Aligned b →
      L.mem s' b = L.mem s b := fun y hy b hb h1 h2 hal =>
    WritesIn.mem_eq w hal fun hF => by
      rcases hF with hk | ⟨o, -, ho, h8, e⟩
      · exact kw7_not_os (Es := ∅) q hsub hA hE hy hb h1 h2 (K8.KW.to7 (kw8_scsE hk))
      · subst e; exact kslo o ho y hy ⟨h1, h2⟩
  refine ⟨w.1, fun b hb => ?_, fun t ht => lk t ht _ (Or.inl (by simp)),
    fun t ht => lk t ht 3672#u64 (Or.inr (by simp)), fun t ht => Or.inl ?_⟩
  · obtain ⟨hal, hΩ, hS⟩ := hv.w hb
    have hn := vcw_not_kw8 (Scs := H.scs) (Es := ∅) q hV hE ⟨hΩ, hS⟩ hb
    refine WritesIn.mem_eq w hal fun hF => ?_
    rcases hF with hk | ⟨o, -, ho, h8, e⟩
    · exact hn.1 (kw8_scsE hk)
    · exact hv.ks b hb o (by omega) e.symm
  · have hy := hV.bcov t ht
    obtain ⟨v8, -, -⟩ := vals hO hy
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, cw _ hy _ (hO.cw0 hy) (by omega) (by omega) (hO.al0 hy),
      cw _ hy _ (hO.cw hy (k := 8#u64) (by simp) (by simp)) (by omega) (by omega)
        (hO.al hy (k := 8#u64) (by simp) (by simp))]

section sw
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

theorem SW.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s) :
    SW st H Cs OS Vc ia ie Ac s s :=
  ⟨RpW.start B Y h, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, VKeep.refl s⟩

/-- **A `DMD p` step keeps the walk bundle** (`p` named, or null or in the idle area). -/
theorem SW.dmd {p : U64} {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : SW st H Cs OS Vc ia ie Ac s0 s' :=
  have R := W.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  have h := W.1.blk
  ⟨R.1, W.2.1.trans' R.2, W.2.2.trans (VKeep.of_kwd8 I.del.os I.del.vc I.del.sca h.1.choose_spec.choose_spec
    h.2.2.1.1 h.2.2.2.2.sub (fun _ he => he) (I.vty.keep W.2.2) d.w)⟩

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
    W.2.1.trans' k, W.2.2.trans (VKeep.ofDfW R.blk hO I.del.vc I.del.sca (I.vty.keep W.2.2) R.sys.ly.kslo w)⟩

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

section fire
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

set_option maxHeartbeats 8000000 in
/-- **`timer.fire`'s loop keeps the walk bundle**: each round `timer.remove` (`timer.remove.dmd`), the bound
notification's `send_signal` (`send_signal.dmd`, the notification named: live by its bound thread), the `REPROGRAM`
word (`nodeW_step`); [J] `RunVcpuInv` carried (QueueFire's `timer.fire_loop.tinv` keeps). -/
theorem timer.fire_loop.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A) (now i : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hRV : RunVcpuInv st H.tcbs s) :
    timer.fire_loop st ar s a now i ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have h0 := W.1.sys.ly.h0
  unfold timer.fire_loop
  apply loop.spec_decr_nat (measure := fun x => 32 - x.2.2.val)
    (inv := fun x => SW st H Cs OS Vc ia ie Ac s0 x.1 ∧ RunVcpuInv st H.tcbs x.1)
  · rintro ⟨s1, a1, i1⟩ ⟨W1, r1⟩
    simp only at W1 r1
    unfold timer.fire_loop.body
    dsimp only
    split
    · rename_i hi
      have hi32 : i1.val < 32 := by simpa using hi
      step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
      step with obj.node_get.spec as ⟨t, et⟩
      step with obj.Tcb.is_null.spec as ⟨b, eb⟩
      split
      · exact (WP.spec_ok _).2 ⟨W1, r1⟩
      rename_i hb
      have ht0 : t ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      have h1 := W1.1.blk
      obtain ⟨⟨Q1, R1, h1q⟩, -, hX1, -, -⟩ := id h1
      have htT : t ∈ H.tcbs := by
        have := hX1.2.2.tm.min _ h1q.cur
        rw [← ec] at this; rw [← et] at this
        rcases this with e | e
        · exact absurd e ht0
        · exact e
      step with obj.Tcb.timer_deadline.val as ⟨d, ed⟩
      split
      · exact (WP.spec_ok _).2 ⟨W1, r1⟩
      step with obj.Tcb.timer_badge.val as ⟨bd, ebd⟩
      refine WP.spec_bind (WP.spec_and (timer.remove.dmd 0#u64 t h1 h0 W1.1.sym W1.1.sys.vr htT)
        (timer.remove.rvi s1 t h1 r1 htT)) fun s2 hh2 => ?_
      obtain ⟨⟨d2, b2⟩, r2⟩ := hh2
      have W2 := W1.dmd0 I hc0 hks d2 b2
      step with obj.Tcb.bound_ntfn.val as ⟨n, en⟩
      refine WP.spec_bind (Pₘ := fun r : S × A => SW st H Cs OS Vc ia ie Ac s0 r.1 ∧ RunVcpuInv st H.tcbs r.1) ?_ ?_
      · split
        · rename_i hn0
          have hn0' : L.mem s2 (boundA t) ≠ 0#u64 := by rw [← en]; exact bne_ne hn0
          have hn : n ∈ H.ntfns := by rw [en]; exact b2.2.2.1.2.2.bnd t htT hn0'
          have hH : H n = some .ntfn := hn
          have bt : L.mem s2 (ntfnBtA n) = t := by rw [en]; exact b2.2.2.1.2.2.bs.tb t htT hn0'
          refine WP.spec_mono (WP.spec_and (WP.spec_and
            (notification.send_signal.dmd hA a1 n bd b2 hn hH h0 W2.1.sym W2.1.sys.vr
              (fun y hy hb => r2.blocked hy hb))
            (notification.send_signal.tinv0 hA s2 a1 n bd b2 hn hH r2))
            (notification.send_signal.rvi hA s2 a1 n bd b2 hn hH r2)) fun r hr => ?_
          obtain ⟨s3, a3⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          obtain ⟨⟨d3, b3⟩, r3⟩ := hr
          refine ⟨W2.dmd I hc0 hks (fun k hk hia => ?_) d3 b3, r3⟩
          rw [hH] at hk; cases hk
          exact W2.1.sys.ln n .ntfn hH (LiveQ.ntfn hH (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 htT)))) hia
        · exact (WP.spec_ok _).2 ⟨W2, r2⟩
      rintro ⟨s3, a3⟩ ⟨W3, r3⟩
      simp only at W3 r3
      try simp only [WP.uncurry'_pair]
      step with LawfulStore.cur_cpu_spec as ⟨c3, ec3⟩
      step with obj.node_set.spec as ⟨s4, es4⟩
      step as ⟨i4, ei4⟩
      try simp only [WP.spec_ok]
      subst es4 ec3
      have b3 := W3.1.blk
      have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
      obtain ⟨d4, b4⟩ := nodeW_step 0#u64 b3 h0 W3.1.sym W3.1.sys.vr (by rw [rp]; unfold LowFree; omega)
        (by rw [rp]; omega) (by rw [rp]; omega)
        (writesIn_wr (nodeAt_aligned (b3.1.choose_spec.choose_spec.nodes _ b3.1.choose_spec.choose_spec.cur)
          (by rw [rp]; omega) (by rw [rp])))
      exact ⟨W3.dmd0 I hc0 hks d4 b4, reprogram.rvi b3 r3, by omega⟩
    · exact (WP.spec_ok _).2 ⟨W1, r1⟩
  · exact ⟨W, hRV⟩

theorem timer.fire.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hRV : RunVcpuInv st H.tcbs s) :
    timer.fire st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  unfold timer.fire
  refine WP.spec_bind (L.cur_cpu_spec s) fun c _ => ?_
  refine WP.spec_bind (obj.node_get.spec s c _) fun now _ => ?_
  exact timer.fire_loop.sw hA a now 0#u64 I hc0 hks W hRV

end fire

section awaken
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

set_option maxHeartbeats 8000000 in
/-- **`awaken`'s release loop keeps the walk bundle**: `release_remove` (a queue step, `qstep`) and
`possible_switch_to` (MdbSigL's `possible_switch_to.dmd`), as QueueSchedStep's `awaken_loop.sch`. -/
theorem sched.awaken_loop.sw {s0 s : S} (fuel : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    sched.awaken_loop st s fuel ⦃ s' => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have h0 := W.1.sys.ly.h0
  unfold sched.awaken_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => SW st H Cs OS Vc ia ie Ac s0 x.1)
  · rintro ⟨s1, fu⟩ W1
    simp only at W1
    have h1 := W1.1.blk
    obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hSg1⟩ := id h1
    dsimp only
    unfold sched.awaken_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 W1
    step as ⟨fuel1, ef1⟩
    step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
    step with obj.node_get.spec as ⟨i1, ei1⟩
    step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
    split
    · exact (WP.spec_ok _).2 W1
    rename_i hb
    step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
    step with sporadic.ready.spec as ⟨b1, eb1⟩
    split <;> try (exact (WP.spec_ok _).2 W1)
    have hR := q1.release _ q1.cur
    have hhead : i1 = (L.relQ s1 (L.cpu s1)).head := by subst_vars; rfl
    have hne : i1 ≠ 0#u64 := by simpa [b_post] using hb
    have hmem : i1 ∈ R1 (L.cpu s1) := by
      rw [hhead, hR.head] at hne ⊢
      cases hR' : R1 (L.cpu s1) with
      | nil => rw [hR'] at hne; exact absurd rfl hne
      | cons x xs => simp
    have hT1 : i1 ∈ H.tcbs := q1.memTR q1.cur hmem
    refine WP.spec_bind (WP.spec_and (sched.release_remove.sch s1 i1 Q1 R1 q1 hB1 hSg1 hT1)
      (K8.sched.release_remove.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 i1 q1 hT1)) ?_
    rintro s2 ⟨⟨P2, -, -, hst2⟩, f2⟩
    obtain ⟨b2, -, d2⟩ := qstep 0#u64 h1 h0 W1.1.sym W1.1.sys.vr P2 f2
    have W2 := W1.dmd0 I hc0 hks d2 b2
    have hrun : Runnable (L.mem s2 (stA i1)) := by
      rw [hst2 i1 hT1]; exact q1.runR _ q1.cur i1 hmem
    have hrel : (L.mem s1 (inqA i1) &&& sched.Q_RELEASE) ≠ 0#u64 :=
      (q1.released i1 hT1).2 (by rw [q1.inR _ q1.cur i1 hmem]; exact hmem)
    refine WP.spec_bind (sched.possible_switch_to.dmd 0#u64 i1 b2 h0 W2.1.sym W2.1.sys.vr hT1 hrun (fun hz => by
      rw [P2.fr.sc i1 hT1] at hz ⊢; exact hB1.sact i1 hT1 (Or.inr (Or.inl hrel)) hz)) ?_
    rintro s3 ⟨d3, b3⟩
    simp only [WP.spec_ok]
    exact ⟨W2.dmd0 I hc0 hks d3 b3, by omega⟩
  · exact W

/-- **`awaken` keeps the walk bundle** (`timer.fire.sw`, `awaken_loop.sw`). -/
theorem sched.awaken.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.awaken st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  unfold sched.awaken
  refine WP.spec_bind (timer.fire.sw hA a I hc0 hks W hRV) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  refine WP.spec_bind (sched.awaken_loop.sw _ I hc0 hks hh.1) fun s2 W2 => ?_
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact W2

end awaken

section choose
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

/-- The low state-block offsets (8-aligned, below 224). -/
def KsLo : Set Nat := {n | n < 224 ∧ n % 8 = 0}

theorem dfw_ks {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {o v : U64}
    (q : SchedQueuesInv st H.tcbs Cs H.omega H s Q R) (ho : o.val < 224) (h8 : o.val % 8 = 0) :
    WritesIn st s (L.wr s (wa (L.ksb s) o) v) (DfW st H.tcbs Cs H.frame H.scBits KsLo s) :=
  (writesIn_wr (ks_aligned q (by omega) h8)).mono fun _ hb => Or.inr ⟨o, ⟨ho, h8⟩, ho, h8, hb⟩

theorem DfW.step {Ko : Set Nat} {s1 s2 s3 : S}
    (w1 : WritesIn st s1 s2 (DfW st H.tcbs Cs H.frame H.scBits Ko s1))
    (w2 : WritesIn st s2 s3 (DfW st H.tcbs Cs H.frame H.scBits Ko s2)) :
    WritesIn st s1 s3 (DfW st H.tcbs Cs H.frame H.scBits Ko s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (DfW.ksb w1.1)

/-- **`next_domain` writes low state-block words and the `REPROGRAM` node word** (QueueFootS's `next_domain.sfoot`
over `DfW KsLo`). -/
theorem sched.next_domain.dfw {s : S} (h : BK s) :
    sched.next_domain st s ⦃ s' => WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits KsLo s) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hS⟩ := id h
  unfold sched.next_domain
  have hST : P0.StoreTotal st := L.total
  step with obj.ks_get.spec as ⟨i, _⟩
  step as ⟨idx, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun idx1 _ => ?_
  refine WP.spec_bind (WP.spec_and (ks_set.sch s Q R q hB hS (o := layout.ks.DOM_SCHED_IDX) (v := idx1)
    (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX])) (obj.ks_set.spec s _ idx1)) ?_
  rintro s1 ⟨⟨⟨h1, hB1, f1⟩, -, -⟩, e1⟩
  have F1 : WritesIn st s s1 (DfW st H.tcbs Cs H.frame H.scBits KsLo s) := by
    rw [e1]; exact dfw_ks q (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX])
  refine WP.spec_bind (WP.spec_and (sched.set_reprogram.sch s1 Q R h1 hB1 (hS.fr f1))
    (sched.set_reprogram.spec s1)) ?_
  rintro s2 ⟨⟨⟨h2, hB2, f2⟩, -, -⟩, e2⟩
  have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have F2 : WritesIn st s1 s2 (DfW st H.tcbs Cs H.frame H.scBits KsLo s1) := by
    rw [e2]; unfold LawfulStore.nodeA
    exact (writesIn_wr (nodeAt_aligned (h1.nodes _ h1.cur) (by rw [rp]; omega) (by rw [rp]))).mono fun b hb => by
      subst hb; exact Or.inl (K8.kw_node h1.cur (by rw [rp]; omega) (by rw [rp]; omega))
  refine WP.spec_bind (WP.spec_and (ks_set.sch s2 Q R h2 hB2 ((hS.fr f1).fr f2) (o := layout.ks.WORK_UNITS) (v := 0#u64)
    (by simp [layout.ks.WORK_UNITS]) (by simp [layout.ks.WORK_UNITS])) (obj.ks_set.spec s2 _ 0#u64)) ?_
  rintro s3 ⟨⟨⟨h3, hB3, f3⟩, -, -⟩, e3⟩
  have F3 : WritesIn st s2 s3 (DfW st H.tcbs Cs H.frame H.scBits KsLo s2) := by
    rw [e3]; exact dfw_ks h2 (by simp [layout.ks.WORK_UNITS]) (by simp [layout.ks.WORK_UNITS])
  have hS3 := ((hS.fr f1).fr f2).fr f3
  step with sched.dom_sched_domain.spec as ⟨d⟩
  step with sched.dom_sched_duration.spec as ⟨t⟩
  refine WP.spec_bind (WP.spec_and (ks_set.sch s3 Q R h3 hB3 hS3 (o := layout.ks.CUR_DOMAIN) (v := d)
    (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])) (obj.ks_set.spec s3 _ d)) ?_
  rintro s4 ⟨⟨⟨h4, -, -⟩, -, -⟩, e4⟩
  have F4 : WritesIn st s3 s4 (DfW st H.tcbs Cs H.frame H.scBits KsLo s3) := by
    rw [e4]; exact dfw_ks h3 (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
  refine WP.spec_mono (obj.ks_set.spec s4 _ t) ?_
  intro s5 e5
  have F5 : WritesIn st s4 s5 (DfW st H.tcbs Cs H.frame H.scBits KsLo s4) := by
    rw [e5]; exact dfw_ks h4 (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
  exact DfW.step F1 (DfW.step F2 (DfW.step F3 (DfW.step F4 F5)))

/-- **`next_domain` keeps the walk bundle** (`SW.dfK`). -/
theorem sched.next_domain.sw {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    sched.next_domain st s ⦃ s' => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hSg⟩ := id W.1.blk
  exact WP.spec_mono (WP.spec_and (sched.next_domain.sch s Q R q hB hSg) (sched.next_domain.dfw W.1.blk))
    fun s' hh => W.dfK I hc0 (fun _ ho => ho) hh.1.1 hh.2

set_option maxHeartbeats 4000000 in
/-- **`set_cur_thread t`** (one node word) is a `DMD p` step. -/
theorem sched.set_cur_thread.dmd (p : U64) {s : S} (t : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) (hbd : L.mem s (scA t) ≠ 0#u64)
    (hta : L.mem s (scA t) ∈ Ac) :
    sched.set_cur_thread st s t ⦃ s' => DMD st H Cs p s s' ∧ (BK s') ∧ L.curW s' = t ∧
      L.mem s' (scA t) = L.mem s (scA t) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.set_cur_thread.sch s t Q R q hB hSg ht (fun _ => hbd) (fun _ => hta))
    (sched.set_cur_thread.spec s t)) ?_
  rintro s' ⟨⟨P, ec, -⟩, e⟩
  have f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' := by
    rw [e]
    exact K8.foot_node (q.nodes _ q.cur) q.cur (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega)
  obtain ⟨b, -, d⟩ := qstep p h h0 Y VR P f
  exact ⟨d, b, ec, P.fr.sc t ht⟩

set_option maxHeartbeats 8000000 in
/-- **`choose_thread` keeps the walk bundle**, the new current thread with an active SC (QueueSchedule's
`choose_thread.sch`; `switch_to_thread.dmd`, or the idle thread's `set_cur_thread.dmd`). -/
theorem sched.choose_thread.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    sched.choose_thread st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧
      L.mem s' (scA (L.curW s')) ≠ 0#u64 ∧ L.mem s' (scA (L.curW s')) ∈ Ac ⦄ := by
  have h := W.1.blk
  have h0 := W.1.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hS⟩ := id h
  unfold sched.choose_thread
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with LawfulStore.cur_cpu_spec as ⟨cpu, cpu_post⟩
  subst cpu_post
  unfold sched.bitmap_dom
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with l1_off_zero as ⟨i1, i1_post⟩
  subst i1_post
  step with obj.node_get.spec as ⟨i2, i2_post⟩
  split
  · have hne : L.l1W s (L.cpu s) ≠ 0#u64 := by
      rw [show L.l1W s (L.cpu s) = i2 from i2_post.symm]; simpa using ‹(i2 != 0#u64) = true›
    refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (q.nodes _ q.cur) (q.ready _ q.cur).2 hne) ?_
    rintro p ⟨hp, hpne, -⟩
    step with sched.rq_head_off.spec as ⟨off, off_post, off_post1⟩
    step with sched.q_get.spec as ⟨qq, q_post⟩
    have hq : qq = L.rqQ s (L.cpu s) p := by rw [q_post, off_post1, off_post]; rfl
    have hrel := (q.ready _ q.cur).1.rel p hp
    have hmem : qq.head ∈ Q (L.cpu s) p := by rw [hq, hrel.head]; exact headD_mem hpne _
    have htT : qq.head ∈ H.tcbs := hrel.mem _ hmem
    have hqq : (L.mem s (inqA qq.head) &&& sched.Q_QUEUED) ≠ 0#u64 := by
      obtain ⟨e1, e2⟩ := q.inQ _ q.cur p hp _ hmem
      exact (q.queued _ htT).2 (by rw [e1, e2]; exact hmem)
    have hbd : L.mem s (scA qq.head) ≠ 0#u64 := hB.q _ htT hqq
    refine WP.spec_mono (WP.spec_and (sched.switch_to_thread.dmd hA 0#u64 a qq.head h h0 W.1.sym W.1.sys.vr htT hbd
      (hB.qA htT hqq)) (sched.switch_to_thread.sch hA s a qq.head Q R q hB hS htT hbd (hB.qA htT hqq))) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    try simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨⟨d, b⟩, P, ec, -⟩ := hr
    exact ⟨W.dmd0 I hc0 hks d b, by rw [ec, P.fr.sc _ htT]; exact hbd, by rw [ec, P.fr.sc _ htT]; exact hB.qA htT hqq⟩
  · unfold sched.switch_to_idle_thread
    step with sched.idle_thread.spec' as ⟨idle, idle_post⟩
    refine WP.spec_bind (set_kernel_vm_root_same (st := st) hA s a) ?_
    rintro ⟨s1, a1⟩ e
    simp only [WP.uncurry'_pair] at e
    subst s1
    have hiT : idle ∈ H.tcbs := by rw [idle_post]; exact q.idleT
    have hbd : L.mem s (scA idle) ≠ 0#u64 := by rw [idle_post]; exact hB.idle
    have hia : L.mem s (scA idle) ∈ Ac := by rw [idle_post]; exact hB.idleA q.idleT
    refine WP.spec_bind (sched.set_cur_thread.dmd 0#u64 idle h h0 W.1.sym W.1.sys.vr hiT hbd hia) ?_
    rintro s2 ⟨d, b, ec, esc⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨W.dmd0 I hc0 hks d b, by rw [ec, esc]; exact hbd, by rw [ec, esc]; exact hia⟩

/-- **`schedule_choose_new_thread` keeps the walk bundle** (`next_domain.sw`, `choose_thread.sw`). -/
theorem sched.schedule_choose_new_thread.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    sched.schedule_choose_new_thread st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧
      L.mem s' (scA (L.curW s')) ≠ 0#u64 ∧ L.mem s' (scA (L.curW s')) ∈ Ac ⦄ := by
  unfold sched.schedule_choose_new_thread
  step with sched.domain_time.spec as ⟨i⟩
  refine WP.spec_bind (Pₘ := fun s1 => SW st H Cs OS Vc ia ie Ac s0 s1) ?_ ?_
  · split
    · exact sched.next_domain.sw I hc0 W
    · exact (WP.spec_ok _).2 W
  intro s1 W1
  exact sched.choose_thread.sw hA a I hc0 hks W1

end choose

section ssc
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

set_option maxHeartbeats 16000000 in
/-- **`switch_sched_context` from a resuming state** keeps `BlkOK` and writes the two rings, the old SC's `CONSUMED`
word and the node's `REPROGRAM`, `CONSUMED`, `CUR_SC` words (QueueSchedule's `schedule.inv`, its switch part). -/
theorem sched.switch_sched_context.blkW {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} (hA : P0.ArchTotal ar)
    {s4 : S} (a2 : A) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4) (ea4 : L.actionW s4 = 0#u64) :
    sched.switch_sched_context st ar s4 a2 ⦃ s5 _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s5 ∧
      WritesIn st s4 s5 (fun b => InRing (L.mem s4 (scA (L.curW s4))) (Z (L.mem s4 (scA (L.curW s4)))) b ∨
        (InRing (L.cscW s4) (Z (L.cscW s4)) b ∨ b = core.num.U64.wrapping_add (L.cscW s4) layout.sc.CONSUMED) ∨
        b = L.nodeA s4 layout.node.REPROGRAM ∨ b = L.nodeA s4 layout.node.CONSUMED ∨
        b = L.nodeA s4 layout.node.CUR_SC) ∧
      L.mem s4 (scA (L.curW s4)) ∈ Scs ∧ L.cscW s4 ∈ Scs ⦄ := by
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := h
  have hcT := h4.curT
  have hb4 : L.mem s4 (scA (L.curW s4)) ≠ 0#u64 := hB4.resume ea4
  have hO4 := hX4.1
  have hsub4 := hS4.sub
  have hts : L.mem s4 (scA (L.curW s4)) ∈ Scs := (hX4.2.2.bound _ hcT hb4).1
  have hcs : L.cscW s4 ∈ Scs := hX4.2.2.cur
  have npn : ∀ o : U64, o.val < 4288 → ¬ Prot T Rp Scs Nt (L.nodeA s4 o) := fun o ho =>
    not_prot_node h4 hO4 hsub4 h4.cur ho
  have hcq : SCq st s4 Ω (L.cscW s4) (Z (L.cscW s4)) := by
    obtain ⟨hP, hz⟩ := hO4.sc _ hcs
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    obtain ⟨a1, a2, a3⟩ := maxA_facts hO4 hcs
    exact ⟨(hS4.all _ hcs).1, fun b hb hi => hsub4 _ ((hS4.all _ hcs).2.2 b hb hi),
      ⟨⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩, by unfold Aligned; rw [hv, hcv]; omega⟩, ⟨a2, a3⟩, a1⟩
  have htin : SCin st s4 Ω (L.mem s4 (scA (L.curW s4))) (Z (L.mem s4 (scA (L.curW s4)))) :=
    (hS4.scin hts (hB4.curA hcT ea4)).mono hsub4
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.switch_sched_context.free hA s4 a2 (zt := Z (L.mem s4 (scA (L.curW s4))))
    (zc := Z (L.cscW s4)) h4.cur (h4.nodes _ h4.cur) h4.omega hcq
    (fun hne => ⟨htin, hS4.disj _ hcT hb4 hne⟩))
    (sched.switch_sched_context.fp hA s4 a2 (zt := Z (L.mem s4 (scA (L.curW s4))))
    (zc := Z (L.cscW s4)) (B := fun b => ¬ Prot T Rp Scs Nt b) h4.cur (h4.nodes _ h4.cur) h4.omega
    hcq (fun hne => ⟨htin, hS4.disj _ hcT hb4 hne⟩)
    (npn _ (by simp [layout.node.REPROGRAM])) (npn _ (by simp [layout.node.CONSUMED]))
    (npn _ (by simp [layout.node.CUR_SC]))
    (fun _ b hb hr => not_prot_ring h4 hO4 hts hb (Or.inl hr))
    (fun b hb hr => not_prot_ring h4 hO4 hcs hb hr)))
    (sched.switch_sched_context.fp hA s4 a2 (zt := Z (L.mem s4 (scA (L.curW s4))))
      (zc := Z (L.cscW s4))
      (B := fun b => InRing (L.mem s4 (scA (L.curW s4))) (Z (L.mem s4 (scA (L.curW s4)))) b ∨
        (InRing (L.cscW s4) (Z (L.cscW s4)) b ∨ b = core.num.U64.wrapping_add (L.cscW s4) layout.sc.CONSUMED) ∨
        b = L.nodeA s4 layout.node.REPROGRAM ∨ b = L.nodeA s4 layout.node.CONSUMED ∨
        b = L.nodeA s4 layout.node.CUR_SC) h4.cur (h4.nodes _ h4.cur) h4.omega
      hcq (fun hne => ⟨htin, hS4.disj _ hcT hb4 hne⟩)
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun _ b _ hr => Or.inl hr) (fun b _ hr => Or.inr (Or.inl hr)))) ?_
  rintro ⟨s5, a3⟩ ⟨⟨w5, w5', e5, -, -⟩, w5'', e5', wfc5, wft5⟩
  simp only [WP.uncurry'_pair] at w5 w5' e5 w5'' e5' wfc5 wft5 ⊢
  have hS5 : SCsOK st T Ω Sg Scs Z Ac s5 := SCsOK.switch h4 hS4 hX4 hb4 w5'' e5' wfc5 wft5
  obtain ⟨h5, hB5⟩ := free_step h4 hB4 w5
  have hΩ4 : ∀ n ∈ Nt, OutsideObjs st T Cs s4 (ntfnBtA n) := fun n hn => h4.omega _ (hsub4 _ (hO4.ntB n hn).2)
  have hX5 : XInv st T Cs Ω Sg Rp Scs Nt Z s5 := hX4.writes h4.tcbs w5' (fun b hb => hb) (by
    unfold LawfulStore.cscW; rw [cscW_eq w5.1 w5.2.1, e5]; exact hts)
    (hX4.tn_writes h4 w5'' (fun b hb hh => by
      rcases hh with hh | (hh | hh) | hh | hh | hh
      · exact notTmW_ring h4 hO4 hsub4 hts hb (Or.inl hh)
      · exact notTmW_ring h4 hO4 hsub4 hcs hb (Or.inl hh)
      · exact notTmW_ring h4 hO4 hsub4 hcs hb (Or.inr hh)
      · subst hh; exact notTmW_node h4.tcbs h4.nodes hΩ4 h4.cur (by simp [layout.node.REPROGRAM])
          (by simp [layout.node.REPROGRAM])
      · subst hh; exact notTmW_node h4.tcbs h4.nodes hΩ4 h4.cur (by simp [layout.node.CONSUMED])
          (by simp [layout.node.CONSUMED])
      · subst hh; exact notTmW_node h4.tcbs h4.nodes hΩ4 h4.cur (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC]))) (free_keys h4 w5).2.2.1

  exact ⟨⟨⟨Q4, R4, h5⟩, hB5, hX5, hS5, hS5.sg⟩, w5'', hts, hcs⟩

set_option maxHeartbeats 8000000 in
/-- **`switch_sched_context` keeps the walk bundle**: its words are node words and SC words off the liveness words
(S1aCNScW's `DMD.ofNSc`). -/
theorem sched.switch_sched_context.sw (hA : P0.ArchTotal ar) {s0 s4 : S} (a2 : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s4) (ea4 : L.actionW s4 = 0#u64) :
    sched.switch_sched_context st ar s4 a2 ⦃ s5 _ => SW st H Cs OS Vc ia ie Ac s0 s5 ⦄ := by
  have h4 := W.1.blk
  have h0 := W.1.sys.ly.h0
  have hO := h4.2.2.1.1
  have q := h4.1.choose_spec.choose_spec
  refine WP.spec_mono (sched.switch_sched_context.blkW hA a2 h4 ea4) fun r hr => ?_
  obtain ⟨s5, a3⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨b5, w, hts, hcs⟩ := hr
  obtain ⟨hPt, hzt⟩ := hO.sc _ hts
  obtain ⟨hPc, hzc⟩ := hO.sc _ hcs
  refine W.dmd0 I hc0 hks (DMD.ofNSc h4 h0 W.1.sym W.1.sys.vr (w.mono fun b hb => ?_)) b5
  rcases hb with hr | (hr | e) | e | e | e
  · have hv80 := hr.1
    exact NScW.ofSC hts hPt hzt hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
  · have hv80 := hr.1
    exact NScW.ofSC hcs hPc hzc hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
  · rw [e]
    exact NScW.ofSCo hcs hPc hzc (by simp [layout.sc.CONSUMED])
      ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
        by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
  · unfold LawfulStore.nodeA at e
    exact Or.inl ⟨L.cpu s4, q.cur, layout.node.REPROGRAM, by simp [layout.node.REPROGRAM],
      by simp [layout.node.REPROGRAM], by simp [layout.node.REPROGRAM], fun _ => by simp [layout.node.REPROGRAM], e⟩
  · unfold LawfulStore.nodeA at e
    exact Or.inl ⟨L.cpu s4, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED],
      by simp [layout.node.CONSUMED], by simp [layout.node.CONSUMED], fun _ => by simp [layout.node.CONSUMED], e⟩
  · unfold LawfulStore.nodeA at e
    exact Or.inl ⟨L.cpu s4, q.cur, layout.node.CUR_SC, by simp [layout.node.CUR_SC],
      by simp [layout.node.CUR_SC], by simp [layout.node.CUR_SC], fun _ => by simp [layout.node.CUR_SC], e⟩

/-- A queue step (`Post`, a `K8` footprint) keeps the walk bundle (S1aCYieldTo's `qstep`). -/
theorem SW.q {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (P : Post st H.tcbs Cs H.omega H H.frame Ac s s') (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s') :
    SW st H Cs OS Vc ia ie Ac s0 s' :=
  have Z := qstep 0#u64 W.1.blk W.1.sys.ly.h0 W.1.sym W.1.sys.vr P f
  W.dmd0 I hc0 hks Z.2.2 Z.1

end ssc

section sched
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq : Set U64}

set_option maxHeartbeats 8000000 in
/-- **The candidate's requeue and a new choice keep the walk bundle** (QueueSchedule's `cand_choose`). -/
theorem cand_choose.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A) (act : obj.Tcb)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : SW st H Cs OS Vc ia ie Ac s0 s) (hact : L.actionW s = act) (hT : act ∈ H.tcbs) (app : Bool) :
    (do
      let s5 ← if app then sched.append st s act else sched.enqueue st s act
      let s6 ← sched.set_action st s5 sched.ACTION_CHOOSE_NEW
      sched.schedule_choose_new_thread st ar s6 a) ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ∧
        L.mem s' (scA (L.curW s')) ≠ 0#u64 ∧ L.mem s' (scA (L.curW s')) ∈ Ac ⦄ := by
  obtain ⟨⟨Q, R, h⟩, hB, -, -, hSg⟩ := id W.1.blk
  have hok := h.actOK (hact ▸ hT)
  rw [hact] at hok
  have hr : (L.mem s (inqA act) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hc
    exact hok.2 _ (h.aff act hT) ((h.released act hT).1 hc)
  have hbd : L.mem s (scA act) ≠ 0#u64 := by have := hB.act (hact ▸ hT); rw [hact] at this; exact this
  have hba : L.mem s (scA act) ∈ Ac := by have := hB.actA (hact ▸ hT); rwa [hact] at this
  refine WP.spec_bind (Pₘ := fun s5 => SW st H Cs OS Vc ia ie Ac s0 s5) ?_ ?_
  · split
    · exact WP.spec_mono (WP.spec_and (sched.append.sch s act Q R h hB hSg hT (fun _ => hr) (fun _ => hok.1)
        (fun _ => hbd) (fun _ => hba)) (sched.append.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅)
          s act h hT)) fun s5 hh => W.q I hc0 hks hh.1.1 (K8.FootB.foot hh.2)
    · exact WP.spec_mono (WP.spec_and (sched.enqueue.sch s act Q R h hB hSg hT (fun _ => hr) (fun _ => hok.1)
        (fun _ => hbd) (fun _ => hba)) (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits)
          (Es := ∅) s act h hT)) fun s5 hh => W.q I hc0 hks hh.1.1 (K8.FootB.foot hh.2)
  intro s5 W5
  obtain ⟨⟨Q5, R5, h5⟩, hB5, -, -, hSg5⟩ := id W5.1.blk
  rw [choose_val]
  refine WP.spec_bind (WP.spec_and (sched.set_action.sch s5 1#u64 Q5 R5 h5 hB5 hSg5 (Or.inr (Or.inl rfl))
    (fun hT => absurd hT (one_notT h5)) (fun hT => absurd hT (one_notT h5)) (fun e => by simp at e)
    (fun hT => absurd hT (one_notT h5))) (K8.sched.set_action.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits)
      (Es := ∅) s5 1#u64 (h5.nodes _ h5.cur) h5.cur)) ?_
  rintro s6 ⟨⟨P6, -, -, -⟩, f6⟩
  exact sched.schedule_choose_new_thread.sw hA a I hc0 hks (W5.q I hc0 hks P6 (K8.FootB.foot f6))

set_option maxHeartbeats 16000000 in
/-- **`schedule` keeps the walk bundle** (QueueSchedule's `schedule.inv` walk with `SW`: `awaken.sw`, the action
block — `enqueue`, `cand_choose.sw`, `switch_to_thread.dmd`, `schedule_choose_new_thread.sw` —, `set_action`,
`switch_sched_context.sw`, `set_next_interrupt` and the `REPROGRAM` clear (`nodeW_step`), `send_pending`'s two node
words). Per-state fact: [J] `RunVcpuInv` (QueueFire's). -/
theorem sched.schedule.sw (hA : P0.ArchTotal ar) {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (hRV : RunVcpuInv st H.tcbs s) :
    sched.schedule st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have h0 := B.ly.h0
  unfold sched.schedule
  refine WP.spec_bind (sched.awaken.sw hA a I hc0 hks (SW.start B Y h) hRV) ?_
  rintro ⟨s1, a1⟩ W1
  simp only [WP.uncurry'_pair] at W1
  -- `check_domain_time` does nothing with one domain
  unfold sched.check_domain_time sched.is_cur_domain_expired
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have hnd : ¬ ((1#u64) > (1#u64)) := by simp
  simp only [hnd, ↓reduceIte, bind_ok, Bool.false_eq_true]
  step with sched.action.spec as ⟨act, act_post⟩
  obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := id W1.1.blk
  refine WP.spec_bind (Pₘ := fun r => SW st H Cs OS Vc ia ie Ac s r.1 ∧ L.mem r.1 (scA (L.curW r.1)) ≠ 0#u64 ∧
      L.mem r.1 (scA (L.curW r.1)) ∈ Ac) ?_ ?_
  · split
    · rename_i hnr
      step with sched.cur_thread.spec as ⟨ct, ct_post⟩
      have hctT : ct ∈ H.tcbs := by rw [ct_post]; exact h1.curT
      step with sched.is_schedulable.spec' as ⟨wr, wr_post⟩
      refine WP.spec_bind (Pₘ := fun s4 => SW st H Cs OS Vc ia ie Ac s s4 ∧ L.actionW s4 = L.actionW s1) ?_ ?_
      · split
        · exact WP.spec_mono (WP.spec_and (sched.enqueue.sch s1 ct Q1 R1 h1 hB1 hSg1 hctT
            (fun _ => (wr_post ‹_›).2.2.1) (fun _ => (wr_post ‹_›).1) (fun _ => (wr_post ‹_›).2.1)
            (fun _ => (hS1.act _ (hX1.2.2.bound _ hctT (wr_post ‹_›).2.1).1).2 (wr_post ‹_›).2.2.2))
            (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 ct h1 hctT))
            fun s4 hh => ⟨W1.q I hc0 hks hh.1.1 (K8.FootB.foot hh.2), hh.1.2.1⟩
        · exact (WP.spec_ok _).2 ⟨W1, rfl⟩
      rintro s4 ⟨W4, ea4⟩
      obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id W4.1.blk
      have hact4 : L.actionW s4 = act := ea4.trans act_post.symm
      split
      · exact sched.schedule_choose_new_thread.sw hA a1 I hc0 hks W4
      rename_i hnc
      have hT : act ∈ H.tcbs := by
        rcases h4.action with e | e | e
        · exfalso; rw [hact4] at e; rw [e, resume_val] at hnr; simp at hnr
        · exfalso; rw [hact4] at e; rw [e, choose_val] at hnc; simp at hnc
        · rw [hact4] at e; exact e
      have hbd : L.mem s4 (scA act) ≠ 0#u64 := by have := hB4.act (hact4 ▸ hT); rw [hact4] at this; exact this
      have hba : L.mem s4 (scA act) ∈ Ac := by have := hB4.actA (hact4 ▸ hT); rwa [hact4] at this
      have L1 := cand_choose.sw hA a1 act I hc0 hks W4 hact4 hT true
      have L3 := cand_choose.sw hA a1 act I hc0 hks W4 hact4 hT false
      simp only [↓reduceIte, Bool.false_eq_true] at L1 L3
      have L2 : sched.switch_to_thread st ar s4 a1 act ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s s' ∧
          L.mem s' (scA (L.curW s')) ≠ 0#u64 ∧ L.mem s' (scA (L.curW s')) ∈ Ac ⦄ :=
        WP.spec_mono (WP.spec_and (sched.switch_to_thread.dmd hA 0#u64 a1 act W4.1.blk h0 W4.1.sym W4.1.sys.vr hT hbd
          hba) (sched.switch_to_thread.sch hA s4 a1 act Q4 R4 h4 hB4 hSg4 hT hbd hba)) fun r hr => by
          obtain ⟨s', a'⟩ := r
          try simp only [WP.uncurry'_pair] at hr ⊢
          obtain ⟨⟨d, b⟩, P, ec, -⟩ := hr
          exact ⟨W4.dmd0 I hc0 hks d b, by rw [ec, P.fr.sc act hT]; exact hbd, by rw [ec, P.fr.sc act hT]; exact hba⟩
      step with sched.cur_thread.spec as ⟨ct1, _⟩
      step with sched.idle_thread.spec' as ⟨t, _⟩
      step with tcb_eq.spec as ⟨b⟩
      refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun fastfail _ => ?_
      · split
        · simp
        · step with obj.Tcb.prio.spec as ⟨i, _⟩
          step with obj.Tcb.prio.spec as ⟨i1, _⟩
          split <;> simp
      split
      · step with sched.cur_domain.spec' as ⟨i⟩
        step with obj.Tcb.prio.spec as ⟨i1, _⟩
        step with sched.is_highest_prio.ok s4 Q4 R4 h4 as ⟨b1⟩
        split
        · split
          · step with obj.Tcb.prio.spec as ⟨i2, _⟩
            split
            · exact L1
            · exact L2
          · exact L2
        · exact L3
      · split
        · step with obj.Tcb.prio.spec as ⟨i, _⟩
          step with obj.Tcb.prio.spec as ⟨i1, _⟩
          split
          · exact L1
          · exact L2
        · exact L2
    · rename_i hr0
      have e0 : L.actionW s1 = 0#u64 := by
        rw [← act_post]; rw [resume_val] at hr0
        apply UScalar.eq_of_val_eq; simpa using hr0
      exact (WP.spec_ok _).2 ⟨W1, hB1.resume e0, hB1.curA h1.curT e0⟩
  rintro ⟨s3, a2⟩ ⟨W3, hcb, hcbA⟩
  try simp only [WP.uncurry'_pair]
  rw [resume_val]
  obtain ⟨⟨Q3, R3, h3⟩, hB3, -, -, hSg3⟩ := id W3.1.blk
  refine WP.spec_bind (WP.spec_and (sched.set_action.sch s3 0#u64 Q3 R3 h3 hB3 hSg3 (Or.inl rfl)
    (fun hT => absurd hT (notT_small h3.tcbs (by simp))) (fun hT => absurd hT (notT_small h3.tcbs (by simp)))
    (fun _ => ⟨hcb, hcbA⟩) (fun hT => absurd hT (notT_small h3.tcbs (by simp))))
    (K8.sched.set_action.kwB8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 0#u64
      (h3.nodes _ h3.cur) h3.cur)) ?_
  rintro s4 ⟨⟨P4, ea4, -, -⟩, f4⟩
  have W4 := W3.q I hc0 hks P4 (K8.FootB.foot f4)
  refine WP.spec_bind (sched.switch_sched_context.sw hA a2 I hc0 hks W4 ea4) ?_
  rintro ⟨s5, a3⟩ W5
  simp only [WP.uncurry'_pair] at W5 ⊢
  have b5 := W5.1.blk
  have q5 := b5.1.choose_spec.choose_spec
  step with LawfulStore.cur_cpu_spec as ⟨c, c_post⟩
  step with obj.node_get.spec as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun r => SW st H Cs OS Vc ia ie Ac s r.1) ?_ ?_
  · split
    · refine WP.spec_bind (sched.set_next_interrupt.fp hA s5 a3
        (B := (· = L.nodeAt s5 (L.cpu s5) layout.node.ARMED)) (q5.nodes _ q5.cur) rfl) ?_
      rintro ⟨s7, a5⟩ w7
      simp only [WP.uncurry'_pair] at w7 ⊢
      have av : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
      obtain ⟨d7, b7⟩ := nodeW_step 0#u64 b5 h0 W5.1.sym W5.1.sys.vr (by rw [av]; unfold LowFree; omega)
        (by rw [av]; omega) (by rw [av]; omega) w7
      have W7 := W5.dmd0 I hc0 hks d7 b7
      step with obj.node_set.spec as ⟨s8, s8_post⟩
      try simp only [WP.spec_ok]
      have q7 := b7.1.choose_spec.choose_spec
      have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
      have w8 : WritesIn st s7 s8 (· = L.nodeAt s7 (L.cpu s7) layout.node.REPROGRAM) := by
        rw [s8_post, c_post, ← w7.2.1]
        exact writesIn_wr (nodeAt_aligned (q7.nodes _ q7.cur) (by rw [rp]; omega) (by rw [rp]))
      obtain ⟨d8, b8⟩ := nodeW_step 0#u64 b7 h0 W7.1.sym W7.1.sys.vr (by rw [rp]; unfold LowFree; omega)
        (by rw [rp]; omega) (by rw [rp]; omega) w8
      exact W7.dmd0 I hc0 hks d8 b8
    · exact (WP.spec_ok _).2 W5
  rintro ⟨s6, a4⟩ W6
  try simp only [WP.uncurry'_pair] at W6 ⊢
  have b6 := W6.1.blk
  have q6 := b6.1.choose_spec.choose_spec
  refine WP.spec_mono (smp.send_pending.two hA s6 a4 (q6.nodes _ q6.cur)) fun r w' => ?_
  obtain ⟨s', a'⟩ := r
  try simp only [WP.uncurry'_pair] at w' ⊢
  rcases w' with e | ⟨s7, w1, w2⟩
  · subst e; exact W6
  have pv : layout.node.IPI_PENDING.val = 120 := by simp [layout.node.IPI_PENDING]
  have hv : layout.node.IPI_PENDING_HI.val = 128 := by simp [layout.node.IPI_PENDING_HI]
  obtain ⟨d1, b1⟩ := nodeW_step 0#u64 b6 h0 W6.1.sym W6.1.sys.vr (by rw [pv]; unfold LowFree; omega)
    (by rw [pv]; omega) (by rw [pv]; omega) w1
  have W7 := W6.dmd0 I hc0 hks d1 b1
  obtain ⟨d2, b2⟩ := nodeW_step 0#u64 b1 h0 W7.1.sym W7.1.sys.vr (by rw [hv]; unfold LowFree; omega)
    (by rw [hv]; omega) (by rw [hv]; omega) w2
  exact W7.dmd0 I hc0 hks d2 b2

/-- **`schedule` keeps the S1a step post** (`schedule.sw`, S1aCStepD's `S1aStepR2K.ofRpW`). -/
theorem sched.schedule.s1a {K : capability.Cap → Prop} {Ty : S → Prop}
    {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} (hA : P0.ArchTotal ar) {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s)) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.schedule st ar s a ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.schedule.sw hA a I B Y h hc0 hks hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact S1aStepR2K.ofRpW W.1 W.2.1 I.del.vr I.fu I.vcc C Kc Df R sep KC

end sched

end Fl4ProofsA64.P1.W7.R.ST
