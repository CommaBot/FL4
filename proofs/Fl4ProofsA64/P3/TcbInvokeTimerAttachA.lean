/-
P3 (AArch64): timer attachment with the raw badge in the post.
The P1 descent and InsMid already give the ordered placement, owner and
deadline. This variant of timer.insert.attach retains the badge write
for the user-visible SetTimer contract.
-/
import Fl4ProofsA64.P1.TimerRBInsH

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}

theorem tcbTimerInsert_attachBadgeA (s : S) (t d bd : U64) {P : S → Prop} {Q : S → S → Prop}
    (hT : TcbPlaced T) (ht : t ∈ T)
    (hrem : timer.remove st s t ⦃ s1 => P s1 ⦄)
    (hP : ∀ s1, P s1 → NodePlaced st T s1 (L.cpu s1) ∧ ∃ t0, CoreTree st T s1 (L.cpu s1) t0 ∧ t ∉ t0.keys)
    (hfix : ∀ s1 s8 ctx, P s1 → InsMid st T s1 s8 (L.cpu s1) t d ctx →
      L.mem s8 (tbA t) = bd →
      timer.insert_fixup st s8 (L.cpu s1) t ⦃ s9 => Q s8 s9 ⦄) :
    timer.insert st s t d bd ⦃ s' => (d = 0#u64 ∧ P s') ∨
      (d ≠ 0#u64 ∧ ∃ s1 s8 ctx s9, P s1 ∧ InsMid st T s1 s8 (L.cpu s1) t d ctx ∧ L.mem s8 (tbA t) = bd ∧ Q s8 s9 ∧
        (ctx.pre = [] → s' = L.wr (L.wr s9 (L.nodeAt s9 (L.cpu s1) layout.node.TIMER_MIN) t)
          (L.nodeAt (L.wr s9 (L.nodeAt s9 (L.cpu s1) layout.node.TIMER_MIN) t) (L.cpu s1) layout.node.REPROGRAM)
            1#u64) ∧
        (ctx.pre ≠ [] → s' = s9)) ⦄ := by
  have ht0 : t ≠ 0#u64 := fun e => (hT t ht).ne0 (by rw [e]; rfl)
  unfold timer.insert
  refine WP.spec_bind hrem fun s1 h1 => ?_
  split
  · rename_i hd; exact (WP.spec_ok _).2 (Or.inl ⟨hd, h1⟩)
  rename_i hd
  obtain ⟨hN, t0, ct, htn⟩ := hP s1 h1
  refine WP.spec_bind (L.cur_cpu_spec s1) fun cpu ec => ?_
  subst ec
  refine WP.spec_bind (timer.root.val s1 (L.cpu s1)) fun cur ecur => ?_
  subst ecur
  have hh : t0.height ≤ layout.TREE_FUEL.val := by rw [layout.TREE_FUEL.val_eq]; exact ct.height_le
  refine WP.spec_bind (timer.insert_loop.desc s1 d layout.TREE_FUEL ct.rep ct.sorted hh) ?_
  rintro ⟨p, gl, fst⟩ ⟨ctx, ep, epp, edir, efst, hpre, hpost⟩
  simp only at epp edir efst
  subst ep
  subst epp
  try simp only [WP.uncurry'_pair]
  obtain ⟨-, -, mpk, mp0, -, -, -⟩ := TRB.mid_facts ct.rep ct.nodup
  have hpT : Tz T ctx.par := by
    by_cases et : ctx = .top
    · subst et; exact Tz.zero
    · exact Tz.of_mem (ct.inT _ (mpk et))
  have hcs : (L.cpu s1).val < 2 ^ 56 := by
    have := hN.fits; simp only [LawfulStore.nodeBase] at this; omega
  have F1 : ∀ K : U64, 3528 ≤ K.val → K.val < 3576 →
      InsFoot st s1 (L.cpu s1) t ctx.par (core.num.U64.wrapping_add t K) := fun K a b => Or.inl ⟨K, a, b, rfl⟩
  have r0 := RW.init hN (InsFoot st s1 (L.cpu s1) t ctx.par)
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun r : S × U64 => RW st T s1 r.1 (L.cpu s1) (TRB.holeSet ctx t (lk st s1))
      (TRB.holeR ctx t (L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.TIMER_ROOT)))
      (InsFoot st s1 (L.cpu s1) t ctx.par) ∧ r.2 = t) ?_ ?_
  · cases ctx with
    | top =>
      split
      · unfold timer.set_root
        refine WP.spec_bind (obj.node_set.spec s1 _ _ t) fun s3 e => ?_
        subst e
        exact (WP.spec_ok _).2 ⟨r0.wr_root hT (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
      · rename_i hb; exact absurd (by rw [eb]; exact decide_eq_true rfl) hb
    | lc cp k r up =>
      have hk0 : k ≠ 0#u64 := mp0 (by intro e; cases e)
      have hkT : k ∈ T := ct.inT _ (mpk (by intro e; cases e))
      have edir' : gl = true := edir
      split
      · rename_i hb; rw [eb] at hb; exact absurd (of_decide_eq_true hb) hk0
      · refine WP.spec_bind (Pₘ := fun s2 => s2 = L.wr s1 (tlA k) t) ?_ fun s2 e => ?_
        · first
            | exact timer.set_left.on s1 k t hT hkT
            | (split
               · exact timer.set_left.on s1 k t hT hkT
               · rename_i hg; exact absurd edir' hg)
        · subst e; exact (WP.spec_ok _).2 ⟨r0.wr_tl hT hkT (Or.inr (Or.inl rfl)), rfl⟩
    | rc cp l k up =>
      have hk0 : k ≠ 0#u64 := mp0 (by intro e; cases e)
      have hkT : k ∈ T := ct.inT _ (mpk (by intro e; cases e))
      have edir' : gl = false := edir
      split
      · rename_i hb; rw [eb] at hb; exact absurd (of_decide_eq_true hb) hk0
      · refine WP.spec_bind (Pₘ := fun s2 => s2 = L.wr s1 (trA k) t) ?_ fun s2 e => ?_
        · first
            | exact timer.set_right.on s1 k t hT hkT
            | (split
               · rename_i hg; rw [edir'] at hg; exact absurd hg (by simp)
               · exact timer.set_right.on s1 k t hT hkT)
        · subst e; exact (WP.spec_ok _).2 ⟨r0.wr_tr hT hkT (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  rintro ⟨s2, t1⟩ ⟨r2, e⟩
  simp only at r2 e
  subst e
  try simp only [WP.uncurry'_pair]
  step as ⟨i, hi1, hi2⟩
  simp only [lift, timer.RED, Aeneas.Std.bind_ok]
  refine WP.spec_bind (obj.Tcb.set_timer_height.wr s2 t1 _) fun s3 e3 => ?_
  subst e3
  have r3 := r2.wr_th (v := i ||| 1#u64) hT ht (F1 3568#u64 (by simp) (by simp))
  rw [or1_red] at r3
  refine WP.spec_bind (obj.Tcb.set_timer_deadline.wr _ t1 d) fun s4 e4 => ?_
  subst e4
  have r4 : RW st T s1 (L.wr (L.wr s2 (thA t1) (i ||| 1#u64)) (tdA t1) d) _ _ _ _ :=
    r3.wr_oth (K := 3528#u64) (v := d) hT ht (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (F1 _ (by simp) (by simp))
  refine WP.spec_bind (obj.Tcb.set_timer_badge.wr _ t1 bd) fun s5 e5 => ?_
  subst e5
  have r5 : RW st T s1 (L.wr (L.wr (L.wr s2 (thA t1) (i ||| 1#u64)) (tdA t1) d) (tbA t1) bd) _ _ _ _ :=
    r4.wr_oth (K := 3536#u64) (v := bd) hT ht (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (F1 _ (by simp) (by simp))
  refine WP.spec_bind (timer.set_parent.on _ t1 ctx.par hT ht) fun s6 e6 => ?_
  subst e6
  have r6 := r5.wr_tp (v := ctx.par) hT ht (F1 3560#u64 (by simp) (by simp))
  refine WP.spec_bind (timer.set_left.on _ t1 0#u64 hT ht) fun s7 e7 => ?_
  subst e7
  have r7 := r6.wr_tl (v := 0#u64) hT ht (F1 3544#u64 (by simp) (by simp))
  refine WP.spec_bind (timer.set_right.on _ t1 0#u64 hT ht) fun s8 e8 => ?_
  have r8 := r7.wr_tr (v := 0#u64) hT ht (F1 3552#u64 (by simp) (by simp))
  rw [← e8] at r8
  -- the deadline / height words of `t` at `s8`
  have hd8 : L.mem s8 (tdA t1) = d := by
    rw [e8]
    simp only [tdA, thA, trA, tlA, tpA, tbA]
    rw [fld_keep (K := 3552#u64) (K' := 3528#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3544#u64) (K' := 3528#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3560#u64) (K' := 3528#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3536#u64) (K' := 3528#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact L.mem_wr_same (tz_aligned hT (Tz.of_mem ht) (K := 3528#u64) (by simp) (by simp))
  have hbd8 : L.mem s8 (tbA t1) = bd := by
    rw [e8]
    simp only [trA, tlA, tpA, tbA]
    rw [fld_keep (K := 3552#u64) (K' := 3536#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3544#u64) (K' := 3536#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3560#u64) (K' := 3536#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact L.mem_wr_same (tz_aligned hT (Tz.of_mem ht) (K := 3536#u64) (by simp) (by simp))
  have hth8 : L.mem s8 (thA t1) = i ||| 1#u64 := by
    rw [e8]
    simp only [tdA, thA, trA, tlA, tpA, tbA]
    rw [fld_keep (K := 3552#u64) (K' := 3568#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3544#u64) (K' := 3568#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3560#u64) (K' := 3568#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3536#u64) (K' := 3568#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp),
      fld_keep (K := 3528#u64) (K' := 3568#u64) hT ht ht (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact L.mem_wr_same (tz_aligned hT (Tz.of_mem ht) (K := 3568#u64) (by simp) (by simp))
  have tdo : ∀ y ∈ T, y ≠ t1 → L.mem s8 (tdA y) = L.mem s1 (tdA y) := fun y hy hyt =>
    r8.wi.mem_eq (tz_aligned hT (Tz.of_mem hy) (K := 3528#u64) (by simp) (by simp))
      (insFoot_not (K' := 3528#u64) hT hN ht hpT hy (by simp) hyt (Or.inr ⟨by simp, by simp⟩))
  have kmem : ∀ z ∈ (ctx.plug (.node true .leaf t1 .leaf)).keys, z ∈ T := fun z hz =>
    (TRB.attach_mem hz).elim (fun e => e ▸ ht) (ct.inT z)
  have hrep : TRB.Rep (lk st s8) 0#u64 (L.mem s8 (L.nodeAt s8 (L.cpu s1) layout.node.TIMER_ROOT))
      (ctx.plug (.node true .leaf t1 .leaf)) := by
    rw [r8.root]
    exact (TRB.attachK_rep ct.rep ct.nodup ht0 htn).congr_on kmem r8.eq
  have nt : ∀ z ∈ (ctx.plug .leaf).keys, z ≠ t1 := fun z hz e => htn (e ▸ hz)
  have hsorted : (ctx.plug (.node true .leaf t1 .leaf)).keys.Pairwise
      (fun a b => (L.mem s8 (tdA a)).val ≤ (L.mem s8 (tdA b)).val) := by
    refine TRB.attach_sorted ?_ (fun z hz => ?_) (fun z hz => ?_)
    · exact ct.sorted.imp_of_mem fun ha hb hab => by
        rw [tdo _ (ct.inT _ ha) (nt _ ha), tdo _ (ct.inT _ hb) (nt _ hb)]; exact hab
    · have hz' := TRB.pre_mem hz
      rw [tdo _ (ct.inT _ hz') (nt _ hz'), hd8]; exact hpre z hz
    · have hz' : z ∈ (ctx.plug .leaf).keys := by rw [TRB.Ctx.plug_keys]; simp [hz, TRB.RBT.keys]
      rw [tdo _ (ct.inT _ hz') (nt _ hz'), hd8]; exact hpost z hz
  have mid : InsMid st T s1 s8 (L.cpu s1) t1 d ctx :=
    ⟨ct, htn, ht, hpre, hpost, hrep, hd8, tdo,
      by rw [hth8, or1_shr8, shl8_shr8 hcs hi1], hsorted, r8.wi, r8.np⟩
  refine WP.spec_bind (hfix s1 s8 ctx h1 mid hbd8) fun s9 h9 => ?_
  split
  · rename_i hf
    have hpre0 : ctx.pre = [] := efst.1 hf
    refine WP.spec_bind (obj.node_set.spec s9 _ _ t1) fun s10 e10 => ?_
    refine WP.spec_mono (obj.node_set.spec _ _ _ 1#u64) fun s11 e11 => ?_
    subst e10 e11
    exact Or.inr ⟨hd, s1, s8, ctx, s9, h1, mid, hbd8, h9, fun _ => rfl, fun h => absurd hpre0 h⟩
  · rename_i hf
    exact (WP.spec_ok _).2 (Or.inr ⟨hd, s1, s8, ctx, s9, h1, mid, hbd8, h9,
      fun h => absurd (efst.2 h) hf, fun _ => rfl⟩)

end
end Fl4ProofsA64.P3
