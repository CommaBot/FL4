import Fl4ProofsA64.P3.ScCfgStateA
import Fl4ProofsA64.P3.ScConsA
import Fl4ProofsA64.P1.QueueScBindV

/-! ConfigureFlags changes the concrete SC core and the abstract badge
and sporadic flag. All three writes frame the refill ring. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem cfgCoreWordA (sc : U64) : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl

private theorem cfgHeaderA {s : S} {sc : U64} {i : Prop} {x : SchedContext} {n : Nat}
    (R : ScRelWA st i s sc x n) (ha : scActive x = true)
    (k v : U64) (hk : k = 16#u64 ∨ k = 48#u64 ∨ k = 64#u64) :
    let s' := L.wr s (scWA sc k) v
    let y := { x with
      scBadge := (if k = 48#u64 then v.bv else x.scBadge)
      scSporadic := if k = 64#u64 then decide (v ≠ 0#u64) else x.scSporadic }
    ScRelWA st i s' sc y n ∧ WritesIn st s s' (ScObjA sc n) ∧
      L.mem s' (scCoreA sc) = (if k = 16#u64 then v else L.mem s (scCoreA sc)) := by
  let s' := L.wr s (scWA sc k) v
  have R1 := R.strong ha
  obtain ⟨al, h2, hf⟩ := R.bounds
  have hv : k.val = 16 ∨ k.val = 48 ∨ k.val = 64 := by rcases hk with rfl | rfl | rfl <;> simp
  have e := scWA_val (sc := sc) (K := k) (by omega)
  have h := R.hdr (K := k) (by omega) (by rcases hk with rfl | rfl | rfl <;> simp)
  have wm : WritesIn st s s' (ScObjA sc n) :=
    (writesIn_wr h.1).mono fun _ hb => hb ▸ R.in_obj h.2
  have eqs (o : U64) (ho : o.val < 96) (hal : o.val % 8 = 0) :
      L.mem s' (scWA sc o) = if k = o then v else L.mem s (scWA sc o) := by
    by_cases eq : k = o
    · subst o; rw [if_pos rfl]; exact L.mem_wr_same h.1
    · rw [if_neg eq]
      apply L.mem_wr_ne h.1 (R.hdr ho hal).1
      rw [e, scWA_val (by omega)]
      exact fun ee => eq (UScalar.eq_of_val_eq (by omega))
  have hb :
      (if k = 48#u64 then v.bv else x.scBadge) = (L.mem s' (scWA sc 48#u64)).bv := by
    rw [eqs _ (by simp) (by simp)]
    split <;> first | rfl | exact R.badge
  have hs :
      (if k = 64#u64 then decide (v ≠ 0#u64) else x.scSporadic) =
        decide (L.mem s' (scWA sc 64#u64) ≠ 0#u64) := by
    rw [eqs _ (by simp) (by simp)]
    split <;> first | rfl | exact R.sporadic
  have q := R1.cfgWords (s' := s') (fun a ha' _ h16 h48 h64 => by
    apply L.mem_wr_ne h.1 ha'
    rw [e]
    rcases hv with h' | h' | h' <;> rw [h'] <;> omega) _ _ hb hs
  have hcore : L.mem s' (scCoreA sc) = if k = 16#u64 then v else L.mem s (scCoreA sc) := by
    rw [cfgCoreWordA]
    exact eqs _ (by simp) (by simp)
  exact ⟨q.toW, wm, hcore⟩

/-- Writing the target's core changes the core map at that SC only. -/
theorem cfg_set_coreA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {u : ObjRef} (H : SchedSRB st Z m κ s σ u) {sc : U64} (hc : sc ∈ Z.C)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (hni : NotIdleScA m (scNameA m sc))
    (ho : x.scTcb = none ∨ x.scTcb = some u) (hnr : u ∉ σ.releaseQueue) (cpu : U64) :
    obj.Sc.set_cpu st sc s cpu ⦃ s' =>
      SchedSRB st Z m (Function.update κ sc cpu) s' σ u ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨y, j, hy, R⟩ := H.scr.sc sc hc
  rw [hk] at hy; cases hy
  refine WP.spec_mono (obj.Sc.set_cpu.wr s sc cpu) ?_
  rintro s' rfl
  obtain ⟨R', w, hco⟩ := cfgHeaderA R ha 16#u64 cpu (Or.inl rfl)
  have e : { x with
    scBadge := (if (16#u64 : U64) = 48#u64 then cpu.bv else x.scBadge)
    scSporadic := if (16#u64 : U64) = 64#u64 then decide (cpu ≠ 0#u64) else x.scSporadic } = x := by
    rw [if_neg (by decide), if_neg (by decide)]
    try (cases x; rfl)
  rw [e] at R'
  have H' := H.scReconfCoreA hc hk w R' rfl ho hnr (fun e => H.inv.refills _ _ _ hk ha e)
    (fun e => (H.inv.rr _ _ _ hk ha e).2 hni) cpu (by simpa only [if_true] using hco)
  rw [updKSc_selfA hk] at H'
  rw [← cfgCoreWordA] at H' w
  exact ⟨H', w⟩

theorem cfgSporadicBitA (flags : U64) :
    (flags &&& fl4_abi.consts.sc_flag.SPORADIC != 0#u64) = testBit flags.bv scSporadicFlag := by
  have h1 : (flags.bv &&& 1#64).toNat = flags.bv.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have h2 : ((flags.bv &&& 1#64) ≠ 0#64) ↔ flags.bv.toNat % 2 = 1 := by
    rw [ne_eq, BitVec.toNat_eq, h1]; simp
  have h3 : (flags &&& fl4_abi.consts.sc_flag.SPORADIC != 0#u64) = decide ((flags.bv &&& 1#64) ≠ 0#64) := by
    unfold fl4_abi.consts.sc_flag.SPORADIC
    rw [bne, decide_not]; congr 1
  rw [h3, scSporadicFlag, show testBit flags.bv 0 = flags.bv.toNat.testBit 0 from rfl, Nat.testBit_zero]
  simp only [h2]

theorem cfg_badge_flagsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (ha : scActive x = true) (badge flags : U64) :
    (do
      let s1 ← obj.Sc.set_badge st sc s badge
      if flags &&& fl4_abi.consts.sc_flag.SPORADIC != 0#u64 then obj.Sc.set_sporadic st sc s1 1#u64
      else obj.Sc.set_sporadic st sc s1 0#u64) ⦃ s' =>
      let y := { x with scBadge := badge.bv, scSporadic := testBit flags.bv scSporadicFlag }
      SchedSRA st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext y n)) ∧ WritesIn st s s' (ScObjA sc n) ⦄ := by
  obtain ⟨y, j, hy, R⟩ := H.scr.sc sc hc
  rw [hk] at hy; cases hy
  refine WP.spec_bind (obj.Sc.set_badge.wr s sc badge) ?_
  rintro s1 rfl
  have eb : core.num.U64.wrapping_add sc layout.sc.BADGE = scWA sc 48#u64 := by unfold layout.sc.BADGE scWA; rfl
  have ep : core.num.U64.wrapping_add sc layout.sc.SPORADIC = scWA sc 64#u64 := by unfold layout.sc.SPORADIC scWA; rfl
  rw [eb]
  obtain ⟨R1, w1, c1⟩ := cfgHeaderA R ha 48#u64 badge (Or.inr (Or.inl rfl))
  rw [if_pos rfl, if_neg (by decide : (48#u64 : U64) ≠ 64#u64)] at R1
  rw [if_neg (by decide : (48#u64 : U64) ≠ 16#u64)] at c1
  let y1 := { x with scBadge := badge.bv }
  have ha1 : scActive y1 = true := ha
  have step (v : U64) (hf : decide (v ≠ 0#u64) = testBit flags.bv scSporadicFlag) :
      obj.Sc.set_sporadic st sc (L.wr s (scWA sc 48#u64) badge) v ⦃ s' =>
        SchedSRA st Z m κ s' (updKSc σ (scNameA m sc)
          (.schedContext { x with scBadge := badge.bv, scSporadic := testBit flags.bv scSporadicFlag } n)) ∧
        WritesIn st s s' (ScObjA sc n) ⦄ := by
    refine WP.spec_mono (obj.Sc.set_sporadic.wr _ _ _) ?_
    rintro s' rfl
    obtain ⟨R2, w2, c2⟩ := cfgHeaderA (x := y1) R1 ha1 64#u64 v (Or.inr (Or.inr rfl))
    rw [if_neg (by decide : (64#u64 : U64) ≠ 48#u64), if_pos rfl, hf] at R2
    rw [if_neg (by decide : (64#u64 : U64) ≠ 16#u64)] at c2
    rw [ep]
    exact ⟨H.scObjA hc hk (w1.trans1 w2) R2 rfl rfl rfl rfl (c2.trans c1), w1.trans1 w2⟩
  rw [cfgSporadicBitA]
  cases h : testBit flags.bv scSporadicFlag
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [h] using step 0#u64 (by rw [h]; rfl)
  · simp only [↓reduceIte]
    simpa only [h] using step 1#u64 (by rw [h]; rfl)

end

end Fl4ProofsA64.P3.Sched
