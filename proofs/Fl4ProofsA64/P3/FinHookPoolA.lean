/-
P3 (AArch64, delete hooks W2, Architect ruling E2′ / Option P): **the AsidPool finaliser hook** `finHookPoolA :
FinHookKA .asidPool` with the window invariant `Wx` of the ruling.

`W` is the loop record as for the other kinds. `Wx` is `W` with J7's R2 part relaxed to `True` (`J7R2tA`): after
`delete_asid_pool` the slot still holds its AsidPool cap but the pool's ASID-table entry is gone, so A64 P1's
`S1aPoolCaps.cap` (inside R2 over all `OS`) fails. The slot-pinned fact lives in `Rd`: **`DelRdXA`** is `DelRdA` and
J7 with R2 over the slots other than the slot (`J7R2xA`, A64 P1's `S1aDelPn`), proved by `S1aR2.poolClearedA`
(the pool is final) or `S1aFin.pool` (not final: another cap holds the pool).

Named premises as `P3/FinHookRootA`'s plus the decode-site hypothesis `hYAs` (the windows' words are off the ASID
table). New module.
-/
import Fl4ProofsA64.P3.DelRdXA
import Fl4ProofsA64.P3.DelPoolRecA
import Fl4ProofsA64.P3.FinHookRootKA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat}

set_option maxHeartbeats 1000000 in
/-- **The AsidPool finaliser hook** (module docstring). -/
theorem finHookPoolA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    {Clock : A → Fl4SpecA64.MachineState → Prop} (Da : DelArchA st ar AR Clock) (s0 : S) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s0) (peAF y j))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .asidPool ar Z.th OS fl4FinaliseCap
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  have hrel : CapRelA c ac := by
    obtain ⟨c', h1, h2⟩ := D.rel.getCap_oneA hsl
    rw [hg] at h1
    have e : c' = ac := by
      have e0 : ({(ac, σ)} : Set (Cap × State Unit)) = {(c', σ)} := h1
      have h3 : (c', σ) ∈ ({(ac, σ)} : Set (Cap × State Unit)) := by rw [e0]; exact rfl
      exact (Prod.mk.inj h3).1
    rw [capAtA_eq, hc, e] at h2
    exact h2
  obtain ⟨ptr, base, rfl⟩ : ∃ ptr base, c = .AsidPool ptr base := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl⟩
  have hfin := hf trivial
  have hwf := hrel.1
  simp only [CapWfA] at hwf
  obtain ⟨h16, hb0⟩ := hwf
  have eac : ac = absCapA (.AsidPool ptr base) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := hW
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have hT' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s) := by rw [kb]; exact hT
  have hY' : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j) := by rw [kb]; exact hYAs
  have rdOther : ∀ (s' : S) (a' : A) (σ' : State Unit),
      capA st s' (cslotAddrA sl) = .AsidPool ptr base →
      (∀ p b', capA st s' (cslotAddrA sl) = .AsidPool p b' →
        isFinalCap' (absCapA (capA st s' (cslotAddrA sl))) σ' → ∀ i, σ'.archState.armAsidTable i ≠ some (specPtr p)) →
      DelRdA st Rv s' a' σ' G (cslotAddrA sl) := fun s' a' σ' e hp =>
    ⟨fun r g h => absurd h (by rw [e]; simp), hp, fun v h => absurd h (by rw [e]; simp)⟩
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, Pp2, Tb2, Hr, Te, Kt, Lv2, Re, bits, R2, sep, KLv, ktK, hik⟩ := J.j7
  obtain ⟨i0, hi0, hbi0, hptr0, word0⟩ := R2.poolCaps.cap (cslotAddrA sl) hOSx ptr base hc
  have hiand0 : i0 &&& 127#u64 = i0 :=
    UScalar.eq_of_val_eq (by rw [and_maskA i0 7 _ rfl]; exact Nat.mod_eq_of_lt hi0)
  have hAt : ∀ i : U64, i &&& 127#u64 = i → wa (L.ksb s) (AtOff i) = atAF (L.ksb s) i := fun i hi => by
    unfold AtOff atAF; rw [hi]
  have hin : ∀ i : U64, i.val < 128 → base.val = i.val * 512 → L.mem s (atAF (L.ksb s) i) = ptr := by
    intro i hi hbi
    have e : i = i0 := UScalar.eq_of_val_eq (by omega)
    subst e
    rw [← hAt i hiand0]
    exact word0
  have hfinal : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.AsidPool ptr base) = ok f := by
    obtain ⟨b, hb, hbf⟩ := (finalHypA (st := st) Z.th OS G.chains s σ sl (.AsidPool ptr base) D.toFinStA hsl hc
      trivial).1
    have e : b = f := by
      rw [eac] at hfin
      exact Bool.eq_iff_iff.2 (hbf.trans hfin.symm)
    rw [hb, e]
  have mdb : MdbS st OS s := ⟨G.chains, D.lk, D.rng, D.kind, D.nl, D.cls⟩
  have R2a := S1aR2.activePools R2
  have hHr := R2a.highRoots
  have high : HvRt st OS s ⊆ Hr := fun q hq => by rw [hHr]; exact hq
  have M : S1aDelM st H OS Pt (PoolSet st Pp2 s) Tb2 Te Kt Lv2 Re bits hPl.ipa s := R2a.toDelM
  rw [fin_cap_eq_obj (by simp)]
  cases f
  · -- not final: nothing happens, another cap holds the pool
    have e : objects.finalise_cap_object st ar s a (.AsidPool ptr base) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    have P1 := S1aFin.pool hA J.ent.os vr J.ent.heap R2.place high M mdb hOSx hc hfinal a
    rw [fin_cap_eq_obj (by simp), e, WP.spec_ok] at P1
    obtain ⟨-, hdel⟩ := P1
    have hnoop : ((Cap.nullCap, Cap.nullCap), σ) ∈ (fl4FinaliseCap (Z := Unit) ac false σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact rfl
    rw [e, WP.spec_ok]
    refine ⟨rfl, trivial, trivial, σ, G, ⟨false, hfin, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_, ?_,
      fun _ _ _ h => by cases h⟩
    · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, 
        J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩⟩
    · refine fun _ => ⟨⟨rdOther _ _ _ hc fun p b' h hfin' => ?_, rdThA_of_ne fun t h => by rw [hc] at h; cases h⟩, m, Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks,
        fu, ual, vcu, PoolSet st Pp2 s, Tb2, Te, Kt, Lv2, Re, bits, hdel, sep, KLv, ktK, hik.kt, fun y hy => hik.hdr y hy.1⟩
      rw [hc, ← eac] at hfin'
      exact absurd (hfin.2 hfin') (by decide)
  · -- final
    unfold objects.finalise_cap_object
    simp only [↓reduceIte]
    refine WP.spec_bind (delete_asid_pool_recA hA hPl K Da J D hPA hZT hT' hY' h16 hb0 hptr0 hin) ?_
    rintro ⟨s1, a1⟩ ⟨σ', hw', hmem, D', caps, Jx, hPA', hZT', hk1, hc1, J7f, K6, i, hi, hbi, e, htab⟩
    dsimp only at hmem D' caps Jx hPA' hZT' hk1 hc1 J7f K6 e htab ⊢
    have X' : Std6GA st Ag Z H OS Bf s1 σ' := (K6 D.sub (X.ghostA G Q R hw)).unghostA
    refine (WP.spec_ok _).2 ?_
    have hc' : capA st s1 (cslotAddrA sl) = .AsidPool ptr base := (caps _ hOSx).trans hc
    have hmem' : ((Cap.nullCap, Cap.nullCap), σ') ∈ (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
      rw [eac]
      simp only [absCapA]
      rw [fl4FinaliseCap_plainA (by intro h; exact h)]
      exact mem_bindA.2 ⟨((), σ'), hmem, rfl⟩
    have hW' : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)) s1 a1 σ' G :=
      ⟨⟨hk1.trans hcore.1, hc1.trans hcore.2⟩, ⟨Q, R, hw', Ac, Bf, stack, Jx, X'⟩, hPA', hZT', bufHold_sameA st hBH caps, ctOff_sameA st hCT hk1 caps, hFx.keepA st D.sub caps⟩
    have hi0eq : i = i0 := UScalar.eq_of_val_eq (by omega)
    subst hi0eq
    refine ⟨rfl, trivial, trivial, σ', G, ⟨true, hfin, hmem'⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
      ⟨fun h => absurd (Or.inl rfl) h, fun _ => hW'⟩, fun _ => ⟨?_, m, ?_⟩, fun _ _ _ h => by cases h⟩
    · refine ⟨rdOther _ _ _ hc' fun p b' h hfin' => ?_, rdThA_of_ne fun t h => by rw [hc'] at h; cases h⟩
      rw [hc'] at h
      injection h with hp hb
      subst hp
      intro j hj
      rw [htab] at hj
      by_cases ej : j = BitVec.ofNat 7 i.val
      · subst ej; simp at hj
      · rw [Function.update_of_ne ej] at hj
        have tab0 := J.j.1.vs.table i hi
        rw [hin i hi hbi] at tab0
        rw [optPtrA_ne hptr0] at tab0
        exact ej (J.tabInj _ _ _ hj tab0)
    · refine J7f (J7R2xA st ar hPl.ipa (cslotAddrA sl)) fun Pt' Ub' vr' link' Rpre => ?_
      obtain ⟨Pp3, Tb3, Hr3, Te3, Kt3, Lv3, Re3, bits3, R3, sep3, KLv3, ktK3, hik3⟩ := Rpre
      have vz3 : VsZ st (L.ksb s) Pt' s s1 := by
        rw [e]; exact VsZ.wr0 vr'.al (vr'.al _ (vsW_asidA hi))
      have hik3' : S1aHiK st (OS \ {cslotAddrA sl}) Kt3 KLv3 s1 :=
        S1aHiK.keep hik3 ⟨EdgeKeepOn.ofVsZ R3 vz3, fun y hy R m a c => ⟨y, hy.1, m, a, by rwa [caps y hy.1] at c⟩⟩
      have R3a := S1aR2.activePools R3
      have hHr3 := R3a.highRoots
      have high3 : HvRt st OS s ⊆ Hr3 := fun q hq => by rw [hHr3]; exact hq
      have M3 : S1aDelM st H OS Pt' (PoolSet st Pp3 s) Tb3 Te3 Kt3 Lv3 Re3 bits3 hPl.ipa s := R3a.toDelM
      have fin' : cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.AsidPool ptr base) = ok true := hfinal
      have done := S1aR2.poolClearedA J.ent.os vr' J.ent.heap R3.place high3 M3 mdb hOSx hc fin'
        (i := i) hi hbi hptr0 (by rw [hAt i hiand0]; exact hin i hi hbi)
      refine ⟨PoolSet st Pp3 s, Tb3, Te3, Kt3, Lv3, Re3, bits3, ?_, (fun k hk y hy p b' ii d cap => ?_), KLv3, ktK3, hik3'⟩
      · rw [e]
        rw [hAt i hiand0] at done
        exact done
      · exact sep3 k hk y hy p b' ii d (by rw [← caps y hy]; exact cap)

end

end

end Fl4ProofsA64.P3
