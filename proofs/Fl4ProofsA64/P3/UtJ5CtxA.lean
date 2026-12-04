/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`MdbInvA` after a fresh child that may be of a badged
kind.** A64 P1's `FreshChildCtxA` asks `hc_nb : isBadgedA c = false`, which a new endpoint or notification cap does
not satisfy, so it cannot serve Retype for those types. `UtFreshCtxA` is that context with `hc_nb` weakened to
`hc_bdg` (a badged-kind new cap names another region than its successor); the proof of `inv` is P1's
(`P1/MdbInvInsA`) except in the `badges` case at the new slot. No P1 statement changed.

No named premise.
-/
import Fl4ProofsA64.P1.MdbInvInsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

noncomputable section

/-- Inserting a child `dest` right after a revocable, non-badged `src` (`MakePool`, `DeriveSubframe`,
`insert_new_cap`), where `src` may have its `Untyped` free index updated (`c1` same `shapeA` as `src`). -/
structure UtFreshCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
    (G : List (List U64)) (par : U64 → Option U64) (s s' : S) (src dest : U64)
    (c c1 : capability.Cap) (rv fb : Bool) : Prop where
  hM : MdbLk st OS G s
  hOk : Mdb.MdbOK par G
  hI : MdbInvA st G par s
  hsrc : src ∈ G.flatten
  hdest : dest ∉ G.flatten
  hsrc_rev : revA st s src = true
  hsrc_nb : isBadgedA (capA st s src) = false
  hsh1 : shapeA c1 = shapeA (capA st s src)
  hbd1 : badgeA c1 = badgeA (capA st s src)
  /-- (weaker than P1's `hc_nb`) a badged-kind new cap names another region than its successor. -/
  hc_bdg : isBadgedA c = true → NxA st s src ≠ 0#u64 → sraA c (capA st s (NxA st s src)) = false
  hc_ut : isUtA c = true → rv = true
  hc_self : isZbA c = false → sraA c c = true
  hc_in_src : sraA (capA st s src) c = true
  hsr_left : ∀ a ∈ G.flatten, sraA (capA st s a) c = srMA st s a src
  hanc_nb : ∀ a ∈ G.flatten, Mdb.Desc par src a → isBadgedA (capA st s a) = false
  hdest_after : NxA st s src ≠ 0#u64 → isPFA rv c (capA st s (NxA st s src)) (fbA st s (NxA st s src)) = false
  hdest_ca : ∀ ch ∈ G, ∀ A B, ch = A ++ src :: B → Mdb.CA (srFA st s') dest B
  hnext : ∀ a, (a = dest ∨ a ∈ G.flatten) → NxA st s' a =
    if a = dest then NxA st s src else if a = src then dest else NxA st s a
  hcap : ∀ a, (a = dest ∨ a ∈ G.flatten) → capA st s' a =
    if a = dest then c else if a = src then c1 else capA st s a
  hrev : ∀ a, (a = dest ∨ a ∈ G.flatten) → revA st s' a =
    if a = dest then rv else revA st s a
  hfb : ∀ a, (a = dest ∨ a ∈ G.flatten) → fbA st s' a =
    if a = dest then fb else fbA st s a

namespace UtFreshCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {src dest : U64}
  {c c1 : capability.Cap} {rv fb : Bool} (h : UtFreshCtxA st OS G par s s' src dest c c1 rv fb)
include h

theorem dne {z : U64} (hz : z ∈ G.flatten) : z ≠ dest := fun e => h.hdest (e ▸ hz)
theorem sd : src ≠ dest := h.dne h.hsrc
theorem cz {z : U64} (hz : z ∈ G.flatten) :
    shapeA (capA st s' z) = shapeA (capA st s z) ∧ badgeA (capA st s' z) = badgeA (capA st s z) := by
  rw [h.hcap z (Or.inr hz), ite_eq_right (h.dne hz)]
  by_cases hzs : z = src
  · subst hzs; simp [h.hsh1, h.hbd1]
  · simp [hzs]
theorem rz {z : U64} (hz : z ∈ G.flatten) : revA st s' z = revA st s z := by
  rw [h.hrev z (Or.inr hz), ite_eq_right (h.dne hz)]
theorem fz {z : U64} (hz : z ∈ G.flatten) : fbA st s' z = fbA st s z := by
  rw [h.hfb z (Or.inr hz), ite_eq_right (h.dne hz)]
theorem nz {z : U64} (hz : z ∈ G.flatten) (hzs : z ≠ src) : NxA st s' z = NxA st s z := by
  rw [h.hnext z (Or.inr hz), ite_eq_right (h.dne hz), ite_eq_right hzs]
theorem ns : NxA st s' src = dest := by rw [h.hnext src (Or.inr h.hsrc), ite_eq_right h.sd, ite_eq_left rfl]
theorem nd : NxA st s' dest = NxA st s src := by rw [h.hnext dest (Or.inl rfl), ite_eq_left rfl]
theorem cd : capA st s' dest = c := by rw [h.hcap dest (Or.inl rfl), ite_eq_left rfl]
theorem cs : capA st s' src = c1 := by rw [h.hcap src (Or.inr h.hsrc), ite_eq_right h.sd, ite_eq_left rfl]
theorem rd : revA st s' dest = rv := by rw [h.hrev dest (Or.inl rfl), ite_eq_left rfl]
theorem fd : fbA st s' dest = fb := by rw [h.hfb dest (Or.inl rfl), ite_eq_left rfl]

theorem pm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : isPMA st s' x y = isPMA st s x y := by
  unfold isPMA; rw [h.rz hx, h.fz hy]
  exact isPFA_congr (h.cz hx).1 (h.cz hx).2 (h.cz hy).1 (h.cz hy).2
theorem sm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srMA st s' x y = srMA st s x y := by
  unfold srMA; exact sraA_congr (h.cz hx).1 (h.cz hy).1
theorem sf {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srFA st s' x y = srFA st s x y :=
  srFA_congr (h.sm hx hy) (isFrA_of_shape (h.cz hx).1) (h.rz hx)

theorem sr_left {a : U64} (ha : a ∈ G.flatten) : srMA st s' a dest = srMA st s a src := by
  unfold srMA; rw [h.cd, sraA_congr (h.cz ha).1 rfl]; exact h.hsr_left a ha

theorem pd (z : U64) : par z ≠ some dest := fun e => h.hdest (h.hOk.par_mem z dest e).2
theorem dn : par dest = none := by
  cases e : par dest with
  | none => rfl
  | some p => exact absurd (h.hOk.par_mem dest p e).1 h.hdest

theorem desc (y x : U64) : Mdb.Desc (insParA par src dest true) y x ↔
    Mdb.Desc par y x ∨ (y = dest ∧ (x = src ∨ Mdb.Desc par src x)) := by
  have hnp : (if true then some src else par src) ≠ some dest := by simp [h.sd]
  unfold insParA
  rw [Mdb.desc_update_iff h.pd h.dn hnp, np_desc_iffA]
  simp

theorem dest_no_desc (x : U64) : ¬ Mdb.Desc par dest x := fun e => h.hdest (desc_memA h.hOk e).1
theorem memI (z : U64) : z ∈ (insG src dest G).flatten ↔ z = dest ∨ z ∈ G.flatten := mem_insG_flat h.hsrc

/-- **`MdbInvA` after inserting a fresh child**, badged kinds included. -/
theorem inv : MdbInvA st (insG src dest G) (insParA par src dest true) s' := by
  refine ⟨fun z p hz => ?_, fun x y hd => ?_, fun y hy hn x hx hnd => ?_, fun ch' hch' => ?_,
    fun y hy hn hbg hsr hbne hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · unfold insParA at hz
    by_cases hzd : z = dest
    · subst hzd; rw [Function.update_self] at hz
      have hp : p = src := by simpa using hz.symm
      rw [hp, h.rz h.hsrc]; exact h.hsrc_rev
    · rw [Function.update_of_ne hzd] at hz
      rw [h.rz (h.hOk.par_mem _ _ hz).2]; exact h.hI.orig _ _ hz
  · rcases (h.desc y x).1 hd with hd | ⟨hyd, hxs | hd⟩
    · obtain ⟨h1, h2⟩ := desc_memA h.hOk hd
      rw [h.pm h2 h1]; exact h.hI.desc x y hd
    · rw [hyd, hxs]
      unfold isPMA isPFA
      rw [h.rz h.hsrc, h.hsrc_rev, h.cs, h.cd, sraA_congr h.hsh1 rfl, h.hc_in_src,
        isBadgedA_of_shape h.hsh1, h.hsrc_nb]
      rfl
    · rw [hyd]
      have hx := (desc_memA h.hOk hd).2
      have h0 := h.hI.desc x src hd
      unfold isPMA isPFA at h0 ⊢
      simp only [Bool.and_eq_true] at h0
      rw [h.rz hx, h0.1.1, isBadgedA_of_shape (h.cz hx).1, h.hanc_nb x hx hd]
      have hsr := h.sr_left hx
      unfold srMA at hsr; rw [hsr, h0.1.2]; rfl
  · rcases (h.memI y).1 hy with hyd | hy
    · rw [hyd] at hn hnd hx ⊢
      rw [h.nd] at hn hnd ⊢
      have hN := h.hM.next_memA h.hsrc hn
      rcases hx with hxd | hx
      · rw [hxd]; unfold isPMA
        rw [h.rd, h.cd, h.fz hN, isPFA_congr rfl rfl (h.cz hN).1 (h.cz hN).2]
        exact h.hdest_after hn
      · have hx' : x = src ∨ Mdb.Desc par src x := by
          rcases (h.desc dest x).1 hx with e | ⟨-, e⟩
          · exact absurd e (h.dest_no_desc x)
          · exact e
        have hnd' : ¬ Mdb.Desc par (NxA st s src) x := fun e => hnd ((h.desc _ x).2 (Or.inl e))
        have hxm : x ∈ G.flatten := by rcases hx' with rfl | e; exact h.hsrc; exact (desc_memA h.hOk e).2
        rw [h.pm hxm hN]; exact h.hI.after src h.hsrc hn x hx' hnd'
    · by_cases hys : y = src
      · rw [hys] at hn hnd hx hy ⊢
        rw [h.ns] at hn hnd ⊢
        rcases hx with hxs | hx
        · rw [hxs] at hnd; exact absurd ((h.desc dest src).2 (Or.inr ⟨rfl, Or.inl rfl⟩)) hnd
        · have hx' : Mdb.Desc par src x := ((h.desc src x).1 hx).resolve_right (fun e => h.sd e.1)
          exact absurd ((h.desc dest x).2 (Or.inr ⟨rfl, Or.inr hx'⟩)) hnd
      · rw [h.nz hy hys] at hn hnd ⊢
        have hw := h.hM.next_memA hy hn
        have hx' : x = y ∨ Mdb.Desc par y x := by
          rcases hx with rfl | e
          · exact Or.inl rfl
          · exact Or.inr (((h.desc y x).1 e).resolve_right (fun e => h.dne hy e.1))
        have hnd' : ¬ Mdb.Desc par (NxA st s y) x := fun e => hnd ((h.desc _ x).2 (Or.inl e))
        have hxm : x ∈ G.flatten := by rcases hx' with rfl | e; exact hy; exact (desc_memA h.hOk e).2
        rw [h.pm hxm hw]; exact h.hI.after y hy hn x hx' hnd'
  · rw [insG_eq] at hch'
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hch'
    have hchm : ∀ z, z ∈ ch → z ∈ G.flatten := fun z hz => List.mem_flatten.2 ⟨_, hch, hz⟩
    by_cases hsc : src ∈ ch
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hsc
      have hnd0 : (A ++ src :: B).Nodup := (List.nodup_flatten.1 h.hOk.nodup).1 _ hch
      rw [Mdb.insAfter_split (Mdb.nodup_mid hnd0).1]
      refine Mdb.chunkL_ins2 (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))
        (fun u hu => srFA_congr (h.sr_left (hchm u hu)) (isFrA_of_shape (h.cz (hchm u hu)).1) (h.rz (hchm u hu)))
        (h.hdest_ca _ hch A B rfl) (srFA_of_srMA ?_)
      unfold srMA; rw [h.cs, h.cd, sraA_congr h.hsh1 rfl]; exact h.hc_in_src
    · rw [Mdb.insAfter_of_not_mem hsc]
      exact Mdb.chunkL_congr (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))
  · rcases (h.memI y).1 hy with rfl | hy
    · rw [h.nd] at hn hsr
      have hw := h.hM.next_memA h.hsrc hn
      rw [h.cd] at hbg
      unfold srMA at hsr
      rw [h.cd, sraA_congr rfl (h.cz hw).1, h.hc_bdg hbg hn] at hsr
      cases hsr
    · by_cases hys : y = src
      · subst hys; rw [h.cs, isBadgedA_of_shape h.hsh1, h.hsrc_nb] at hbg; cases hbg
      · rw [h.nz hy hys] at hn hsr hbne hb0 ⊢
        have hw := h.hM.next_memA hy hn
        rw [h.fz hw]
        rw [(h.cz hy).2, (h.cz hw).2] at hbne
        rw [(h.cz hw).2] at hb0
        rw [isBadgedA_of_shape (h.cz hy).1] at hbg
        exact h.hI.badges y hy hn hbg (by rw [← h.sm hy hw]; exact hsr) hbne hb0
  · rcases (h.memI x).1 hx with rfl | hx
    · rw [h.cd] at hu; rw [h.rd]; exact h.hc_ut hu
    · rw [h.rz hx]; rw [isUtA_of_shape (h.cz hx).1] at hu; exact h.hI.utrev x hx hu
  · rcases (h.memI x).1 hx with rfl | hx
    · rw [h.cd] at hz; unfold srMA; rw [h.cd]; exact h.hc_self hz
    · rw [isZbA_of_shape (h.cz hx).1] at hz; rw [h.sm hx hx]; exact h.hI.self x hx hz

end UtFreshCtxA

end

end

end Fl4ProofsA64.P3
