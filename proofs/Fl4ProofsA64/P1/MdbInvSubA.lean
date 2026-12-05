/-
P1 (aarch64, E0.5b): **`MdbInvA` after `DeriveSubframe`'s `cdt::insert` of a 4 KiB alias of a large frame** — the A64
twin of x86 `VsSubMdb.InsFCtx.inv`.

The alias `c` (a frame cap inside the large frame cap's range; its slot is non-revocable: `revFA` of a frame is
`false`) is linked after the large frame's slot `src`, as `src`'s child when `src` is revocable (an original frame
cap), else as its sibling (`insParA par src dest (isPFA …)`; l4v `cap_insert` with `should_be_parent_of`). With the
chunk relation `srFA` (a non-revocable frame cap's slot is unconstrained) the chains stay chunked, given the range
hypothesis `hno` (l4v `caps_no_overlap` for the large frame: a physical cap in a chain is disjoint from it, a
non-revocable frame cap, or contains it; `FrLamA` at the `Large` frame cap).

* **`SubInsCtxA`** / **`SubInsCtxA.inv`**: `MdbInvA` afterwards. The source's cap is kept (the alias is a new cap).

Named premises: none.
-/
import Fl4ProofsA64.P1.MdbSubFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

noncomputable section

/-- The insertion of the alias `c` at `dest` after the large frame's slot `src` (module docstring). -/
structure SubInsCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
    (G : List (List U64)) (par : U64 → Option U64) (s s' : S) (src dest : U64) (c : capability.Cap) : Prop where
  hM : MdbLk st OS G s
  hOk : Mdb.MdbOK par G
  hI : MdbInvA st G par s
  hsrc : src ∈ G.flatten
  hdest : dest ∉ G.flatten
  hnext : ∀ a, (a = dest ∨ a ∈ G.flatten) → NxA st s' a =
    if a = dest then NxA st s src else if a = src then dest else NxA st s a
  hcap : ∀ a, (a = dest ∨ a ∈ G.flatten) → capA st s' a = if a = dest then c else capA st s a
  hrev : ∀ a, (a = dest ∨ a ∈ G.flatten) → revA st s' a =
    if a = dest then revFA c (capA st s src) else revA st s a
  hfb : ∀ a, (a = dest ∨ a ∈ G.flatten) → fbA st s' a =
    if a = dest then revFA c (capA st s src) else fbA st s a
  hsF : isFrA (capA st s src) = true
  hcF : isFrA c = true
  hcr : baseA c ≤ topA c
  hcin : WithinA c (capA st s src)
  hno : ∀ x ∈ G.flatten, physA (capA st s x) = true → DisjA (capA st s x) (capA st s src) ∨
    (isFrA (capA st s x) = true ∧ revA st s x = false) ∨ WithinA (capA st s src) (capA st s x)

namespace SubInsCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {src dest : U64}
  {c : capability.Cap} (h : SubInsCtxA st OS G par s s' src dest c)
include h

theorem dne {z : U64} (hz : z ∈ G.flatten) : z ≠ dest := fun e => h.hdest (e ▸ hz)
theorem sd : src ≠ dest := h.dne h.hsrc

theorem cz {z : U64} (hz : z ∈ G.flatten) : capA st s' z = capA st s z := by
  rw [h.hcap z (Or.inr hz), if_neg (h.dne hz)]
theorem rz {z : U64} (hz : z ∈ G.flatten) : revA st s' z = revA st s z := by
  rw [h.hrev z (Or.inr hz), if_neg (h.dne hz)]
theorem fz {z : U64} (hz : z ∈ G.flatten) : fbA st s' z = fbA st s z := by
  rw [h.hfb z (Or.inr hz), if_neg (h.dne hz)]
theorem nz {z : U64} (hz : z ∈ G.flatten) (hzs : z ≠ src) : NxA st s' z = NxA st s z := by
  rw [h.hnext z (Or.inr hz), if_neg (h.dne hz), if_neg hzs]
theorem ns : NxA st s' src = dest := by rw [h.hnext src (Or.inr h.hsrc), if_neg h.sd, if_pos rfl]
theorem nd : NxA st s' dest = NxA st s src := by rw [h.hnext dest (Or.inl rfl), if_pos rfl]
theorem cd : capA st s' dest = c := by rw [h.hcap dest (Or.inl rfl), if_pos rfl]
theorem rfF : revFA c (capA st s src) = false := revFA_frame h.hcF _
theorem rd : revA st s' dest = false := by rw [h.hrev dest (Or.inl rfl), if_pos rfl]; exact h.rfF
theorem fd : fbA st s' dest = false := by rw [h.hfb dest (Or.inl rfl), if_pos rfl]; exact h.rfF
theorem cs : capA st s' src = capA st s src := h.cz h.hsrc

theorem pm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : isPMA st s' x y = isPMA st s x y := by
  unfold isPMA; rw [h.rz hx, h.fz hy, h.cz hx, h.cz hy]

theorem sm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srMA st s' x y = srMA st s x y := by
  unfold srMA; rw [h.cz hx, h.cz hy]

theorem sf {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srFA st s' x y = srFA st s x y := by
  unfold srFA; rw [h.sm hx hy, h.cz hx, h.rz hx]

theorem pd (z : U64) : par z ≠ some dest := fun e => h.hdest (h.hOk.par_mem z dest e).2
theorem dn : par dest = none := by
  cases e : par dest with
  | none => rfl
  | some p => exact absurd (h.hOk.par_mem dest p e).1 h.hdest

theorem desc (b : Bool) (y x : U64) : Mdb.Desc (insParA par src dest b) y x ↔
    Mdb.Desc par y x ∨ (y = dest ∧ ((b = true ∧ x = src) ∨ Mdb.Desc par src x)) := by
  have hnp : (if b then some src else par src) ≠ some dest := by
    cases b <;> simp [h.sd, h.pd src]
  unfold insParA
  rw [Mdb.desc_update_iff h.pd h.dn hnp, np_desc_iffA]

theorem dest_no_desc (x : U64) : ¬ Mdb.Desc par dest x := fun e => h.hdest (desc_memA h.hOk e).1

theorem memI (z : U64) : z ∈ (insG src dest G).flatten ↔ z = dest ∨ z ∈ G.flatten :=
  mem_insG_flat h.hsrc

theorem psd : isPMA st s' src dest = isPFA (revA st s src) (capA st s src) c (revFA c (capA st s src)) := by
  unfold isPMA
  rw [h.rz h.hsrc, h.cs, h.cd, h.fd, h.rfF]
  rw [h.rfF]

/-- An old cap's region relation to the large frame carries over to the alias. -/
theorem sra_u {u : U64} (hu : u ∈ G.flatten) (hnf : ¬ (isFrA (capA st s u) = true ∧ revA st s u = false)) :
    sraA (capA st s u) c = sraA (capA st s u) (capA st s src) := by
  refine sraA_sub_eq h.hsF h.hcF ?_ h.hcr h.hcin (fun hp => ?_)
  · have := h.hcin; have := h.hcr; unfold WithinA at *; omega
  · rcases h.hno u hu hp with hd | hf | hw
    · exact Or.inl hd
    · exact absurd hf hnf
    · exact Or.inr hw

/-- An old cap that sees the large frame sees the alias. -/
theorem sra_anc {x : U64} (h2 : sraA (capA st s x) (capA st s src) = true) :
    sraA (capA st s x) c = true := by
  by_cases hU : isUtA (capA st s x) = true
  · obtain ⟨p, b, i, d, hx⟩ : ∃ p b i d, capA st s x = .Untyped p b i d := by
      cases hc : capA st s x <;> rw [hc] at hU <;> simp [isUtA] at hU
      exact ⟨_, _, _, _, rfl⟩
    rw [hx] at h2 ⊢
    rw [sraA_ut_iff] at h2 ⊢
    obtain ⟨-, hw, -⟩ := h2
    have := h.hcin; unfold WithinA at *
    exact ⟨(isFrA_phys h.hcF).1, ⟨by omega, by omega⟩, h.hcr⟩
  · by_cases hF : isFrA (capA st s x) = true
    · rw [sraA_frame_iff hF] at h2 ⊢
      obtain ⟨-, hw, -⟩ := h2
      have := h.hcin; unfold WithinA at *
      exact ⟨h.hcF, ⟨by omega, by omega⟩, h.hcr⟩
    · rw [sraA_nonfr_frame (by simpa using hU) (by simpa using hF) h.hsF] at h2; cases h2

theorem notBadged_of_sra {x : U64} (h2 : sraA (capA st s x) (capA st s src) = true) :
    isBadgedA (capA st s x) = false := by
  by_cases hU : isUtA (capA st s x) = true
  · cases hc : capA st s x <;> rw [hc] at hU <;> simp [isUtA] at hU
    rfl
  · by_cases hF : isFrA (capA st s x) = true
    · cases hc : capA st s x <;> rw [hc] at hF <;> simp [isFrA] at hF
      rfl
    · rw [sraA_nonfr_frame (by simpa using hU) (by simpa using hF) h.hsF] at h2; cases h2

theorem isBadgedA_fr {x : capability.Cap} (hx : isFrA x = true) : isBadgedA x = false := by
  cases x <;> simp [isFrA] at hx
  rfl

local notation "bI" => isPFA (revA st s src) (capA st s src) c (revFA c (capA st s src))

theorem orig' (z p : U64) (hz : insParA par src dest bI z = some p) : revA st s' p = true := by
  unfold insParA at hz
  by_cases hzd : z = dest
  · subst hzd
    rw [Function.update_self] at hz
    cases hb : bI
    · rw [hb] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rw [h.rz (h.hOk.par_mem _ _ hz).2]; exact h.hI.orig _ _ hz
    · rw [hb] at hz
      have hp : p = src := by simpa using hz.symm
      rw [hp, h.rz h.hsrc]
      simp only [isPFA, Bool.and_eq_true] at hb
      exact hb.1.1
  · rw [Function.update_of_ne hzd] at hz
    rw [h.rz (h.hOk.par_mem _ _ hz).2]; exact h.hI.orig _ _ hz

theorem desc' (x y : U64) (hd : Mdb.Desc (insParA par src dest bI) y x) : isPMA st s' x y = true := by
  rcases (h.desc bI y x).1 hd with hd | ⟨hy, hd⟩
  · obtain ⟨h1, h2⟩ := desc_memA h.hOk hd
    rw [h.pm h2 h1]; exact h.hI.desc x y hd
  · rw [hy]
    rcases hd with ⟨hb, hxs⟩ | hd
    · rw [hxs, h.psd]; exact hb
    · have hx := (desc_memA h.hOk hd).2
      have h0 := h.hI.desc x src hd
      unfold isPMA at h0 ⊢
      rw [h.rz hx, h.cz hx, h.cd, h.fd, h.rfF]
      unfold isPFA at h0 ⊢
      simp only [Bool.and_eq_true] at h0 ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      have hnb : isBadgedA (capA st s x) = false := h.notBadged_of_sra h2
      refine ⟨⟨h1, h.sra_anc h2⟩, ?_⟩
      rw [hnb]; simp

theorem after' (y : U64) (hy : y ∈ (insG src dest G).flatten) (hn : NxA st s' y ≠ 0#u64) (x : U64)
    (hx : x = y ∨ Mdb.Desc (insParA par src dest bI) y x)
    (hnd : ¬ Mdb.Desc (insParA par src dest bI) (NxA st s' y) x) : isPMA st s' x (NxA st s' y) = false := by
  rcases (h.memI y).1 hy with hyd | hy
  · rw [hyd] at hn hnd hx ⊢
    rw [h.nd] at hn hnd ⊢
    have hN := h.hM.next_memA h.hsrc hn
    rcases hx with hxd | hx
    · subst hxd
      unfold isPMA
      rw [h.rd]
      simp [isPFA]
    · have hx' : x = src ∨ Mdb.Desc par src x := by
        rcases (h.desc bI dest x).1 hx with e | ⟨-, ⟨-, e⟩ | e⟩
        · exact absurd e (h.dest_no_desc x)
        · exact Or.inl e
        · exact Or.inr e
      have hnd' : ¬ Mdb.Desc par (NxA st s src) x := fun e => hnd ((h.desc bI _ x).2 (Or.inl e))
      have hxm : x ∈ G.flatten := by
        rcases hx' with e | e
        · rw [e]; exact h.hsrc
        · exact (desc_memA h.hOk e).2
      rw [h.pm hxm hN]
      exact h.hI.after src h.hsrc hn x hx' hnd'
  · by_cases hys : y = src
    · rw [hys] at hn hnd hx hy ⊢
      rw [h.ns] at hn hnd ⊢
      rcases hx with hxy | hx
      · rw [hxy] at hnd ⊢
        rw [h.psd]
        cases hb : bI
        · rfl
        · exact absurd ((h.desc bI dest src).2 (Or.inr ⟨rfl, Or.inl ⟨hb, rfl⟩⟩)) hnd
      · have hx' : Mdb.Desc par src x := ((h.desc bI src x).1 hx).resolve_right (fun e => h.sd e.1)
        exact absurd ((h.desc bI dest x).2 (Or.inr ⟨rfl, Or.inr hx'⟩)) hnd
    · rw [h.nz hy hys] at hn hnd ⊢
      have hw := h.hM.next_memA hy hn
      have hx' : x = y ∨ Mdb.Desc par y x := by
        rcases hx with e | e
        · exact Or.inl e
        · exact Or.inr (((h.desc bI y x).1 e).resolve_right (fun e => h.dne hy e.1))
      have hnd' : ¬ Mdb.Desc par (NxA st s y) x := fun e => hnd ((h.desc bI _ x).2 (Or.inl e))
      have hxm : x ∈ G.flatten := by
        rcases hx' with e | e
        · rw [e]; exact hy
        · exact (desc_memA h.hOk e).2
      rw [h.pm hxm hw]
      exact h.hI.after y hy hn x hx' hnd'

theorem chunk' (ch' : List U64) (hch' : ch' ∈ insG src dest G) : Mdb.ChunkL (srFA st s') ch' := by
  rw [insG_eq] at hch'
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hch'
  have hchm : ∀ z, z ∈ ch → z ∈ G.flatten := fun z hz => List.mem_flatten.2 ⟨_, hch, hz⟩
  by_cases hsc : src ∈ ch
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hsc
    have hnd0 : (A ++ src :: B).Nodup := (List.nodup_flatten.1 h.hOk.nodup).1 _ hch
    rw [Mdb.insAfter_split (Mdb.nodup_mid hnd0).1]
    refine Mdb.chunkL_ins2 (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))
      (fun u hu => ?_) (ca_trueA (fun v => by simp [srFA, h.cd, h.hcF, h.rd]) B) (srFA_of_srMA ?_)
    · have hum := hchm u hu
      by_cases hnf : isFrA (capA st s u) = true ∧ revA st s u = false
      · simp [srFA, h.cz hum, h.rz hum, hnf.1, hnf.2]
      · unfold srFA srMA; rw [h.cd, h.cz hum, h.rz hum, h.sra_u hum hnf]
    · unfold srMA; rw [h.cs, h.cd]; exact (sraA_frame_iff h.hsF).2 ⟨h.hcF, h.hcin, h.hcr⟩
  · rw [Mdb.insAfter_of_not_mem hsc]
    exact Mdb.chunkL_congr (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))

theorem badges' (y : U64) (hy : y ∈ (insG src dest G).flatten) (hn : NxA st s' y ≠ 0#u64)
    (hbg : isBadgedA (capA st s' y) = true) (hsr : srMA st s' y (NxA st s' y) = true)
    (hbne : badgeA (capA st s' y) ≠ badgeA (capA st s' (NxA st s' y)))
    (hb0 : badgeA (capA st s' (NxA st s' y)) ≠ 0#u64) : fbA st s' (NxA st s' y) = true := by
  rcases (h.memI y).1 hy with hyd | hy
  · rw [hyd, h.cd] at hbg; rw [h.isBadgedA_fr h.hcF] at hbg; cases hbg
  · by_cases hys : y = src
    · rw [hys, h.cs] at hbg; rw [h.isBadgedA_fr h.hsF] at hbg; cases hbg
    · rw [h.nz hy hys] at hn hsr hbne hb0 ⊢
      have hw := h.hM.next_memA hy hn
      rw [h.fz hw]
      rw [h.cz hy, h.cz hw] at hbne hbg hb0
      exact h.hI.badges y hy hn hbg (by rw [← h.sm hy hw]; exact hsr) hbne hb0

theorem utrev' (x : U64) (hx : x ∈ (insG src dest G).flatten) (hu : isUtA (capA st s' x) = true) :
    revA st s' x = true := by
  rcases (h.memI x).1 hx with hxd | hx
  · rw [hxd, h.cd] at hu
    cases hc : c <;> rw [hc] at hu h.hcF <;> simp [isUtA, isFrA] at hu h.hcF
  · rw [h.rz hx]; rw [h.cz hx] at hu; exact h.hI.utrev x hx hu

theorem self' (x : U64) (hx : x ∈ (insG src dest G).flatten) (hz : isZbA (capA st s' x) = false) :
    srMA st s' x x = true := by
  rcases (h.memI x).1 hx with hxd | hx
  · rw [hxd]; unfold srMA; rw [h.cd]
    exact (sraA_frame_iff h.hcF).2 ⟨h.hcF, ⟨le_refl _, le_refl _⟩, h.hcr⟩
  · rw [h.cz hx] at hz
    rw [h.sm hx hx]; exact h.hI.self x hx hz

/-- **`MdbInvA` after inserting the alias.** -/
theorem inv : MdbInvA st (insG src dest G) (insParA par src dest bI) s' :=
  ⟨h.orig', h.desc', h.after', h.chunk', h.badges', h.utrev', h.self'⟩

end SubInsCtxA


end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
