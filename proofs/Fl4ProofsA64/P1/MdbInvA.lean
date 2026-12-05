/-
P1 (aarch64, A64-P1-MDB wave 1): **the MDB invariant `MdbInvA` and `ParentAdjA`**
(x86 counterpart: `Fl4Proofs.P3.MdbInv`; l4v source: `CSpace_AI.thy` `valid_mdb`).

* **`MdbInvA st G par s`**: ties the slot bits (`revA`, `fbA`) and caps (`capA`) to the ghost derivation tree
  `(G, par)`: `orig`, `desc`, `after`, `chunk`, `badges`, `utrev`, `self`.
* **`ParentAdjA st G par s`**: exact match to CNode consumer `Fl4ProofsA64.P3.ParentAdjA` (`CnodeRevokeA.lean`),
  derived by **`MdbInvA.parentAdj`**.
* **`TreeA.tail_no_desc`**: the `NxA u = 0` tail (`NxA st s u = 0#u64 → ¬ ∃ v, Mdb.Desc par v u`), derived from
  `Mdb.MdbOK.seg` + `MdbLk`.
* Frame and in-place cap rewrite lemmas: **`MdbInvA.of_same`**, **`MdbInvA.keepO`**, **`MdbInvA.recap_alike`**,
  **`MdbInvA.set_zombie`**, **`MdbInvA.set_zombie_dec`**.

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbSemA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

noncomputable section

/-! ## The MDB invariant and `ParentAdjA` -/

/-- **The AArch64 MDB invariant** (x86 `Fl4Proofs.P3.MdbInv`; l4v `valid_mdb`). -/
structure MdbInvA (st : machine.Store S) [L : LawfulStore st]
    (G : List (List U64)) (par : U64 → Option U64) (s : S) : Prop where
  orig : ∀ c p, par c = some p → revA st s p = true
  desc : ∀ x y, Mdb.Desc par y x → isPMA st s x y = true
  after : ∀ y ∈ G.flatten, NxA st s y ≠ 0#u64 → ∀ x, (x = y ∨ Mdb.Desc par y x) →
      ¬ Mdb.Desc par (NxA st s y) x → isPMA st s x (NxA st s y) = false
  chunk : ∀ ch ∈ G, Mdb.ChunkL (srFA st s) ch
  badges : ∀ y ∈ G.flatten, NxA st s y ≠ 0#u64 → isBadgedA (capA st s y) = true →
      srMA st s y (NxA st s y) = true → badgeA (capA st s y) ≠ badgeA (capA st s (NxA st s y)) →
      badgeA (capA st s (NxA st s y)) ≠ 0#u64 → fbA st s (NxA st s y) = true
  utrev : ∀ x ∈ G.flatten, isUtA (capA st s x) = true → revA st s x = true
  self : ∀ x ∈ G.flatten, isZbA (capA st s x) = false → srMA st s x x = true

/-- **`is_mdb_parent_of` at `NEXT` is ghost descent** (exact match to `CnodeRevokeA.ParentAdjA`). -/
def ParentAdjA (st : machine.Store S) [L : LawfulStore st]
    (G : List (List U64)) (par : U64 → Option U64) (s : S) : Prop :=
  ∀ u ∈ G.flatten, NxA st s u ≠ 0#u64 →
    ∃ b, cdt.is_mdb_parent_of st s u (NxA st s u) = ok b ∧
      (b = true ↔ Mdb.Desc par (NxA st s u) u)

/-- **`ParentAdjA` from `MdbInvA`** (x86 `MdbInv.parentAdj`). -/
theorem MdbInvA.parentAdj {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hI : MdbInvA st G par s) : ParentAdjA st G par s := by
  intro u hu hn
  refine ⟨isPMA st s u (NxA st s u), is_mdb_parent_of_eqA s u (NxA st s u), ?_⟩
  by_cases hd : Mdb.Desc par (NxA st s u) u
  · exact ⟨fun _ => hd, fun _ => hI.desc _ _ hd⟩
  · have hf := hI.after u hu hn u (Or.inl rfl) hd
    exact ⟨fun h => absurd h (by simp [hf]), fun h => absurd h hd⟩

/-- **The `next u = 0` tail**: a slot with `NxA u = 0` has no ghost descendant (from `TreeA`). -/
theorem TreeA.tail_no_desc {T Ω Sg OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G par s) {u : U64} (hn : NxA st s u = 0#u64) :
    ¬ ∃ v, Mdb.Desc par v u := by
  rintro ⟨v, hv⟩
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 hv
  have huG : u ∈ G.flatten := (hT.tree.par_mem b u hb).2
  obtain ⟨ch, hch, huc⟩ := List.mem_flatten.1 huG
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem huc
  obtain ⟨dd, rest, hpost, hd⟩ := hT.tree.seg ch hch A u B hsplit
  have hvd := (hd v).1 hv
  cases dd with
  | nil => simp at hvd
  | cons d0 d' =>
    have e : ch = A ++ u :: d0 :: (d' ++ rest) := by rw [hsplit, hpost]; simp
    have hnx := nx_split hT.lk hch e
    have hd0G : d0 ∈ G.flatten := List.mem_flatten.2 ⟨ch, hch, by rw [e]; simp⟩
    exact hO.nz d0 ((hT.lk.members d0).1 hd0G).1 (hnx.symm.trans hn)

/-! ## Helpers on `MdbLk` and `Mdb.MdbOK` -/

theorem desc_memA {G : List (List U64)} {par : U64 → Option U64} (hOk : Mdb.MdbOK par G)
    {x y : U64} (h : Mdb.Desc par y x) : y ∈ G.flatten ∧ x ∈ G.flatten := by
  induction h with
  | single h1 => exact hOk.par_mem _ _ h1
  | tail _ h2 ih => exact ⟨ih.1, (hOk.par_mem _ _ h2).2⟩

theorem MdbLk.next_memA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    {y : U64} (hy : y ∈ G.flatten) (hn : NxA st s y ≠ 0#u64) : NxA st s y ∈ G.flatten := by
  obtain ⟨ch, hch, hyc⟩ := List.mem_flatten.1 hy
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hyc
  cases B with
  | nil =>
    have := hM.last ch hch y (by rw [hsp]; simp)
    exact absurd this hn
  | cons z R =>
    have e := nx_split hM hch hsp
    rw [e]
    exact List.mem_flatten.2 ⟨ch, hch, by rw [hsp]; simp⟩

/-! ## Transport across preserved slot contents -/

/-- **`MdbInvA` when every chain member keeps its cap, `NEXT`, `rev`, and `fb`.** -/
theorem MdbInvA.of_same {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    (hc : ∀ x ∈ G.flatten, capA st s' x = capA st s x)
    (hnx : ∀ x ∈ G.flatten, NxA st s' x = NxA st s x)
    (hrv : ∀ x ∈ G.flatten, revA st s' x = revA st s x)
    (hfb : ∀ x ∈ G.flatten, fbA st s' x = fbA st s x) : MdbInvA st G par s' := by
  have hpm : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → isPMA st s' x y = isPMA st s x y := by
    intro x y hx hy
    unfold isPMA; rw [hrv x hx, hc x hx, hc y hy, hfb y hy]
  have hsr : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → srMA st s' x y = srMA st s x y := by
    intro x y hx hy
    unfold srMA; rw [hc x hx, hc y hy]
  refine ⟨fun c p h => ?_, fun x y h => ?_, fun y hy hn x hx hd => ?_, fun ch hch => ?_,
    fun y hy hn hb hs hbd hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · rw [hrv p (hOk.par_mem _ _ h).2]; exact hI.orig c p h
  · obtain ⟨h1, h2⟩ := desc_memA hOk h
    rw [hpm x y h2 h1]; exact hI.desc x y h
  · rw [hnx y hy] at hn hd ⊢
    have hx' : x ∈ G.flatten := by rcases hx with rfl | hx; exact hy; exact (desc_memA hOk hx).2
    rw [hpm x _ hx' (hM.next_memA hy hn)]; exact hI.after y hy hn x hx hd
  · refine Mdb.chunkL_congr (hI.chunk ch hch) (fun u hu v hv => srFA_congr ?_ ?_ ?_)
    · exact hsr u v (List.mem_flatten.2 ⟨_, hch, hu⟩) (List.mem_flatten.2 ⟨_, hch, hv⟩)
    · rw [hc u (List.mem_flatten.2 ⟨_, hch, hu⟩)]
    · rw [hrv u (List.mem_flatten.2 ⟨_, hch, hu⟩)]
  · rw [hnx y hy] at hn hs hbd hb0 ⊢
    have hn' := hM.next_memA hy hn
    rw [hc y hy] at hb hbd
    rw [hc _ hn'] at hbd hb0
    rw [hsr y _ hy hn'] at hs
    rw [hfb _ hn']
    exact hI.badges y hy hn hb hs hbd hb0
  · rw [hc x hx] at hu; rw [hrv x hx]; exact hI.utrev x hx hu
  · rw [hc x hx] at hz; rw [hsr x x hx hx]; exact hI.self x hx hz

/-- **`MdbInvA` across an `OSKeep` step** (preemption point, restart, non-MDB writes). -/
theorem MdbInvA.keepO {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s) (k : OSKeep st OS s s') :
    MdbInvA st G par s' := by
  have hmem : ∀ x ∈ G.flatten, x ∈ OS := fun x hx => ((hM.members x).1 hx).1
  exact hI.of_same hM hOk
    (fun x hx => k.capA (hmem x hx))
    (fun x hx => by unfold NxA; rw [(k x (hmem x hx)).2.2.2])
    (fun x hx => revA_congr (k x (hmem x hx)).2.2.2)
    (fun x hx => fbA_congr (k x (hmem x hx)).2.2.2)

/-! ## In-place cap rewrites (links and flags unchanged) -/

/-- **In-place cap rewrite keeping `shapeA` and `badgeA`** (untyped free-index raise / reset, VSpace / EPT /
ASIDPool map / unmap / assign). -/
theorem MdbInvA.recap_alike {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    (hsh : ∀ x ∈ G.flatten, shapeA (capA st s' x) = shapeA (capA st s x))
    (hbd : ∀ x ∈ G.flatten, badgeA (capA st s' x) = badgeA (capA st s x))
    (hnx : ∀ x ∈ G.flatten, NxA st s' x = NxA st s x)
    (hrv : ∀ x ∈ G.flatten, revA st s' x = revA st s x)
    (hfb : ∀ x ∈ G.flatten, fbA st s' x = fbA st s x) : MdbInvA st G par s' := by
  have hpm : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → isPMA st s' x y = isPMA st s x y := by
    intro x y hx hy
    unfold isPMA; rw [hrv x hx, hfb y hy]
    exact isPFA_congr (hsh x hx) (hbd x hx) (hsh y hy) (hbd y hy)
  have hsr : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → srMA st s' x y = srMA st s x y := by
    intro x y hx hy
    unfold srMA; exact sraA_congr (hsh x hx) (hsh y hy)
  refine ⟨fun c p h => ?_, fun x y h => ?_, fun y hy hn x hx hd => ?_, fun ch hch => ?_,
    fun y hy hn hb hs hbd' hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · rw [hrv p (hOk.par_mem _ _ h).2]; exact hI.orig c p h
  · obtain ⟨h1, h2⟩ := desc_memA hOk h
    rw [hpm x y h2 h1]; exact hI.desc x y h
  · rw [hnx y hy] at hn hd ⊢
    have hx' : x ∈ G.flatten := by rcases hx with rfl | hx; exact hy; exact (desc_memA hOk hx).2
    rw [hpm x _ hx' (hM.next_memA hy hn)]; exact hI.after y hy hn x hx hd
  · refine Mdb.chunkL_congr (hI.chunk ch hch) (fun u hu v hv => srFA_congr ?_ ?_ ?_)
    · exact hsr u v (List.mem_flatten.2 ⟨_, hch, hu⟩) (List.mem_flatten.2 ⟨_, hch, hv⟩)
    · exact isFrA_of_shape (hsh u (List.mem_flatten.2 ⟨_, hch, hu⟩))
    · exact hrv u (List.mem_flatten.2 ⟨_, hch, hu⟩)
  · rw [hnx y hy] at hn hs hbd' hb0 ⊢
    have hn' := hM.next_memA hy hn
    rw [isBadgedA_of_shape (hsh y hy)] at hb
    rw [hbd y hy, hbd _ hn'] at hbd'
    rw [hbd _ hn'] at hb0
    rw [hsr y _ hy hn'] at hs
    rw [hfb _ hn']
    exact hI.badges y hy hn hb hs hbd' hb0
  · rw [isUtA_of_shape (hsh x hx)] at hu; rw [hrv x hx]; exact hI.utrev x hx hu
  · rw [isZbA_of_shape (hsh x hx)] at hz; rw [hsr x x hx hx]; exact hI.self x hx hz

/-- **Writing a `Zombie` into a final slot** (`finalise_cap` of final `CNode` / `Thread`, or decrementing a
`Zombie`). Requires that no other member of `G` has `same_region_as` with `sl`'s old cap except `Untyped`
ancestors/peers (which agree on `same_region_as` by `sraA_ut_of_ua`), and `sl` has no descendants. -/
theorem MdbInvA.set_zombie {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    {sl p t n : U64} (hsl : sl ∈ G.flatten)
    (hnew : capA st s' sl = .Zombie p t n)
    (hua : UA (.Zombie p t n) (capA st s sl))
    (hoth : ∀ x ∈ G.flatten, x ≠ sl → capA st s' x = capA st s x)
    (hnx : ∀ x ∈ G.flatten, NxA st s' x = NxA st s x)
    (hrv : ∀ x ∈ G.flatten, revA st s' x = revA st s x)
    (hfb : ∀ x ∈ G.flatten, fbA st s' x = fbA st s x)
    -- No other member has `same_region_as` with `sl`'s old cap unless it is an `Untyped`.
    (hfin_l : ∀ x ∈ G.flatten, x ≠ sl → isUtA (capA st s x) = false → sraA (capA st s x) (capA st s sl) = false)
    -- `sl` has no ghost descendants (from finality: any descendant of CNode/Thread/Zombie would be in its region).
    (hnd : ∀ y, ¬ Mdb.Desc par y sl) : MdbInvA st G par s' := by
  -- For any `x ≠ sl`, `sraA (capA s' x) (capA s' sl) = sraA (capA s x) (capA s sl)`.
  have hsr_r : ∀ x ∈ G.flatten, x ≠ sl → srMA st s' x sl = srMA st s x sl := by
    intro x hx hne
    unfold srMA
    rw [hoth x hx hne, hnew]
    cases hcx : capA st s x
    case Untyped pu bu iu du => exact sraA_ut_of_ua pu bu iu du hua
    all_goals
      have hnu : isUtA (capA st s x) = false := by rw [hcx]; rfl
      have h0 := hfin_l x hx hne hnu
      rw [hcx] at h0
      rw [h0]
      apply sraA_of_eq
      simp [objects.same_region_as]
  -- `sl`'s own cap has `sraA = false` on the left, `isBadgedA = false`, `isFrA = false`, `isUtA = false`.
  have hsr_sl : ∀ y, srMA st s' sl y = false := by
    intro y; unfold srMA; rw [hnew]; exact sraA_zombie_left p t n _
  have hpm_sl : ∀ y, isPMA st s' sl y = false := by
    intro y; unfold isPMA isPFA; rw [hnew, sraA_zombie_left]; simp
  have hpm_r : ∀ x, x ∈ G.flatten → x ≠ sl → isPMA st s' x sl = isPMA st s x sl := by
    intro x hx hne
    unfold isPMA isPFA
    rw [hrv x hx, hfb sl hsl, hoth x hx hne]
    have hsr := hsr_r x hx hne
    unfold srMA at hsr
    rw [hoth x hx hne] at hsr
    rw [hsr]
    by_cases hbx : isBadgedA (capA st s x) = true
    · have hnu : isUtA (capA st s x) = false := by
        cases hcx : capA st s x <;> rw [hcx] at hbx <;> simp [isBadgedA] at hbx <;> rfl
      have h0 := hfin_l x hx hne hnu
      simp [h0]
    · simp [hbx]
  have hpm_oo : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → x ≠ sl → y ≠ sl → isPMA st s' x y = isPMA st s x y := by
    intro x y hx hy hxn hyn
    unfold isPMA; rw [hrv x hx, hfb y hy, hoth x hx hxn, hoth y hy hyn]
  refine ⟨fun c q h => ?_, fun x y h => ?_, fun y hy hn x hx hd => ?_, fun ch hch => ?_,
    fun y hy hn hb hs hbd hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · rw [hrv q (hOk.par_mem _ _ h).2]; exact hI.orig c q h
  · obtain ⟨h1, h2⟩ := desc_memA hOk h
    have hxn : x ≠ sl := fun e => hnd y (e ▸ h)
    by_cases hyn : y = sl
    · subst hyn; rw [hpm_r x h2 hxn]; exact hI.desc x y h
    · rw [hpm_oo x y h2 h1 hxn hyn]; exact hI.desc x y h
  · rw [hnx y hy] at hn hd ⊢
    have hn' := hM.next_memA hy hn
    have hx' : x ∈ G.flatten := by rcases hx with rfl | hx; exact hy; exact (desc_memA hOk hx).2
    by_cases hxn : x = sl
    · subst hxn; exact hpm_sl _
    · by_cases hnn : NxA st s y = sl
      · rw [hnn]; rw [hpm_r x hx' hxn]; rw [← hnn]; exact hI.after y hy hn x hx hd
      · rw [hpm_oo x _ hx' hn' hxn hnn]; exact hI.after y hy hn x hx hd
  · -- chunk: `Mdb.ChunkL (srFA st s') ch`
    have hch_old := hI.chunk ch hch
    have hmem_ch : ∀ u ∈ ch, u ∈ G.flatten := fun u hu => List.mem_flatten.2 ⟨ch, hch, hu⟩
    -- Prove by induction on `ch` using `Mdb.chunkL_congr`? No, `srFA` at `u = sl` changes to `false`!
    -- Instead prove directly by induction on any sublist of `ch` whose elements are in `G.flatten` and `Nodup`.
    have hnd_ch : ch.Nodup := (List.nodup_flatten.1 hOk.nodup).1 ch hch
    suffices ∀ L : List U64, L.Nodup → (∀ u ∈ L, u ∈ G.flatten) → Mdb.ChunkL (srFA st s) L →
        Mdb.ChunkL (srFA st s') L from this ch hnd_ch hmem_ch hch_old
    intro L
    induction L with
    | nil => intro _ _ _; trivial
    | cons a L ih =>
      intro hndL hmemL hC
      rw [List.nodup_cons] at hndL
      refine ⟨?_, ih hndL.2 (fun u hu => hmemL u (List.mem_cons_of_mem a hu)) hC.2⟩
      by_cases has : a = sl
      · rw [has]
        have hfalse : ∀ v, srFA st s' sl v = false := by
          intro v; unfold srFA; rw [hsr_sl v, hnew]; rfl
        clear hC ih hndL hmemL has
        induction L with
        | nil => trivial
        | cons v L ihL => exact ⟨fun _ w _ => hfalse w, ihL⟩
      · refine Mdb.ca_congr hC.1 (fun v hv => srFA_congr ?_ ?_ ?_)
        · by_cases hvs : v = sl
          · subst hvs; exact hsr_r a (hmemL a (List.mem_cons_self ..)) has
          · unfold srMA
            rw [hoth a (hmemL a (List.mem_cons_self ..)) has, hoth v (hmemL v (List.mem_cons_of_mem a hv)) hvs]
        · rw [hoth a (hmemL a (List.mem_cons_self ..)) has]
        · exact hrv a (hmemL a (List.mem_cons_self ..))
  · rw [hnx y hy] at hn hs hbd hb0 ⊢
    have hn' := hM.next_memA hy hn
    by_cases hys : y = sl
    · subst hys; rw [hnew] at hb; cases hb
    · by_cases hns : NxA st s y = sl
      · rw [hns, hnew] at hb0; exact absurd rfl hb0
      · rw [hoth y hy hys] at hb hbd
        rw [hoth _ hn' hns] at hbd hb0
        unfold srMA at hs; rw [hoth y hy hys, hoth _ hn' hns] at hs
        rw [hfb _ hn']
        exact hI.badges y hy hn hb hs hbd hb0
  · by_cases hxs : x = sl
    · subst hxs; rw [hnew] at hu; cases hu
    · rw [hoth x hx hxs] at hu; rw [hrv x hx]; exact hI.utrev x hx hu
  · by_cases hxs : x = sl
    · subst hxs; rw [hnew] at hz; cases hz
    · rw [hoth x hx hxs] at hz
      unfold srMA; rw [hoth x hx hxs]
      exact hI.self x hx hz

/-- **Decrementing a `Zombie`'s count** (`reduce_zombie` immediate step): special case of `set_zombie`. -/
theorem MdbInvA.set_zombie_dec {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    {sl p t n n' : U64} (hsl : sl ∈ G.flatten)
    (hold : capA st s sl = .Zombie p t n)
    (hnew : capA st s' sl = .Zombie p t n')
    (hoth : ∀ x ∈ G.flatten, x ≠ sl → capA st s' x = capA st s x)
    (hnx : ∀ x ∈ G.flatten, NxA st s' x = NxA st s x)
    (hrv : ∀ x ∈ G.flatten, revA st s' x = revA st s x)
    (hfb : ∀ x ∈ G.flatten, fbA st s' x = fbA st s x) : MdbInvA st G par s' := by
  have hua : UA (.Zombie p t n') (capA st s sl) := by
    rw [hold]
    refine ⟨?_, ?_, ?_, rfl, fun _ _ _ _ h => by cases h⟩
    · have e1 := physA_eq (.Zombie p t n'); have e2 := physA_eq (.Zombie p t n)
      simp only [objects.cap_is_physical] at e1 e2; exact (okinj e1).symm.trans (okinj e2)
    · have e1 := ptrA_eq (.Zombie p t n'); have e2 := ptrA_eq (.Zombie p t n)
      simp only [capability.Cap.ptr] at e1 e2; exact (okinj e1).symm.trans (okinj e2)
    · have e1 := sizeA_eq (.Zombie p t n'); have e2 := sizeA_eq (.Zombie p t n)
      simp only [objects.cap_size_bits] at e1 e2; exact okinj (e1.symm.trans e2)
  refine hI.set_zombie hM hOk hsl hnew hua hoth hnx hrv hfb ?_ ?_
  · intro x hx _ hnu
    rw [hold]
    cases hcx : capA st s x
    case Untyped => rw [hcx] at hnu; cases hnu
    all_goals (apply sraA_of_eq; simp [objects.same_region_as])
  · intro y hy
    have hp := hI.desc sl y hy
    unfold isPMA isPFA at hp
    rw [hold, sraA_zombie_left] at hp
    simp at hp

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
