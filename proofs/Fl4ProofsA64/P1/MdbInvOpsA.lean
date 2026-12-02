/-
P1 (aarch64, A64-P1-MDB wave 2): **renaming and removal preservation of `MdbInvA`**
(x86 counterparts: `Fl4Proofs.P3.MdbInvRen`, `Fl4Proofs.P3.MdbInvEmp`; l4v source: `CSpace_AI.thy`
`valid_mdb` across `cteMove`, `cteSwap`, `emptySlot`).

* **`MdbInvA.rename`** (x86 `MdbInv.rename`): any bijection `e : U64 ≃ U64` fixing `0` that transports
  `capA` (up to `shapeA` and `badgeA`), `NxA`, `revA`, and `fbA` on `G.flatten` preserves `MdbInvA` at
  `(G.map (List.map e), Mdb.conjPar e par)`. Covers:
  * `cdt::move_cap` (`e = Equiv.swap src dest`, `dest ∉ G.flatten`),
  * `cdt::swap` (two members, `e = Equiv.swap x1 x2`),
  * `cdt::cap_swap_for_delete` (including when the zombie's home slot is empty and linkless!).
* **`EmpCtxA`** and **`EmpCtxA.inv`** (x86 `MdbInvEmp.EmpCtx.inv`): removing slot `x` from `G` (`remG x G`,
  `Mdb.removePar x par`) where `prev x` is linked to `next x` and `next x` inherits `fbA x` (`fbA next || fbA x`)
  preserves `MdbInvA`. Covers `cdt::empty_slot` (both Null and `IrqHandler` cleanup).

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbInvA
import Fl4ProofsA64.P1.MdbRem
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

/-! ## Renaming (`move_cap`, `swap`, `cap_swap_for_delete`) -/

/-- **`MdbInvA` after renaming slots** (x86 `MdbInv.rename`). Handles `move_cap`, `swap` (two members), and
`cap_swap_for_delete` (including empty linkless first slot) via `e = Equiv.swap x1 x2`. -/
theorem MdbInvA.rename {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    (e : U64 ≃ U64) (he0 : e 0#u64 = 0#u64)
    (hnext : ∀ a ∈ G.flatten, NxA st s' (e a) = e (NxA st s a))
    (hcap : ∀ a ∈ G.flatten,
      shapeA (capA st s' (e a)) = shapeA (capA st s a) ∧ badgeA (capA st s' (e a)) = badgeA (capA st s a))
    (hrev : ∀ a ∈ G.flatten, revA st s' (e a) = revA st s a)
    (hfb : ∀ a ∈ G.flatten, fbA st s' (e a) = fbA st s a) :
    MdbInvA st (G.map (List.map e)) (Mdb.conjPar e par) s' := by
  have hmem : ∀ z, z ∈ (G.map (List.map e)).flatten ↔ e.symm z ∈ G.flatten := by
    intro z
    simp only [List.map_flatten.symm, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨_, h, by simp⟩
  have hD : ∀ y x, Mdb.Desc (Mdb.conjPar e par) y x ↔ Mdb.Desc par (e.symm y) (e.symm x) := by
    intro y x
    have := Mdb.desc_conj e par (e.symm y) (e.symm x)
    simpa using this
  have hpm : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → isPMA st s' (e x) (e y) = isPMA st s x y := by
    intro x y hx hy
    unfold isPMA
    rw [hrev x hx, hfb y hy]
    exact isPFA_congr (hcap x hx).1 (hcap x hx).2 (hcap y hy).1 (hcap y hy).2
  have hsm : ∀ x y, x ∈ G.flatten → y ∈ G.flatten → srMA st s' (e x) (e y) = srMA st s x y := by
    intro x y hx hy; unfold srMA; exact sraA_congr (hcap x hx).1 (hcap y hy).1
  have hn0 : ∀ y ∈ G.flatten, NxA st s' (e y) ≠ 0#u64 → NxA st s y ≠ 0#u64 := by
    intro y hy h h0; rw [hnext y hy, h0, he0] at h; exact h rfl
  refine ⟨fun c p h => ?_, fun x y h => ?_, fun y hy hn x hx hd => ?_, fun ch hch => ?_,
    fun y hy hn hb hs hbd hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · change (par (e.symm c)).map e = some p at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hrev q (hOk.par_mem _ _ hq).2]; exact hI.orig _ _ hq
  · have h' := (hD y x).1 h
    obtain ⟨h1, h2⟩ := desc_memA hOk h'
    have := hpm _ _ h2 h1
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact hI.desc _ _ h'
  · have hy' := (hmem y).1 hy
    obtain ⟨y0, rfl⟩ : ∃ y0, y = e y0 := ⟨e.symm y, by simp⟩
    simp only [Equiv.symm_apply_apply] at hy'
    have hn' := hn0 y0 hy' hn
    rw [hnext y0 hy'] at hd ⊢
    obtain ⟨x0, rfl⟩ : ∃ x0, x = e x0 := ⟨e.symm x, by simp⟩
    have hx' : x0 = y0 ∨ Mdb.Desc par y0 x0 := by
      rcases hx with h | h
      · exact Or.inl (e.injective h)
      · exact Or.inr (by simpa using (hD _ _).1 h)
    have hd' : ¬ Mdb.Desc par (NxA st s y0) x0 := fun h => hd (by rw [hD]; simpa using h)
    have hxm : x0 ∈ G.flatten := by
      rcases hx' with h | h
      · rw [h]; exact hy'
      · exact (desc_memA hOk h).2
    rw [hpm _ _ hxm (hM.next_memA hy' hn')]
    exact hI.after y0 hy' hn' x0 hx' hd'
  · obtain ⟨ch0, hch0, rfl⟩ := List.mem_map.1 hch
    exact Mdb.chunkL_map e (hI.chunk _ hch0) (fun u hu v hv =>
      srFA_congr (hsm u v (List.mem_flatten.2 ⟨_, hch0, hu⟩) (List.mem_flatten.2 ⟨_, hch0, hv⟩))
        (isFrA_of_shape (hcap u (List.mem_flatten.2 ⟨_, hch0, hu⟩)).1) (hrev u (List.mem_flatten.2 ⟨_, hch0, hu⟩)))
  · have hy' := (hmem y).1 hy
    obtain ⟨y0, rfl⟩ : ∃ y0, y = e y0 := ⟨e.symm y, by simp⟩
    simp only [Equiv.symm_apply_apply] at hy'
    have hn' := hn0 y0 hy' hn
    have hw := hM.next_memA hy' hn'
    rw [hnext y0 hy'] at hs hbd hb0 ⊢
    rw [hfb _ hw]
    rw [(hcap y0 hy').2, (hcap _ hw).2] at hbd
    rw [(hcap _ hw).2] at hb0
    rw [isBadgedA_of_shape (hcap y0 hy').1] at hb
    rw [hsm _ _ hy' hw] at hs
    exact hI.badges y0 hy' hn' hb hs hbd hb0
  · have hx' := (hmem x).1 hx
    obtain ⟨x0, rfl⟩ : ∃ x0, x = e x0 := ⟨e.symm x, by simp⟩
    simp only [Equiv.symm_apply_apply] at hx'
    rw [isUtA_of_shape (hcap x0 hx').1] at hu
    rw [hrev x0 hx']; exact hI.utrev x0 hx' hu
  · have hx' := (hmem x).1 hx
    obtain ⟨x0, rfl⟩ : ∃ x0, x = e x0 := ⟨e.symm x, by simp⟩
    simp only [Equiv.symm_apply_apply] at hx'
    rw [isZbA_of_shape (hcap x0 hx').1] at hz
    rw [hsm _ _ hx' hx']; exact hI.self x0 hx' hz

/-- Corollary at A64's `renG x1 x2 G` (`swp x1 x2 = Equiv.swap x1 x2`). -/
theorem MdbInvA.ren_swp {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    {x1 x2 : U64} (h1 : x1 ≠ 0#u64) (h2 : x2 ≠ 0#u64)
    (hnext : ∀ a ∈ G.flatten, NxA st s' (swp x1 x2 a) = swp x1 x2 (NxA st s a))
    (hcap : ∀ a ∈ G.flatten,
      shapeA (capA st s' (swp x1 x2 a)) = shapeA (capA st s a) ∧
      badgeA (capA st s' (swp x1 x2 a)) = badgeA (capA st s a))
    (hrev : ∀ a ∈ G.flatten, revA st s' (swp x1 x2 a) = revA st s a)
    (hfb : ∀ a ∈ G.flatten, fbA st s' (swp x1 x2 a) = fbA st s a) :
    MdbInvA st (renG x1 x2 G) (Mdb.conjPar (Equiv.swap x1 x2) par) s' := by
  rw [renG_eq]
  have he0 : Equiv.swap x1 x2 0#u64 = 0#u64 := Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm
  exact hI.rename hM hOk (Equiv.swap x1 x2) he0
    (fun a ha => by simpa only [swap_eq_swp] using hnext a ha)
    (fun a ha => by simpa only [swap_eq_swp] using hcap a ha)
    (fun a ha => by simpa only [swap_eq_swp] using hrev a ha)
    (fun a ha => by simpa only [swap_eq_swp] using hfb a ha)

/-! ## Chain-link helpers for removal -/

theorem MdbLk.adjA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    {ch : List U64} (hch : ch ∈ G) {P Q : List U64} {u v : U64} (he : ch = P ++ u :: v :: Q) :
    NxA st s u = v ∧ L.mem s (wa v 16#u64) = u := by
  refine hM.chain ch hch P.length u v ?_ ?_
  · rw [he, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · rw [he, List.getElem?_append_right (by omega), show P.length + 1 - P.length = 1 by omega]; rfl

theorem MdbLk.next_linkA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    {y : U64} (hy : y ∈ G.flatten) (hn : NxA st s y ≠ 0#u64) :
    NxA st s y ∈ G.flatten ∧ L.mem s (wa (NxA st s y) 16#u64) = y := by
  obtain ⟨ch, hch, hyc⟩ := List.mem_flatten.1 hy
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hyc
  cases B with
  | nil => exact absurd (hM.last ch hch y (by rw [hsp]; simp)) hn
  | cons z R =>
    have ⟨e1, e2⟩ := hM.adjA hch (P := A) (Q := R) hsp
    rw [e1]
    exact ⟨List.mem_flatten.2 ⟨ch, hch, by rw [hsp]; simp⟩, e2⟩

theorem MdbLk.prev_linkA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    {y : U64} (hy : y ∈ G.flatten) (hp : L.mem s (wa y 16#u64) ≠ 0#u64) :
    L.mem s (wa y 16#u64) ∈ G.flatten ∧ NxA st s (L.mem s (wa y 16#u64)) = y := by
  obtain ⟨ch, hch, hyc⟩ := List.mem_flatten.1 hy
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hyc
  rcases List.eq_nil_or_concat A with rfl | ⟨A', p, rfl⟩
  · exact absurd (hM.head ch hch y (by rw [hsp]; simp)) hp
  · have ⟨e1, e2⟩ := hM.adjA hch (P := A') (u := p) (v := y) (Q := B) (by simpa using hsp)
    rw [e2]
    exact ⟨List.mem_flatten.2 ⟨ch, hch, by rw [hsp]; simp⟩, e1⟩

theorem MdbLk.next_ne_selfA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    (hnd : G.flatten.Nodup) {y : U64} (hy : y ∈ G.flatten) (hn : NxA st s y ≠ 0#u64) :
    NxA st s y ≠ y := by
  obtain ⟨ch, hch, hyc⟩ := List.mem_flatten.1 hy
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hyc
  cases B with
  | nil => exact absurd (hM.last ch hch y (by rw [hsp]; simp)) hn
  | cons z R =>
    have hndc : (A ++ y :: z :: R).Nodup := by rw [← hsp]; exact (List.nodup_flatten.1 hnd).1 _ hch
    have hne : y ≠ z := by
      rw [List.nodup_append] at hndc
      have := hndc.2.1
      rw [List.nodup_cons] at this
      intro e; subst e; exact this.1 (List.mem_cons_self ..)
    rw [(hM.adjA hch (P := A) (Q := R) hsp).1]
    exact Ne.symm hne

theorem MdbLk.prev_in_blockA {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G)
    {a n : U64} (hd : Mdb.Desc par n a) :
    L.mem s (wa n 16#u64) = a ∨ Mdb.Desc par (L.mem s (wa n 16#u64)) a := by
  obtain ⟨-, ha⟩ := desc_memA hOk hd
  obtain ⟨ch, hch, hach⟩ := List.mem_flatten.1 ha
  obtain ⟨A, post, rfl⟩ := List.append_of_mem hach
  obtain ⟨d, rest, rfl, hdd⟩ := hOk.seg _ hch A a post rfl
  have hn := (hdd n).1 hd
  obtain ⟨d1, d2, rfl⟩ := List.append_of_mem hn
  rcases List.eq_nil_or_concat d1 with rfl | ⟨d1', z, rfl⟩
  · left
    exact (hM.adjA hch (P := A) (Q := d2 ++ rest) (by simp)).2
  · right
    have := (hM.adjA hch (P := A ++ a :: d1') (u := z) (v := n) (Q := d2 ++ rest) (by simp)).2
    rw [this]; exact (hdd z).2 (by simp)

private theorem chain_uniqueA {G : List (List U64)} (hnd : G.flatten.Nodup)
    {c1 c2 : List U64} (h1 : c1 ∈ G) (h2 : c2 ∈ G) {x : U64} (hx1 : x ∈ c1) (hx2 : x ∈ c2) : c1 = c2 := by
  by_contra hne
  have hp := (List.nodup_flatten.1 hnd).2
  obtain ⟨A, B, hG⟩ := List.append_of_mem h1
  rw [hG] at hp h2
  rcases List.mem_append.1 h2 with h2A | h2B
  · have hpair := (List.pairwise_append.1 hp).2.2 c2 h2A c1 (List.mem_cons_self ..)
    exact hpair hx2 hx1
  · rcases List.mem_cons.1 h2B with rfl | h2B'
    · exact hne rfl
    · have hpair := (List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1 c2 h2B'
      exact hpair hx1 hx2

theorem MdbLk.stretchA {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hM : MdbLk st OS G s) (hOk : Mdb.MdbOK par G)
    {a p x n : U64} (hp : p ∈ G.flatten) (hpa : a = p ∨ Mdb.Desc par p a)
    (hpx : NxA st s p = x) (hx0 : x ≠ 0#u64) (hxn : NxA st s x = n) (hn0 : n ≠ 0#u64) :
    ∃ ch ∈ G, ∃ A B C, ch = A ++ a :: (B ++ n :: C) ∧ x ∈ B := by
  obtain ⟨ch, hch, hpch⟩ := List.mem_flatten.1 hp
  obtain ⟨A0, R, rfl⟩ := List.append_of_mem hpch
  obtain ⟨R', rfl⟩ : ∃ R', R = x :: R' := by
    cases R with
    | nil => exact absurd (hpx.symm.trans (hM.last _ hch p (by simp))) hx0
    | cons r R' =>
      have e := (hM.adjA hch (P := A0) (Q := R') rfl).1
      rw [hpx] at e; exact ⟨R', by rw [e]⟩
  obtain ⟨R'', rfl⟩ : ∃ R'', R' = n :: R'' := by
    cases R' with
    | nil => exact absurd (hxn.symm.trans (hM.last _ hch x (by simp))) hn0
    | cons r R'' =>
      have e := (hM.adjA hch (P := A0 ++ [p]) (u := x) (v := r) (Q := R'') (by simp)).1
      rw [hxn] at e; exact ⟨R'', by rw [e]⟩
  rcases hpa with rfl | hd
  · exact ⟨A0 ++ a :: x :: n :: R'', hch, A0, [x], R'', by simp, by simp⟩
  · have ha := (desc_memA hOk hd).2
    obtain ⟨ch', hch', hach⟩ := List.mem_flatten.1 ha
    obtain ⟨A1, post, rfl⟩ := List.append_of_mem hach
    have hppost := Mdb.desc_after (hOk.seg _ hch') rfl hd
    have e := chain_uniqueA hOk.nodup hch' hch (by simp [hppost]) hpch
    obtain ⟨M, S, rfl⟩ := List.append_of_mem hppost
    have hnd : (A1 ++ a :: (M ++ p :: S)).Nodup := (List.nodup_flatten.1 hOk.nodup).1 _ hch'
    have hS : S = x :: n :: R'' :=
      Mdb.nodup_suffix_unique (x := p) (p1 := A1 ++ a :: M) (p2 := A0) hnd (by simp) e
    subst hS
    exact ⟨A1 ++ a :: (M ++ p :: x :: n :: R''), hch', A1, M ++ [p, x], R'', by simp, by simp⟩

/-! ## Removal (`empty_slot`) -/

/-- The situation of emptying slot `x`, at the level of slot contents (x86 `EmpCtx`). -/
structure EmpCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
    (G : List (List U64)) (par : U64 → Option U64) (s s' : S) (x : U64) : Prop where
  h0 : ∀ z ∈ OS, z ≠ 0#u64
  hM : MdbLk st OS G s
  hOk : Mdb.MdbOK par G
  hI : MdbInvA st G par s
  hx : x ∈ G.flatten
  hcap : ∀ a ∈ G.flatten, a ≠ x → capA st s' a = capA st s a
  hrev : ∀ a ∈ G.flatten, a ≠ x → revA st s' a = revA st s a
  hfb : ∀ a ∈ G.flatten, a ≠ x → fbA st s' a =
    if NxA st s x ≠ 0#u64 ∧ a = NxA st s x then (fbA st s a || fbA st s x) else fbA st s a
  hnext : ∀ a ∈ G.flatten, a ≠ x → NxA st s' a =
    if L.mem s (wa x 16#u64) ≠ 0#u64 ∧ a = L.mem s (wa x 16#u64) then NxA st s x else NxA st s a

namespace EmpCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {x : U64}
  (h : EmpCtxA st OS G par s s' x)
include h

theorem nz {z : U64} (hz : z ∈ G.flatten) : z ≠ 0#u64 := h.h0 z ((h.hM.members z).1 hz).1

theorem no_self_par : par x ≠ some x := fun e => by
  have hd : Mdb.Desc par x x := Relation.TransGen.single e
  obtain ⟨ch, hch, hxch⟩ := List.mem_flatten.1 h.hx
  obtain ⟨A, B, hsp⟩ := List.append_of_mem hxch
  obtain ⟨dd, rest, hB, hdd⟩ := h.hOk.seg ch hch A x B hsp
  have hxdd : x ∈ dd := (hdd x).1 hd
  have hnd : (A ++ x :: (dd ++ rest)).Nodup := by rw [← hB, ← hsp]; exact (List.nodup_flatten.1 h.hOk.nodup).1 _ hch
  rw [List.nodup_append, List.nodup_cons] at hnd
  exact hnd.2.1.1 (List.mem_append_left rest hxdd)

theorem memE (z : U64) : z ∈ (remG x G).flatten ↔ z ∈ G.flatten ∧ z ≠ x := by
  rw [remG_eq]; exact Mdb.mem_removeChains h.hOk.nodup

theorem descE (y z : U64) : Mdb.Desc (Mdb.removePar x par) y z ↔ y ≠ x ∧ z ≠ x ∧ Mdb.Desc par y z :=
  Mdb.desc_remove_iff h.no_self_par y z

theorem pm {a y : U64} (ha : a ∈ G.flatten) (hax : a ≠ x) (hy : y ∈ G.flatten) (hyx : y ≠ x) :
    isPMA st s' a y = if NxA st s x ≠ 0#u64 ∧ y = NxA st s x then
      isPFA (revA st s a) (capA st s a) (capA st s y) (fbA st s y || fbA st s x) else isPMA st s a y := by
  unfold isPMA
  rw [h.hrev a ha hax, h.hcap a ha hax, h.hcap y hy hyx, h.hfb y hy hyx]
  split <;> rfl

theorem pm_false {a y : U64} (ha : a ∈ G.flatten) (hax : a ≠ x) (hy : y ∈ G.flatten) (hyx : y ≠ x)
    (hf : isPMA st s a y = false) : isPMA st s' a y = false := by
  rw [h.pm ha hax hy hyx]
  split
  · exact isPFA_fb_or hf
  · exact hf

theorem sm {u v : U64} (hu : u ∈ G.flatten) (hux : u ≠ x) (hv : v ∈ G.flatten) (hvx : v ≠ x) :
    srMA st s' u v = srMA st s u v := by
  unfold srMA; rw [h.hcap u hu hux, h.hcap v hv hvx]

theorem orig' (c p : U64) (hc : Mdb.removePar x par c = some p) : revA st s' p = true := by
  unfold Mdb.removePar at hc
  by_cases hcx : c = x
  · simp [hcx] at hc
  simp only [hcx, ↓reduceIte] at hc
  by_cases hpx : par c = some x
  · rw [if_pos hpx] at hc
    have hp := (h.hOk.par_mem _ _ hc).2
    have hpx' : p ≠ x := fun e => h.no_self_par (e ▸ hc)
    rw [h.hrev p hp hpx']; exact h.hI.orig _ _ hc
  · rw [if_neg hpx] at hc
    have hp := (h.hOk.par_mem _ _ hc).2
    have hpx' : p ≠ x := fun e => hpx (e ▸ hc)
    rw [h.hrev p hp hpx']; exact h.hI.orig _ _ hc

theorem desc' (a y : U64) (hd : Mdb.Desc (Mdb.removePar x par) y a) : isPMA st s' a y = true := by
  obtain ⟨hyx, hax, hd⟩ := (h.descE y a).1 hd
  obtain ⟨hy, ha⟩ := desc_memA h.hOk hd
  have h0 := h.hI.desc a y hd
  rw [h.pm ha hax hy hyx]
  split
  · rename_i hyn
    obtain ⟨hn0, rfl⟩ := hyn
    have hpn : L.mem s (wa (NxA st s x) 16#u64) = x := (h.hM.next_linkA h.hx hn0).2
    have hxa : Mdb.Desc par x a := by
      rcases h.hM.prev_in_blockA h.hOk hd with e | e
      · rw [hpn] at e; exact absurd e.symm hax
      · rwa [hpn] at e
    have hx1 := h.hI.desc a x hxa
    unfold isPMA isPFA at h0 hx1
    unfold isPFA
    cases hfx : fbA st s x
    · simpa using h0
    · simp only [hfx, Bool.not_true, Bool.and_false, Bool.or_false, Bool.and_true, Bool.or_true] at hx1 ⊢
      simp only [Bool.and_eq_true] at hx1 h0 ⊢
      refine ⟨h0.1, ?_⟩
      revert hx1; split <;> simp_all
  · exact h0

theorem after' (y : U64) (hy : y ∈ (remG x G).flatten) (hn : NxA st s' y ≠ 0#u64) (a : U64)
    (ha : a = y ∨ Mdb.Desc (Mdb.removePar x par) y a)
    (hnd : ¬ Mdb.Desc (Mdb.removePar x par) (NxA st s' y) a) : isPMA st s' a (NxA st s' y) = false := by
  obtain ⟨hy, hyx⟩ := (h.memE y).1 hy
  have ha' : a = y ∨ Mdb.Desc par y a := by
    rcases ha with e | e
    · exact Or.inl e
    · exact Or.inr ((h.descE y a).1 e).2.2
  have hax : a ≠ x := by
    rcases ha with e | e
    · rw [e]; exact hyx
    · exact ((h.descE y a).1 e).2.1
  have ham : a ∈ G.flatten := by
    rcases ha' with e | e
    · rw [e]; exact hy
    · exact (desc_memA h.hOk e).2
  rw [h.hnext y hy hyx] at hn hnd ⊢
  by_cases hyp : L.mem s (wa x 16#u64) ≠ 0#u64 ∧ y = L.mem s (wa x 16#u64)
  · rw [if_pos hyp] at hn hnd ⊢
    obtain ⟨hp0, rfl⟩ := hyp
    have hxl := h.hM.prev_linkA h.hx hp0
    have hN := (h.hM.next_linkA h.hx hn).1
    have hNx : NxA st s x ≠ x := h.hM.next_ne_selfA h.hOk.nodup h.hx hn
    have hnd' : ¬ Mdb.Desc par (NxA st s x) a := fun e => hnd ((h.descE _ a).2 ⟨hNx, hax, e⟩)
    by_cases hxa : Mdb.Desc par x a
    · exact h.pm_false ham hax hN hNx (h.hI.after x h.hx hn a (Or.inr hxa) hnd')
    · have hx0 : x ≠ 0#u64 := h.nz h.hx
      have h1 := h.hI.after (L.mem s (wa x 16#u64)) hxl.1 (by rw [hxl.2]; exact hx0) a ha' (by rw [hxl.2]; exact hxa)
      rw [hxl.2] at h1
      rw [h.pm ham hax hN hNx, if_pos ⟨hn, rfl⟩]
      obtain ⟨ch, hch, A, B, C, he, hxB⟩ := h.hM.stretchA h.hOk hxl.1 ha' hxl.2 hx0 rfl hn
      have hca' : Mdb.CA (srFA st s) a (B ++ NxA st s x :: C) := by
        have := h.hI.chunk ch hch; rw [he] at this; exact Mdb.chunkL_ca this
      cases hc : isPFA (revA st s a) (capA st s a) (capA st s (NxA st s x)) (fbA st s (NxA st s x) || fbA st s x)
      · rfl
      exfalso
      unfold isPFA at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hra, hsN⟩, hbN⟩ := hc
      have hca := ca_srMA hca' (Or.inr hra)
      have hsx : srMA st s a x = true := Mdb.ca_use hca hsN x hxB
      unfold isPMA isPFA at h1
      unfold srMA at hsx
      rw [hra, hsx] at h1
      cases hba : isBadgedA (capA st s a)
      · simp [hba] at h1
      rw [hba] at h1 hbN
      simp only [↓reduceIte, Bool.true_and] at h1 hbN
      have ha0 : badgeA (capA st s a) ≠ 0#u64 := by intro e; simp [e] at h1
      have e0 : (badgeA (capA st s a) == 0#u64) = false := by simpa using ha0
      rw [e0, Bool.false_or] at h1 hbN
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at hbN
      obtain ⟨hbNa, hfN, hfx⟩ := hbN
      rw [hfx] at h1
      simp only [Bool.not_false, Bool.and_true, beq_eq_false_iff_ne] at h1
      have hbx := (sraA_badged hba hsx).1
      have hfN' := h.hI.badges x h.hx hn hbx (by unfold srMA; exact sraA_badged_trans hba hsx hsN)
        (by rw [hbNa]; exact h1) (by rw [hbNa]; exact ha0)
      rw [hfN'] at hfN; cases hfN
  · rw [if_neg hyp] at hn hnd ⊢
    have hw := (h.hM.next_linkA hy hn).1
    have hwx : NxA st s y ≠ x := by
      intro e
      have := (h.hM.next_linkA hy hn).2
      rw [e] at this
      exact hyp ⟨fun e0 => by rw [e0] at this; exact h.nz hy this.symm, this.symm⟩
    have hnd' : ¬ Mdb.Desc par (NxA st s y) a := fun e => hnd ((h.descE _ a).2 ⟨hwx, hax, e⟩)
    exact h.pm_false ham hax hw hwx (h.hI.after y hy hn a ha' hnd')

theorem chunk' (ch' : List U64) (hch' : ch' ∈ remG x G) : Mdb.ChunkL (srFA st s') ch' := by
  rw [remG_eq] at hch'
  unfold Mdb.removeChains at hch'
  obtain ⟨hch', -⟩ := List.mem_filter.1 hch'
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hch'
  letI : BEq U64 := instBEqOfDecidableEq
  have hchm : ∀ z, z ∈ ch → z ∈ G.flatten := fun z hz => List.mem_flatten.2 ⟨_, hch, hz⟩
  have hnd0 : ch.Nodup := (List.nodup_flatten.1 h.hOk.nodup).1 _ hch
  have hne : ∀ z, z ∈ ch.erase x → z ≠ x := fun z hz e => by
    subst e; exact (List.Nodup.not_mem_erase hnd0) hz
  have hm : ∀ z, z ∈ ch.erase x → z ∈ G.flatten := fun z hz => hchm z (List.erase_subset hz)
  have hk : Mdb.ChunkL (srFA st s) (ch.erase x) := by
    by_cases hxc : x ∈ ch
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hxc
      rw [Mdb.erase_mid (Mdb.nodup_mid hnd0).1]
      exact Mdb.chunkL_erase (h.hI.chunk _ hch)
    · rw [Mdb.erase_not_mem' hxc]; exact h.hI.chunk _ hch
  exact Mdb.chunkL_congr hk (fun u hu v hv => srFA_congr (h.sm (hm u hu) (hne u hu) (hm v hv) (hne v hv))
    (by rw [h.hcap u (hm u hu) (hne u hu)]) (h.hrev u (hm u hu) (hne u hu)))

theorem badges' (y : U64) (hy : y ∈ (remG x G).flatten) (hn : NxA st s' y ≠ 0#u64)
    (hbg : isBadgedA (capA st s' y) = true) (hsr : srMA st s' y (NxA st s' y) = true)
    (hbne : badgeA (capA st s' y) ≠ badgeA (capA st s' (NxA st s' y)))
    (hb0 : badgeA (capA st s' (NxA st s' y)) ≠ 0#u64) : fbA st s' (NxA st s' y) = true := by
  obtain ⟨hy, hyx⟩ := (h.memE y).1 hy
  rw [h.hnext y hy hyx] at hn hsr hbne hb0 ⊢
  rw [h.hcap y hy hyx] at hbg hbne
  by_cases hyp : L.mem s (wa x 16#u64) ≠ 0#u64 ∧ y = L.mem s (wa x 16#u64)
  · rw [if_pos hyp] at hn hsr hbne hb0 ⊢
    obtain ⟨hp0, rfl⟩ := hyp
    have hxl := h.hM.prev_linkA h.hx hp0
    have hN := (h.hM.next_linkA h.hx hn).1
    have hNx : NxA st s x ≠ x := h.hM.next_ne_selfA h.hOk.nodup h.hx hn
    rw [h.hcap _ hN hNx] at hbne hb0
    rw [h.sm hy hyx hN hNx] at hsr
    rw [h.hfb _ hN hNx, if_pos ⟨hn, rfl⟩]
    cases hfx : fbA st s x
    · rw [Bool.or_false]
      have hx0 : x ≠ 0#u64 := h.nz h.hx
      obtain ⟨ch, hch, A, B, C, he, hxB⟩ := h.hM.stretchA h.hOk hxl.1 (Or.inl rfl) hxl.2 hx0 rfl hn
      have hca : Mdb.CA (srMA st s) (L.mem s (wa x 16#u64)) (B ++ NxA st s x :: C) := by
        have := h.hI.chunk ch hch; rw [he] at this
        exact ca_srMA (Mdb.chunkL_ca this) (Or.inl (isFrA_of_badged hbg))
      have hsx : srMA st s (L.mem s (wa x 16#u64)) x = true := Mdb.ca_use hca hsr x hxB
      unfold srMA at hsx hsr
      have hbx := (sraA_badged hbg hsx).1
      by_cases hbxN : badgeA (capA st s x) = badgeA (capA st s (NxA st s x))
      · have := h.hI.badges (L.mem s (wa x 16#u64)) hxl.1 (by rw [hxl.2]; exact hx0) hbg (by rw [hxl.2]; exact hsx)
          (by rw [hxl.2, hbxN]; exact hbne) (by rw [hxl.2, hbxN]; exact hb0)
        rw [hxl.2, hfx] at this; cases this
      · exact h.hI.badges x h.hx hn hbx (by unfold srMA; exact sraA_badged_trans hbg hsx hsr) hbxN hb0
    · simp
  · rw [if_neg hyp] at hn hsr hbne hb0 ⊢
    have hw := (h.hM.next_linkA hy hn).1
    have hwx : NxA st s y ≠ x := by
      intro e
      have := (h.hM.next_linkA hy hn).2
      rw [e] at this
      exact hyp ⟨fun e0 => by rw [e0] at this; exact h.nz hy this.symm, this.symm⟩
    rw [h.hcap _ hw hwx] at hbne hb0
    rw [h.sm hy hyx hw hwx] at hsr
    have := h.hI.badges y hy hn hbg hsr hbne hb0
    rw [h.hfb _ hw hwx]
    split
    · simp [this]
    · exact this

theorem utrev' (z : U64) (hz : z ∈ (remG x G).flatten) (hu : isUtA (capA st s' z) = true) :
    revA st s' z = true := by
  obtain ⟨hz, hzx⟩ := (h.memE z).1 hz
  rw [h.hcap z hz hzx] at hu; rw [h.hrev z hz hzx]; exact h.hI.utrev z hz hu

theorem self' (z : U64) (hz : z ∈ (remG x G).flatten) (hzb : isZbA (capA st s' z) = false) :
    srMA st s' z z = true := by
  obtain ⟨hz, hzx⟩ := (h.memE z).1 hz
  rw [h.hcap z hz hzx] at hzb; rw [h.sm hz hzx hz hzx]; exact h.hI.self z hz hzb

/-- **`MdbInvA` after emptying a slot.** -/
theorem inv : MdbInvA st (remG x G) (Mdb.removePar x par) s' :=
  ⟨h.orig', h.desc', h.after', h.chunk', h.badges', h.utrev', h.self'⟩

end EmpCtxA

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
