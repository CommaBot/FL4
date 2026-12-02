/-
P1 (aarch64, A64-P1-MDB wave 2): **insertion preservation of `MdbInvA`**
(x86 counterparts: `Fl4Proofs.P3.MdbInvIns`, `Fl4Proofs.P3.CtlIns`, `Fl4Proofs.P3.VsMakePoolMdb`,
`Fl4Proofs.P3.VsSubMdb`, `Fl4Proofs.P3.UntypedMdb`; l4v source: `CSpace_AI.thy` `valid_mdb` across
`cteInsert`, `should_be_parent_of`).

* **`MdbInvA.sib`** (x86 `MdbInv.sib`): if FL4's parent test from `src` fails for a derived cap, `src` has no
  descendants.
* **`InsCtxA`** / **`InsCtxA.inv`** (Architect ruling F2; x86 `MdbInvIns.InsCtx.inv`): derived cap insertion
  (`cdt::insert_with_cap` / `cdt::insert` in CNode Copy/Mint, TCB, IPC, SetIRQHandler), updating `par` by
  `Function.update par dest (if bI then some src else par src)` (`should_be_parent_of`).
* **`CtlCtxA`** / **`CtlCtxA.inv`** (x86 `CtlIns.CtlCtx.inv`): `IrqControl` issuing a fresh `IrqHandler irq`
  cap (`interrupt::invoke_irq_control`), using freshness from `HandlersActiveA.fresh_sra`.
* **`FreshChildCtxA`** / **`FreshChildCtxA.inv`**: inserting a new child `dest` right after a revocable
  non-badged `src` (`MakePool`, `DeriveSubframe`, `untyped::retype` `insert_new_cap`).

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbInvOpsA
import Fl4ProofsA64.P1.MdbIns
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

namespace W7
namespace R
namespace ST

noncomputable section

/-! ## Shared insertion helpers -/

theorem desc_tail_childA {par : U64 → Option U64} {y x : U64} (h : Mdb.Desc par y x) : ∃ z, par z = some x := by
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 h; exact ⟨b, hb⟩

/-- **The sibling condition** (x86 `MdbInv.sib`): if FL4's parent test from `src` fails for a derived cap,
`src` has no descendants. -/
theorem MdbInvA.sib {G : List (List U64)} {par : U64 → Option U64} {s : S} (hI : MdbInvA st G par s)
    {src : U64} (hsrc : src ∈ G.flatten) (hzb : isZbA (capA st s src) = false) {c : capability.Cap}
    (hsh : shapeA c = shapeA (capA st s src))
    (hbd : badgeA c = badgeA (capA st s src) ∨ badgeA (capA st s src) = 0#u64)
    (hb : isPFA (revA st s src) (capA st s src) c (revFA c (capA st s src)) = false) :
    ∀ y, ¬ Mdb.Desc par y src := by
  intro y hy
  obtain ⟨z, hz⟩ := desc_tail_childA hy
  have hr := hI.orig z src hz
  rw [hr] at hb
  have := isPFA_child (isPFA_self (hI.self src hsrc hzb)) hsh hbd
  rw [hb] at this; cases this

theorem np_desc_iffA {par : U64 → Option U64} {src x : U64} (b : Bool) :
    ((if b then some src else par src) = some x ∨
      ∃ p, (if b then some src else par src) = some p ∧ Mdb.Desc par p x) ↔
      (b = true ∧ x = src) ∨ Mdb.Desc par src x := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, false_or]
    constructor
    · rintro (h | ⟨p, hp, h⟩)
      · exact Relation.TransGen.single h
      · exact Relation.TransGen.head hp h
    · intro h
      obtain ⟨p, hp, h2⟩ := Relation.TransGen.head'_iff.1 h
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h3
      · exact Or.inl hp
      · exact Or.inr ⟨p, hp, h3⟩
  · simp only [↓reduceIte, Option.some.injEq, true_and]
    constructor
    · rintro (rfl | ⟨p, rfl, h⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨src, rfl, h⟩

theorem mem_insG_flat {G : List (List U64)} {src dest z : U64} (hsrc : src ∈ G.flatten) :
    z ∈ (insG src dest G).flatten ↔ z = dest ∨ z ∈ G.flatten := by
  unfold insG
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨ch, hch, rfl⟩, hz⟩
    by_cases hs : src ∈ ch
    · rcases List.mem_cons.1 ((insA_perm hs).mem_iff.1 hz) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ch, hch, h⟩
    · rw [insA_of_not_mem hs] at hz; exact Or.inr ⟨ch, hch, hz⟩
  · rintro (rfl | ⟨ch, hch, hz⟩)
    · obtain ⟨ch, hch, hs⟩ := List.mem_flatten.1 hsrc
      exact ⟨_, ⟨ch, hch, rfl⟩, (insA_perm hs).mem_iff.2 (List.mem_cons_self ..)⟩
    · by_cases hs : src ∈ ch
      · exact ⟨_, ⟨ch, hch, rfl⟩, (insA_perm hs).mem_iff.2 (List.mem_cons_of_mem _ hz)⟩
      · exact ⟨_, ⟨ch, hch, rfl⟩, by rw [insA_of_not_mem hs]; exact hz⟩

private theorem ca_of_falseA {R : U64 → U64 → Bool} {a : U64} :
    ∀ {L : List U64}, (∀ v ∈ L, R a v = false) → Mdb.CA R a L
  | [], _ => trivial
  | v :: L, hf => ⟨fun _ w hw => hf w (List.mem_cons_of_mem v hw),
      ca_of_falseA fun w hw => hf w (List.mem_cons_of_mem v hw)⟩

/-- Ghost parent update for `cdt::insert_with_cap` (`should_be_parent_of`). -/
def insParA (par : U64 → Option U64) (src dest : U64) (b : Bool) : U64 → Option U64 :=
  Function.update par dest (if b then some src else par src)

/-! ## 1. Derived cap insertion (`InsCtxA`, x86 `MdbInvIns.InsCtx`) -/

/-- The situation of a derived-cap insertion (`cdt::insert_with_cap`), at the level of slot contents. -/
structure InsCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
    (G : List (List U64)) (par : U64 → Option U64) (s s' : S) (src dest : U64)
    (c c1 : capability.Cap) : Prop where
  hM : MdbLk st OS G s
  hOk : Mdb.MdbOK par G
  hI : MdbInvA st G par s
  hsrc : src ∈ G.flatten
  hdest : dest ∉ G.flatten
  hnext : ∀ a, (a = dest ∨ a ∈ G.flatten) → NxA st s' a =
    if a = dest then NxA st s src else if a = src then dest else NxA st s a
  hcap : ∀ a, (a = dest ∨ a ∈ G.flatten) → capA st s' a =
    if a = dest then c else if a = src then c1 else capA st s a
  hrev : ∀ a, (a = dest ∨ a ∈ G.flatten) → revA st s' a =
    if a = dest then revFA c (capA st s src) else revA st s a
  hfb : ∀ a, (a = dest ∨ a ∈ G.flatten) → fbA st s' a =
    if a = dest then revFA c (capA st s src) else fbA st s a
  hsh : shapeA c = shapeA (capA st s src)
  hbd : badgeA c = badgeA (capA st s src) ∨ badgeA (capA st s src) = 0#u64
  hsh1 : shapeA c1 = shapeA (capA st s src)
  hbd1 : badgeA c1 = badgeA (capA st s src)
  hut : isUtA (capA st s src) = true → ∀ y, ¬ Mdb.Desc par y src
  hzb : isZbA (capA st s src) = false

namespace InsCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {src dest : U64}
  {c c1 : capability.Cap} (h : InsCtxA st OS G par s s' src dest c c1)
include h

theorem dne {z : U64} (hz : z ∈ G.flatten) : z ≠ dest := fun e => h.hdest (e ▸ hz)
theorem sd : src ≠ dest := h.dne h.hsrc

theorem cz {z : U64} (hz : z ∈ G.flatten) :
    shapeA (capA st s' z) = shapeA (capA st s z) ∧ badgeA (capA st s' z) = badgeA (capA st s z) := by
  rw [h.hcap z (Or.inr hz), if_neg (h.dne hz)]
  by_cases hzs : z = src
  · subst hzs; simp [h.hsh1, h.hbd1]
  · simp [hzs]

theorem rz {z : U64} (hz : z ∈ G.flatten) : revA st s' z = revA st s z := by
  rw [h.hrev z (Or.inr hz), if_neg (h.dne hz)]
theorem fz {z : U64} (hz : z ∈ G.flatten) : fbA st s' z = fbA st s z := by
  rw [h.hfb z (Or.inr hz), if_neg (h.dne hz)]
theorem nz {z : U64} (hz : z ∈ G.flatten) (hzs : z ≠ src) : NxA st s' z = NxA st s z := by
  rw [h.hnext z (Or.inr hz), if_neg (h.dne hz), if_neg hzs]
theorem ns : NxA st s' src = dest := by rw [h.hnext src (Or.inr h.hsrc), if_neg h.sd, if_pos rfl]
theorem nd : NxA st s' dest = NxA st s src := by rw [h.hnext dest (Or.inl rfl), if_pos rfl]
theorem cd : capA st s' dest = c := by rw [h.hcap dest (Or.inl rfl), if_pos rfl]
theorem cs : capA st s' src = c1 := by rw [h.hcap src (Or.inr h.hsrc), if_neg h.sd, if_pos rfl]
theorem rd : revA st s' dest = revFA c (capA st s src) := by rw [h.hrev dest (Or.inl rfl), if_pos rfl]
theorem fd : fbA st s' dest = revFA c (capA st s src) := by rw [h.hfb dest (Or.inl rfl), if_pos rfl]

theorem pm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : isPMA st s' x y = isPMA st s x y := by
  unfold isPMA; rw [h.rz hx, h.fz hy]
  exact isPFA_congr (h.cz hx).1 (h.cz hx).2 (h.cz hy).1 (h.cz hy).2

theorem sm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srMA st s' x y = srMA st s x y := by
  unfold srMA; exact sraA_congr (h.cz hx).1 (h.cz hy).1

theorem sf {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srFA st s' x y = srFA st s x y :=
  srFA_congr (h.sm hx hy) (isFrA_of_shape (h.cz hx).1) (h.rz hx)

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
  rw [h.rz h.hsrc, h.cs, h.cd, h.fd]
  exact isPFA_congr h.hsh1 h.hbd1 rfl rfl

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
      rw [h.rz hx, h.cd, h.fd, isPFA_congr (h.cz hx).1 (h.cz hx).2 rfl rfl]
      exact isPFA_child h0 h.hsh h.hbd

theorem after_dest (hn : NxA st s src ≠ 0#u64) :
    isPFA (revFA c (capA st s src)) c (capA st s (NxA st s src)) (fbA st s (NxA st s src)) = false := by
  cases hrv : revFA c (capA st s src)
  · simp [isPFA]
  rcases revFA_cases h.hsh hrv with ⟨hbc, hbne⟩ | hut'
  · have hs0 : badgeA (capA st s src) = 0#u64 := h.hbd.resolve_left hbne
    have hbs : isBadgedA (capA st s src) = true := by rw [← isBadgedA_of_shape h.hsh]; exact hbc
    have hc0 : badgeA c ≠ 0#u64 := by intro e; exact hbne (by rw [e, hs0])
    unfold isPFA
    by_cases hsr : sraA c (capA st s (NxA st s src)) = true
    · have hsr' : srMA st s src (NxA st s src) = true := by
        unfold srMA; rw [← sraA_congr h.hsh rfl]; exact hsr
      by_cases hbN : badgeA (capA st s (NxA st s src)) = badgeA c
      · have hfN := h.hI.badges src h.hsrc hn hbs hsr' (by rw [hs0, hbN]; exact Ne.symm hc0)
          (by rw [hbN]; exact hc0)
        simp [hfN, hbc, hc0]
      · simp [hbN, hbc, hc0]
    · simp at hsr; simp [hsr]
  · have hus : isUtA (capA st s src) = true := by rw [← isUtA_of_shape h.hsh]; exact hut'
    have ha := h.hI.after src h.hsrc hn src (Or.inl rfl) (h.hut hus _)
    unfold isPMA isPFA at ha
    rw [h.hI.utrev src h.hsrc hus] at ha
    have hnb : isBadgedA (capA st s src) = false := by
      cases e : capA st s src <;> simp_all [isUtA, isBadgedA]
    simp only [Bool.true_and, hnb, Bool.false_eq_true, ↓reduceIte, Bool.and_true] at ha
    unfold isPFA
    rw [sraA_congr h.hsh rfl, ha]; simp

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
      rw [h.rd, h.cd, h.fz hN, isPFA_congr rfl rfl (h.cz hN).1 (h.cz hN).2]
      exact h.after_dest hn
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
      (fun u hu => srFA_congr ?_ (isFrA_of_shape (h.cz (hchm u hu)).1) (h.rz (hchm u hu)))
      ?_ (srFA_of_srMA ?_)
    · unfold srMA; rw [h.cd]; exact sraA_congr (h.cz (hchm u hu)).1 h.hsh
    · cases hfc : isFrA c
      · have hfs : isFrA (capA st s src) = false := by rw [← isFrA_of_shape h.hsh, hfc]
        have hca := ca_srMA (Mdb.chunkL_ca (h.hI.chunk _ hch)) (Or.inl hfs)
        refine Mdb.ca_congr hca (fun v hv => ?_)
        rw [srFA_nf (by rw [h.cd]; exact hfc)]
        unfold srMA; rw [h.cd]; exact sraA_congr h.hsh (h.cz (hchm v (by simp [hv]))).1
      · exact ca_trueA (fun v => by simp [srFA, h.cd, hfc, h.rd, revFA_frame hfc]) B
    · unfold srMA; rw [h.cs, h.cd, sraA_congr h.hsh1 h.hsh]; exact h.hI.self src h.hsrc h.hzb
  · rw [Mdb.insAfter_of_not_mem hsc]
    exact Mdb.chunkL_congr (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))

theorem badges' (y : U64) (hy : y ∈ (insG src dest G).flatten) (hn : NxA st s' y ≠ 0#u64)
    (hbg : isBadgedA (capA st s' y) = true) (hsr : srMA st s' y (NxA st s' y) = true)
    (hbne : badgeA (capA st s' y) ≠ badgeA (capA st s' (NxA st s' y)))
    (hb0 : badgeA (capA st s' (NxA st s' y)) ≠ 0#u64) : fbA st s' (NxA st s' y) = true := by
  rcases (h.memI y).1 hy with hyd | hy
  · rw [hyd] at hn hsr hbne hb0 hbg ⊢
    rw [h.nd] at hn hsr hbne hb0 ⊢
    have hN := h.hM.next_memA h.hsrc hn
    rw [h.cd] at hbg hbne
    unfold srMA at hsr; rw [h.cd] at hsr
    rw [h.fz hN]
    have hbs : isBadgedA (capA st s src) = true := by rw [← isBadgedA_of_shape h.hsh]; exact hbg
    rw [(h.cz hN).2] at hbne hb0
    refine h.hI.badges src h.hsrc hn hbs (by unfold srMA; rw [← sraA_congr h.hsh (h.cz hN).1]; exact hsr) ?_ hb0
    rcases h.hbd with e | e
    · rw [← e]; exact hbne
    · rw [e]; exact Ne.symm hb0
  · by_cases hys : y = src
    · rw [hys] at hn hsr hbne hb0 hbg ⊢
      rw [h.ns] at hn hsr hbne hb0 ⊢
      rw [h.fd]
      rw [h.cs] at hbg hbne
      rw [h.cd] at hbne hb0
      have hbc : isBadgedA c = true := by rw [isBadgedA_of_shape h.hsh, ← isBadgedA_of_shape h.hsh1]; exact hbg
      rw [revFA_badged h.hsh hbc, ← h.hbd1]
      simpa using Ne.symm hbne
    · rw [h.nz hy hys] at hn hsr hbne hb0 ⊢
      have hw := h.hM.next_memA hy hn
      rw [h.fz hw]
      rw [(h.cz hy).2, (h.cz hw).2] at hbne
      rw [(h.cz hw).2] at hb0
      rw [isBadgedA_of_shape (h.cz hy).1] at hbg
      exact h.hI.badges y hy hn hbg (by rw [← h.sm hy hw]; exact hsr) hbne hb0

theorem utrev' (x : U64) (hx : x ∈ (insG src dest G).flatten) (hu : isUtA (capA st s' x) = true) :
    revA st s' x = true := by
  rcases (h.memI x).1 hx with hxd | hx
  · rw [hxd] at hu ⊢; rw [h.rd]; rw [h.cd] at hu; exact revFA_ut hu
  · rw [h.rz hx]; rw [isUtA_of_shape (h.cz hx).1] at hu; exact h.hI.utrev x hx hu

theorem self' (x : U64) (hx : x ∈ (insG src dest G).flatten) (hz : isZbA (capA st s' x) = false) :
    srMA st s' x x = true := by
  rcases (h.memI x).1 hx with hxd | hx
  · rw [hxd]; unfold srMA; rw [h.cd, sraA_congr h.hsh h.hsh]; exact h.hI.self src h.hsrc h.hzb
  · rw [isZbA_of_shape (h.cz hx).1] at hz
    rw [h.sm hx hx]; exact h.hI.self x hx hz

/-- **`MdbInvA` after inserting a derived cap.** -/
theorem inv : MdbInvA st (insG src dest G) (insParA par src dest bI) s' :=
  ⟨h.orig', h.desc', h.after', h.chunk', h.badges', h.utrev', h.self'⟩

end InsCtxA

/-! ## 2. Fresh `IrqHandler` insertion from `IrqControl` (`CtlCtxA`, x86 `CtlIns`) -/

/-- The situation of `invoke_irq_control` inserting a fresh `IrqHandler irq` after `IrqControl`. -/
structure CtlCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
    (G : List (List U64)) (par : U64 → Option U64) (s s' : S) (src dest irq : U64) : Prop where
  hM : MdbLk st OS G s
  hOk : Mdb.MdbOK par G
  hI : MdbInvA st G par s
  hsrc : src ∈ G.flatten
  hdest : dest ∉ G.flatten
  hsrc_c : capA st s src = .IrqControl
  hfr : ∀ y ∈ G.flatten, capA st s y ≠ .IrqHandler irq
  hnext : ∀ a, (a = dest ∨ a ∈ G.flatten) → NxA st s' a =
    if a = dest then NxA st s src else if a = src then dest else NxA st s a
  hcap : ∀ a, (a = dest ∨ a ∈ G.flatten) → capA st s' a =
    if a = dest then .IrqHandler irq else capA st s a
  hrev : ∀ a, (a = dest ∨ a ∈ G.flatten) → revA st s' a =
    if a = dest then true else revA st s a
  hfb : ∀ a, (a = dest ∨ a ∈ G.flatten) → fbA st s' a =
    if a = dest then true else fbA st s a

namespace CtlCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {src dest irq : U64}
  (h : CtlCtxA st OS G par s s' src dest irq)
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
theorem cd : capA st s' dest = .IrqHandler irq := by rw [h.hcap dest (Or.inl rfl), if_pos rfl]
theorem rd : revA st s' dest = true := by rw [h.hrev dest (Or.inl rfl), if_pos rfl]
theorem fd : fbA st s' dest = true := by rw [h.hfb dest (Or.inl rfl), if_pos rfl]

theorem pm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : isPMA st s' x y = isPMA st s x y := by
  unfold isPMA; rw [h.rz hx, h.fz hy, h.cz hx, h.cz hy]
theorem sm {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srMA st s' x y = srMA st s x y := by
  unfold srMA; rw [h.cz hx, h.cz hy]
theorem sf {x y : U64} (hx : x ∈ G.flatten) (hy : y ∈ G.flatten) : srFA st s' x y = srFA st s x y :=
  srFA_congr (h.sm hx hy) (by rw [h.cz hx]) (h.rz hx)

theorem sr_left {a : U64} (ha : a ∈ G.flatten) : srMA st s' a dest = srMA st s a src := by
  unfold srMA; rw [h.cz ha, h.cd, h.hsrc_c, sraA_irqH_right, sraA_irqC_right]
  simp [h.hfr a ha]

theorem sr_right {a : U64} (ha : a ∈ G.flatten) : srMA st s' dest a = false := by
  unfold srMA; rw [h.cd, h.cz ha, sraA_irqH_left]
  simp [h.hfr a ha]

theorem psd : isPMA st s' src dest = revA st s src := by
  unfold isPMA isPFA
  rw [h.rz h.hsrc, h.cz h.hsrc, h.hsrc_c, h.cd]
  have e : sraA .IrqControl (.IrqHandler irq) = true := by
    apply sraA_of_eq; simp [objects.same_region_as]
  simp [e, isBadgedA]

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
theorem memI (z : U64) : z ∈ (insG src dest G).flatten ↔ z = dest ∨ z ∈ G.flatten := mem_insG_flat h.hsrc

/-- **`MdbInvA` after `invoke_irq_control` inserting a fresh `IrqHandler irq` after `IrqControl`.** -/
theorem inv : MdbInvA st (insG src dest G) (insParA par src dest (revA st s src)) s' := by
  set bC := revA st s src
  refine ⟨fun z p hz => ?_, fun x y hd => ?_, fun y hy hn x hx hnd => ?_, fun ch' hch' => ?_,
    fun y hy hn hbg hsr hbne hb0 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · unfold insParA at hz
    by_cases hzd : z = dest
    · subst hzd; rw [Function.update_self] at hz
      cases hb : bC
      · rw [hb] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
        rw [h.rz (h.hOk.par_mem _ _ hz).2]; exact h.hI.orig _ _ hz
      · rw [hb] at hz; have hp : p = src := by simpa using hz.symm
        rw [hp, h.rz h.hsrc]; exact hb
    · rw [Function.update_of_ne hzd] at hz
      rw [h.rz (h.hOk.par_mem _ _ hz).2]; exact h.hI.orig _ _ hz
  · rcases (h.desc bC y x).1 hd with hd | ⟨hyd, ⟨hb, hxs⟩ | hd⟩
    · obtain ⟨h1, h2⟩ := desc_memA h.hOk hd
      rw [h.pm h2 h1]; exact h.hI.desc x y hd
    · rw [hyd, hxs, h.psd]; exact hb
    · rw [hyd]
      have hx := (desc_memA h.hOk hd).2
      have h0 := h.hI.desc x src hd
      have hsrx : srMA st s' x dest = srMA st s x src := h.sr_left hx
      unfold isPMA isPFA at h0 ⊢
      rw [h.rz hx, h.cz hx]
      have hsr0 : sraA (capA st s x) (capA st s src) = true := by
        simp only [Bool.and_eq_true] at h0; exact h0.1.2
      have hnb : isBadgedA (capA st s x) = false := by
        rw [h.hsrc_c, sraA_irqC_right] at hsr0
        have : capA st s x = .IrqControl := by simpa using hsr0
        rw [this]; rfl
      have hsrd : sraA (capA st s x) (capA st s' dest) = true := by
        have := hsrx; unfold srMA at this; rw [h.cz hx] at this; rw [this]; exact hsr0
      simp only [Bool.and_eq_true] at h0
      simp [h0.1.1, hsrd, hnb]
  · rcases (h.memI y).1 hy with hyd | hy
    · rw [hyd] at hn hnd hx ⊢
      rw [h.nd] at hn hnd ⊢
      have hN := h.hM.next_memA h.hsrc hn
      rcases hx with hxd | hx
      · rw [hxd]; unfold isPMA isPFA; have := h.sr_right hN; unfold srMA at this; rw [this]; simp
      · have hx' : x = src ∨ Mdb.Desc par src x := by
          rcases (h.desc bC dest x).1 hx with e | ⟨-, ⟨-, e⟩ | e⟩
          · exact absurd e (h.dest_no_desc x)
          · exact Or.inl e
          · exact Or.inr e
        have hnd' : ¬ Mdb.Desc par (NxA st s src) x := fun e => hnd ((h.desc bC _ x).2 (Or.inl e))
        have hxm : x ∈ G.flatten := by rcases hx' with rfl | e; exact h.hsrc; exact (desc_memA h.hOk e).2
        rw [h.pm hxm hN]; exact h.hI.after src h.hsrc hn x hx' hnd'
    · by_cases hys : y = src
      · rw [hys] at hn hnd hx hy ⊢
        rw [h.ns] at hn hnd ⊢
        rcases hx with hxs | hx
        · rw [hxs] at hnd ⊢
          rw [h.psd]
          cases hb : bC
          · exact hb
          · exact absurd ((h.desc bC dest src).2 (Or.inr ⟨rfl, Or.inl ⟨hb, rfl⟩⟩)) hnd
        · have hx' : Mdb.Desc par src x := ((h.desc bC src x).1 hx).resolve_right (fun e => h.sd e.1)
          exact absurd ((h.desc bC dest x).2 (Or.inr ⟨rfl, Or.inr hx'⟩)) hnd
      · rw [h.nz hy hys] at hn hnd ⊢
        have hw := h.hM.next_memA hy hn
        have hx' : x = y ∨ Mdb.Desc par y x := by
          rcases hx with rfl | e
          · exact Or.inl rfl
          · exact Or.inr (((h.desc bC y x).1 e).resolve_right (fun e => h.dne hy e.1))
        have hnd' : ¬ Mdb.Desc par (NxA st s y) x := fun e => hnd ((h.desc bC _ x).2 (Or.inl e))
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
        (fun u hu => srFA_congr (h.sr_left (hchm u hu)) (by rw [h.cz (hchm u hu)]) (h.rz (hchm u hu)))
        ?_ (srFA_of_srMA ?_)
      · exact ca_of_falseA fun v hv => by
          unfold srFA; rw [h.sr_right (hchm v (by simp [hv])), h.cd]; rfl
      · unfold srMA; rw [h.cz h.hsrc, h.hsrc_c, h.cd]; apply sraA_of_eq; simp [objects.same_region_as]
    · rw [Mdb.insAfter_of_not_mem hsc]
      exact Mdb.chunkL_congr (h.hI.chunk _ hch) (fun u hu v hv => h.sf (hchm u hu) (hchm v hv))
  · rcases (h.memI y).1 hy with rfl | hy
    · rw [h.cd] at hbg; cases hbg
    · by_cases hys : y = src
      · subst hys; rw [h.cz h.hsrc, h.hsrc_c] at hbg; cases hbg
      · rw [h.nz hy hys] at hn hsr hbne hb0 ⊢
        have hw := h.hM.next_memA hy hn
        rw [h.fz hw]; rw [h.cz hy] at hbg hbne; rw [h.cz hw] at hbne hb0
        exact h.hI.badges y hy hn hbg (by rw [← h.sm hy hw]; exact hsr) hbne hb0
  · rcases (h.memI x).1 hx with rfl | hx
    · rw [h.cd] at hu; cases hu
    · rw [h.cz hx] at hu; rw [h.rz hx]; exact h.hI.utrev x hx hu
  · rcases (h.memI x).1 hx with rfl | hx
    · unfold srMA; rw [h.cd, sraA_irqH_left]; simp
    · rw [h.cz hx] at hz; rw [h.sm hx hx]; exact h.hI.self x hx hz

end CtlCtxA

/-! ## 3. Fresh child insertion (`MakePool`, `DeriveSubframe`, `untyped::retype` `insert_new_cap`) -/

/-- Inserting a child `dest` right after a revocable, non-badged `src` (`MakePool`, `DeriveSubframe`,
`insert_new_cap`), where `src` may have its `Untyped` free index updated (`c1` same `shapeA` as `src`). -/
structure FreshChildCtxA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64)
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
  hc_nb : isBadgedA c = false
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

namespace FreshChildCtxA
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S} {src dest : U64}
  {c c1 : capability.Cap} {rv fb : Bool} (h : FreshChildCtxA st OS G par s s' src dest c c1 rv fb)
include h

theorem dne {z : U64} (hz : z ∈ G.flatten) : z ≠ dest := fun e => h.hdest (e ▸ hz)
theorem sd : src ≠ dest := h.dne h.hsrc
theorem cz {z : U64} (hz : z ∈ G.flatten) :
    shapeA (capA st s' z) = shapeA (capA st s z) ∧ badgeA (capA st s' z) = badgeA (capA st s z) := by
  rw [h.hcap z (Or.inr hz), if_neg (h.dne hz)]
  by_cases hzs : z = src
  · subst hzs; simp [h.hsh1, h.hbd1]
  · simp [hzs]
theorem rz {z : U64} (hz : z ∈ G.flatten) : revA st s' z = revA st s z := by
  rw [h.hrev z (Or.inr hz), if_neg (h.dne hz)]
theorem fz {z : U64} (hz : z ∈ G.flatten) : fbA st s' z = fbA st s z := by
  rw [h.hfb z (Or.inr hz), if_neg (h.dne hz)]
theorem nz {z : U64} (hz : z ∈ G.flatten) (hzs : z ≠ src) : NxA st s' z = NxA st s z := by
  rw [h.hnext z (Or.inr hz), if_neg (h.dne hz), if_neg hzs]
theorem ns : NxA st s' src = dest := by rw [h.hnext src (Or.inr h.hsrc), if_neg h.sd, if_pos rfl]
theorem nd : NxA st s' dest = NxA st s src := by rw [h.hnext dest (Or.inl rfl), if_pos rfl]
theorem cd : capA st s' dest = c := by rw [h.hcap dest (Or.inl rfl), if_pos rfl]
theorem cs : capA st s' src = c1 := by rw [h.hcap src (Or.inr h.hsrc), if_neg h.sd, if_pos rfl]
theorem rd : revA st s' dest = rv := by rw [h.hrev dest (Or.inl rfl), if_pos rfl]
theorem fd : fbA st s' dest = fb := by rw [h.hfb dest (Or.inl rfl), if_pos rfl]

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

/-- **`MdbInvA` after inserting a fresh child (`MakePool`, `DeriveSubframe`, `retype`).** -/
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
    · rw [h.cd] at hbg; rw [h.hc_nb] at hbg; cases hbg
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

end FreshChildCtxA

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
