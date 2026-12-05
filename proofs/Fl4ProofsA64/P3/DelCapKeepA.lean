/-
P3 (AArch64, delete hooks E4): **the cap-reading fields of the per-step record across the loop's slot steps**.

The deletion loop's three slot steps change the `OS` caps in two shapes:

* **`CapFromA OS s s'`** (every cap after is null, a zombie, or a cap some `OS` slot held before): the emptying
  (`CapFromA.of_empty`), the zombie write (`CapFromA.of_zombie`) and the swap (`CapFromA.of_swap`). Every field that
  only asks something of the untyped, frame, page-table, pool or window caps present is kept: `UtFreeA` shrinks
  (`UtFreeA.fromA`), so `ObjAllocA`, `IdleAnchorOffA`, `UtBlk39A`, `SpecFreeA.heap`, `SpecZeroFreeA`; `DevFrDisjA`,
  `SchedPageA` / `BufOffA`.
* **`CapToA OS s s'`** (every cap before is still held by some `OS` slot after, the swap: `CapToA.of_swap`): `DeadA`
  is kept backwards (`DeadA.backA`), so every `DeadExtA` clause.
  (Typed namers, contract §35.)

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelSlotWA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- Every `OS` cap after is null, a zombie, or a cap some `OS` slot held before. -/
def CapFromA (OS : Set U64) (s s' : S) : Prop :=
  ∀ y ∈ OS, capA st s' y = .Null ∨ IsZombieA (capA st s' y) ∨ ∃ z ∈ OS, capA st s' y = capA st s z

variable (st) in
/-- Every `OS` cap before is held by some `OS` slot after. -/
def CapToA (OS : Set U64) (s s' : S) : Prop :=
  ∀ z ∈ OS, ∃ y ∈ OS, capA st s' y = capA st s z

variable {OS : Set U64} {s s' : S}

/-- A non-null, non-zombie cap after comes from a slot before. -/
theorem CapFromA.src (h : CapFromA st OS s s') {y : U64} (hy : y ∈ OS) {c : capability.Cap}
    (e : capA st s' y = c) (hn : c ≠ .Null) (hz : ¬ IsZombieA c) : ∃ z ∈ OS, capA st s z = c := by
  rcases h y hy with h0 | h0 | ⟨z, hz', ez⟩
  · exact absurd (e.symm.trans h0) hn
  · rw [e] at h0; exact absurd h0 hz
  · exact ⟨z, hz', ez.symm.trans e⟩

theorem not_zombie_untypedA (q b fi : U64) (d : Bool) : ¬ IsZombieA (.Untyped q b fi d) := by
  rintro ⟨_, _, _, h⟩; cases h

/-- The emptying of `x`. -/
theorem CapFromA.of_empty {x : U64} (h0 : capA st s' x = .Null)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) : CapFromA st OS s s' := fun y hy => by
  by_cases e : y = x
  · subst e; exact Or.inl h0
  · exact Or.inr (Or.inr ⟨y, hy, hcap y hy e⟩)

/-- The zombie write at `x`. -/
theorem CapFromA.of_zombie {x p zt n : U64} (h0 : capA st s' x = .Zombie p zt n)
    (hcap : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) : CapFromA st OS s s' := fun y hy => by
  by_cases e : y = x
  · subst e; exact Or.inr (Or.inl ⟨p, zt, n, h0⟩)
  · exact Or.inr (Or.inr ⟨y, hy, hcap y hy e⟩)

/-- The swap of `x` and `p`. -/
theorem CapFromA.of_swap {x p : U64} (hx : x ∈ OS) (hp : p ∈ OS)
    (hcap : ∀ y ∈ OS, capA st s' y = if y = x then capA st s p else if y = p then capA st s x else capA st s y) :
    CapFromA st OS s s' := fun y hy => by
  refine Or.inr (Or.inr ?_)
  rw [hcap y hy]
  split_ifs
  · exact ⟨p, hp, rfl⟩
  · exact ⟨x, hx, rfl⟩
  · exact ⟨y, hy, rfl⟩

theorem CapToA.of_swap {x p : U64} (hx : x ∈ OS) (hp : p ∈ OS)
    (hcap : ∀ y ∈ OS, capA st s' y = if y = x then capA st s p else if y = p then capA st s x else capA st s y) :
    CapToA st OS s s' := fun z hz => by
  by_cases e1 : z = x
  · subst e1
    refine ⟨p, hp, ?_⟩
    rw [hcap p hp]
    by_cases e2 : p = z
    · subst e2; simp
    · simp [e2]
  · by_cases e2 : z = p
    · subst e2
      exact ⟨x, hx, by rw [hcap x hx]; simp⟩
    · exact ⟨z, hz, by rw [hcap z hz]; simp [e1, e2]⟩

/-! ## Forward fields -/

theorem CapFromA.untyped (h : CapFromA st OS s s') {y : U64} (hy : y ∈ OS) {q b fi : U64} {d : Bool}
    (e : capA st s' y = .Untyped q b fi d) : ∃ z ∈ OS, capA st s z = .Untyped q b fi d :=
  h.src hy e (by intro h'; cases h') (not_zombie_untypedA q b fi d)

theorem UtFreeA.fromA (h : CapFromA st OS s s') {dev : Bool → Prop} {a : Nat} (hf : UtFreeA st OS s' dev a) :
    UtFreeA st OS s dev a := by
  obtain ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩ := hf
  obtain ⟨z, hz, ez⟩ := h.untyped hu hc
  exact ⟨z, hz, q, b, fi, d, ez, hd, h1, h2⟩

theorem ObjAllocA.fromA {Z Z' : XSetsA} {H : Heap} (h : CapFromA st OS s s')
    (hJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes)
    (o : ObjAllocA (st := st) Z H OS s) : ObjAllocA (st := st) Z' H OS s' := by
  intro p bytes hp u hu q b fi d hc
  obtain ⟨z, hz, ez⟩ := h.untyped hu hc
  exact o p bytes (hJ p bytes hp) z hz q b fi d ez

/-- **`DevUtOffA` across a step whose untyped caps all come from before** (D1b-4). -/
theorem DevUtOffA.fromA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat} (h : CapFromA st OS s s')
    (hk : L.ksb s' = L.ksb s) (eJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes)
    (eC : Z'.Cs = Z.Cs) (o : DevUtOffA st Z H OS ia ie s) : DevUtOffA st Z' H OS ia ie s' := by
  refine ⟨fun u hu q b fi hc p bytes hj => ?_, fun u hu q b fi hc => ?_, fun u hu q b fi hc => ?_,
    fun u hu q b fi hc v hv q' b' fi' hc' => ?_⟩
  · obtain ⟨z, hz, ez⟩ := h.untyped hu hc
    exact o.obj z hz q b fi ez p bytes (eJ p bytes hj)
  · obtain ⟨z, hz, ez⟩ := h.untyped hu hc
    have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
    have r := o.ks z hz q b fi ez
    unfold RegionOffNodes at r ⊢
    rw [eC, hk]
    exact ⟨fun c hcs => by rw [hnb c]; exact r.1 c hcs, r.2⟩
  · obtain ⟨z, hz, ez⟩ := h.untyped hu hc
    exact o.idle z hz q b fi ez
  · obtain ⟨z, hz, ez⟩ := h.untyped hu hc
    obtain ⟨z', hz', ez'⟩ := h.untyped hv hc'
    exact o.sep z hz q b fi ez z' hz' q' b' fi' ez'

/-- `UtZombieA` across a step whose zombies all come from before. -/
theorem UtZombieA.ofSrcA (h : UtZombieA st OS s)
    (src : ∀ u ∈ OS, ∀ p t n, capA st s' u = .Zombie p t n → ∃ w ∈ OS, capA st s w = .Zombie p t n) :
    UtZombieA st OS s' := fun u hu p t n e => by
  obtain ⟨w, hw, ew⟩ := src u hu p t n e
  exact h w hw p t n ew

theorem IdleAnchorOffA.fromA (h : CapFromA st OS s s') (o : IdleAnchorOffA (st := st) OS s) :
    IdleAnchorOffA (st := st) OS s' := by
  intro u hu q b fi d hc
  obtain ⟨z, hz, ez⟩ := h.untyped hu hc
  exact o z hz q b fi d ez

theorem UtBlk39A.fromA (h : CapFromA st OS s s') (o : UtBlk39A st OS s) : UtBlk39A st OS s' := by
  intro u hu q b fi d hc
  obtain ⟨z, hz, ez⟩ := h.untyped hu hc
  exact o z hz q b fi d ez

/-- `SpecFreeA`'s heap clause across a slot-only spec step. -/
theorem SpecFreeA.heapFromA {σ σ' : Fl4SpecA64.State Unit} (h : CapFromA st OS s s') (HS : SpecSlotA σ σ')
    (o : SpecFreeA st OS s σ) :
    ∀ p : U64, UtFreeA st OS s' (fun _ => True) p.val → σ'.kheap (specPtr p) = none := by
  intro p hf
  have h0 := o.heap p (UtFreeA.fromA h hf)
  rcases HS.kh (specPtr p) with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
  · rw [e]; exact h0
  · rw [h0] at e1; cases e1
  · rw [h0] at e1; cases e1

theorem SpecZeroFreeA.fromA {σ σ' : Fl4SpecA64.State Unit} (h : CapFromA st OS s s')
    (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (o : SpecZeroFreeA st OS s σ) :
    SpecZeroFreeA st OS s' σ' := fun x hx => by
  rw [hm]; exact o x (UtFreeA.fromA h hx)

theorem DevFrDisjA.fromA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} (h : CapFromA st OS s s')
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (o : DevFrDisjA st H OS s σ) : DevFrDisjA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc k hk
  obtain ⟨z, hz, ez⟩ := h.src hy hc (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
  obtain ⟨h1, dev, pg, h2⟩ := o z hz p size rights mapped ept asid va ez k hk
  exact ⟨h1, dev, pg, dp _ _ _ h2⟩

/-- A page `SchedPageA` names after is one it named before. -/
theorem SchedPageA.fromA {Z Z' : XSetsA} (h : CapFromA st OS s s') (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1)
    (e3 : Z'.T2 = Z.T2) (e4 : Z'.X = Z.X) (e5 : Z'.Y = Z.Y) {p : U64} (hp : SchedPageA st Z' OS s' p) :
    SchedPageA st Z OS s p := by
  unfold SchedPageA at hp ⊢
  rw [e1, e2, e3, e4, e5] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    have nz : ∀ {c : capability.Cap}, capA st s' u = c → (c ≠ .Null) → ¬ IsZombieA c →
        ∃ z ∈ OS, capA st s z = c := fun e hn hz => h.src hu e hn hz
    rcases hp with ⟨m, a, v, e⟩ | ⟨m, a, e⟩ | ⟨a, v, e⟩ | ⟨q, a, v, e, ep⟩ | ⟨y, a, e, ep⟩
    · obtain ⟨z, hz, ez⟩ := nz e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, Or.inl ⟨m, a, v, ez⟩⟩
    · obtain ⟨z, hz, ez⟩ := nz e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, Or.inr (Or.inl ⟨m, a, ez⟩)⟩
    · obtain ⟨z, hz, ez⟩ := nz e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, Or.inr (Or.inr (Or.inl ⟨a, v, ez⟩))⟩
    · obtain ⟨z, hz, ez⟩ := nz e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, v, ez, ep⟩)))⟩
    · obtain ⟨z, hz, ez⟩ := nz e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
      exact ⟨z, hz, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, ez, ep⟩)))⟩

theorem BufOffA.fromA {Z Z' : XSetsA} {Bf : Set (U64 × Fl4SpecA64.Word)} (h : CapFromA st OS s s')
    (hk : L.ksb s' = L.ksb s) (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1) (e3 : Z'.T2 = Z.T2) (e4 : Z'.X = Z.X)
    (e5 : Z'.Y = Z.Y) (e6 : Z'.V = Z.V) (o : BufOffA st Z OS s Bf)
    (pin : ∀ bp ∈ Bf, BufPinA st Z'.T OS s' bp.1) : BufOffA st Z' OS s' Bf :=
  ⟨o.os, fun b hb => by rw [e1, e2, e5, hk]; exact o.vs b hb,
    fun b hb p hp => o.page b hb p (SchedPageA.fromA h e1 e2 e3 e4 e5 hp),
    fun b hb => by rw [e6]; exact o.vcw b hb, pin⟩

/-! ## Backward fields -/

/-- An object no cap names after was named by no cap before (every cap before is still held). -/
theorem DeadA.backA (h : CapToA st OS s s') {k : DKindA} {p : U64} (hd : DeadA st OS k s' p) :
    DeadA st OS k s p := by
  intro u hu hn
  obtain ⟨y, hy, ey⟩ := h u hu
  exact hd y hy (by rw [ey]; exact hn)

end

end

end Fl4ProofsA64.P3
