/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **J9 (`UnmPtSpecA`) across one leaf write** into a reachable
Stage-1 table `p` of positive depth.

* **`vsReach_bridgeA`**: two P1 VSpace typings of one state (pools included) agree on reach, tables and depths. It
  carries the record's reach (`recReach_pathA`) over to J7's typing.
* **`UnmPtSpecA.ofLeafWrA`**: no unmapped object's word is the written word and no unmapped spec object is `p`'s:
  a `PageTable` by the caller's `hJ` (J7 `VsLk.unmR1`), a root `Pml4` by depth, Stage-2 roots by `S2PgE`, high windows
  by `VsRelA.ytb`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmFrUnmMA
import Fl4ProofsA64.P3.Stage3VsLeafA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem vsReach_bridgeA {s : S} {kb : U64} {P1 P2 T1 T2 : Set U64} {L1 L2 : U64 → Nat}
    (h1 : VsTyR st kb P1 ∅ T1 L1 s) (h2 : VsTyR st kb P2 ∅ T2 L2 s) (hs : P1 ⊆ P2) {t : U64}
    (r : VsReach st P1 ∅ L1 s t) : VsReach st P2 ∅ L2 s t ∧ t ∈ T1 ∧ t ∈ T2 ∧ L2 t = L1 t := by
  induction r with
  | hr h => exact absurd h (Set.notMem_empty _)
  | @root0 p o hp ho h8 hne h0 =>
    obtain ⟨a, b⟩ := (h1.pool p hp o ho h8 hne).1 h0
    obtain ⟨c, d⟩ := (h2.pool p (hs hp) o ho h8 hne).1 h0
    exact ⟨VsReach.root0 (hs hp) ho h8 hne h0, a, c, d.trans b.symm⟩
  | @root2 p o hp ho h8 h' =>
    have hne : L.mem s (wa p o) ≠ 0#u64 := fun e => by rw [e] at h'; exact absurd h' (by decide)
    obtain ⟨a, b⟩ := (h1.pool p hp o ho h8 hne).2 h'
    obtain ⟨c, d⟩ := (h2.pool p (hs hp) o ho h8 hne).2 h'
    exact ⟨VsReach.root2 (hs hp) ho h8 h', a, c, d.trans b.symm⟩
  | @step q o r hl ho h8 h3 ih =>
    obtain ⟨r2, t1, t2, e⟩ := ih
    have hl2 : L2 q < 3 := by omega
    obtain ⟨a, b⟩ := h1.desc q t1 r hl o ho h8 h3
    obtain ⟨c, d⟩ := h2.desc q t2 r2 hl2 o ho h8 h3
    exact ⟨VsReach.step r2 hl2 ho h8 h3, a, c, by rw [d, b, e]⟩

/-- Entries of two distinct 4096-aligned tables are distinct words. -/
theorem peAF_ne_tabA {p q i j : U64} (hp : p.val % 4096 = 0) (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (hj : j.val < 512) (h : q ≠ p) : peAF q j ≠ peAF p i := fun e => by
  have hv := congrArg UScalar.val e
  unfold peAF at hv
  rw [wa_valm, wa_valm, wm8_valA hi, wm8_valA hj] at hv
  have h1 := q.bv.isLt
  have h2 := p.bv.isLt
  have h3 : q.val = q.bv.toNat := rfl
  have h4 : p.val = p.bv.toNat := rfl
  have h5 : q.val ≠ p.val := fun e => h (UScalar.eq_of_val_eq e)
  simp only [Nat.reducePow] at hv h1 h2
  omega

/-- **J9 across one leaf write** (module docstring). -/
theorem UnmPtSpecA.ofLeafWrA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {Pt : Set U64} {p i : U64} (hp : p.val % 4096 = 0) (hi : i.val < 512)
    (hpS : p ∈ Z.S1) (hlv : 0 < Z.Lv p) (hS2 : p ∉ S2PgE Z.X Z.T2)
    (hytb : ∀ y ∈ Z.Y, wa y 4096#u64 ∉ Z.S1) (hyal : ∀ y ∈ Z.Y, 8192 ∣ y.val) (hxal : ∀ r ∈ Z.X, 8192 ∣ r.val)
    (hS1al : ∀ q ∈ Z.S1, q.val % 4096 = 0)
    (hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s u))
    (hJ : ∀ u ∈ OS, ∀ q a v, capA st s u = .PageTable q false a v → q ≠ p ∧ q.val % 4096 = 0)
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
      capA st s u = c)
    (hword : ∀ q ∈ Pt, ∀ j : U64, j.val < 512 → peAF q j ≠ peAF p i → L.mem s' (peAF q j) = L.mem s (peAF q j))
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt) (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hset : ∀ q ao, q ≠ specPtr p → σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    (hpk : ∃ tp, σ.kheap (specPtr p) = some (.archObj (.pageTable tp)))
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have al8 : ∀ y : U64, 8192 ∣ y.val → y.val % 4096 = 0 ∧ (wa y 4096#u64).val % 4096 = 0 := fun y hy => by
    have h1 := y.bv.isLt
    have h2 : y.val = y.bv.toNat := rfl
    have h3 : (4096#u64 : U64).val = 4096 := rfl
    rw [wa_valm, h3]
    simp only [Nat.reducePow] at h1 ⊢
    omega
  have words : ∀ q ∈ Pt, q.val % 4096 = 0 → q ≠ p → ∀ j : U64, j.val < 512 →
      L.mem s' (peAF q j) = L.mem s (peAF q j) :=
    fun q hq ha ne j hj => hword q hq j hj (peAF_ne_tabA hp ha hi hj ne)
  have ne_sp : ∀ q, q ≠ p → specPtr q ≠ specPtr p := fun q hn e => hn (specPtr_inj e)
  have tab : ∀ ty q, q ∈ Pt → q.val % 4096 = 0 → q ≠ p → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q :=
    fun ty q hq ha ne h => by
      obtain ⟨t, k1, k2, k3⟩ := h.spec
      exact ⟨fun j hj => by rw [words q hq ha ne j hj]; exact h.inv j hj,
        ⟨t, hset _ _ (ne_sp q ne) k1, k2, k3⟩, h.off.of_ksA hk hcpu⟩
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    obtain ⟨ne, ha⟩ := hJ u hu q asid va o
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) ha ne (h.pt u hu q asid va o)
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have hq := (hobj u hu).2.2.2.1 q false asid o
    have ne : q ≠ p := fun e => by rw [e] at hq; omega
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (hS1al q hq.1) ne (h.vs u hu q asid o)
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have hqX := (hobj u hu).2.1 q 0#u64 false asid va o
    obtain ⟨a0, a1⟩ := al8 q (hxal q hqX)
    have n0 : q ≠ p := fun e => hS2 (Or.inr ⟨q, hqX, Or.inl e.symm⟩)
    have n1 : wa q 4096#u64 ≠ p := fun e => hS2 (Or.inr ⟨q, hqX, Or.inr e.symm⟩)
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, es, hset _ _ (ne_sp q n0) k1, k2⟩
    by_cases hlo : j.val < 512
    · rw [words q l0 a0 n0 j hlo]; exact h0.inv j hj
    · obtain ⟨j', hj', ej⟩ := peAF_hiA q j (by omega) hj
      have := h0.inv j hj
      rw [ej] at this ⊢
      rw [words _ l1 a1 n1 j' hj']; exact this
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have hqY := (hobj u hu).2.2.1 q false asid o
    obtain ⟨a0, a1⟩ := al8 q (hyal q hqY)
    have n1 : wa q 4096#u64 ≠ p := fun e => hytb q hqY (e ▸ hpS)
    have n0 : specPtr q ≠ specPtr p := fun e => by
      obtain ⟨l, k1, -⟩ := (h.hv u hu q asid o).spec
      obtain ⟨tp, kp⟩ := hpk
      rw [e, kp] at k1
      cases k1
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, l, hset _ _ n0 k1, k2⟩
    rw [words _ l1 a1 n1 j hj]; exact h0.inv j hj

end

end

end Fl4ProofsA64.P3
