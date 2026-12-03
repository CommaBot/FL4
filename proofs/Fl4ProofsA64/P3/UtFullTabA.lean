/-
P3 (aarch64, A64-P3 Untyped, full-record post, part C): **the relation footprint after a creation, and the table
clauses `tabS1` / `tabExt`, and `unmPt`.** A footprint word of the grown sets is an old footprint word or one of the new objects'
words `N` (`utRt_footSplitA`); a table then stays off the footprint if it is off both. Which words are new is a
hypothesis, discharged at the assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullDeadA
import Fl4ProofsA64.P3.UtRtJ7A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The new objects' footprint words** `N` against the grown sets `Z'`. -/
structure UtFootNewA (Z Z' : XSetsA) (N : U64 → Prop) : Prop where
  slot : ∀ y, SlotWA Z'.th y → SlotWA Z.th y ∨ ∀ w, (w = y ∨ w = wa y 8#u64 ∨ w = wa y 16#u64 ∨ w = wa y 24#u64) → N w
  cs : Z'.Cs = Z.Cs
  pp : Z'.Pp = Z.Pp
  t2 : Z'.T2 = Z.T2
  tcb : ∀ t ∈ Z'.T, t ∈ Z.T ∨ ∀ w, (w = stA t ∨ w = scA t ∨ w = affA t ∨ w = wa t 3664#u64 ∨ w = runVcpuA t ∨
    w = prioA t ∨ w = domA t) → N w
  sc : ∀ c ∈ Z'.C, c ∈ Z.C ∨ ∀ w, (w = wa c 24#u64 ∨ w = wa c 72#u64) → N w
  vcpu : ∀ v ∈ Z'.V, v ∈ Z.V ∨ ∀ w, (w = v ∨ w = wa v 24#u64) → N w
  s1 : ∀ p ∈ Z'.S1, p ∈ Z.S1 ∨ ∀ i : U64, i.val < 512 → N (peAF p i)
  y : ∀ y ∈ Z'.Y, y ∈ Z.Y ∨ ((∀ i : U64, i.val < 512 → N (peAF (wa y 4096#u64) i)) ∧ N (peAF y 511#u64) ∧
    ∀ i : U64, i.val < 256 → N (peAF y i))
  x : ∀ r ∈ Z'.X, r ∈ Z.X ∨ ∀ i : U64, i.val < 512 → N (peAF r i) ∧ N (peAF (wa r 4096#u64) i)

theorem utRt_footSplitA {Z Z' : XSetsA} {N : U64 → Prop} {s s' : S} (F : UtFootNewA Z Z' N)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) {w : U64} (h : FootA (L := L) Z' s' w) :
    FootA (L := L) Z s w ∨ N w := by
  have na : ∀ c o, L.nodeAt s' c o = L.nodeAt s c o := fun c o => nodeAt_ksb hks c o
  cases h with
  | slot y w hy hw =>
    rcases F.slot y hy with old | new
    · exact Or.inl (.slot y w old hw)
    · exact Or.inr (new w hw)
  | nslot w h =>
    have O : FootNA (L := L) Z s w → FootA (L := L) Z s w ∨ N w := fun k => Or.inl (.nslot w k)
    cases h with
    | node c w hc hw =>
      simp only [na] at hw
      exact O (.node c w (F.cs ▸ hc) hw)
    | cur w hw =>
      simp only [na, hcpu] at hw
      exact O (.cur w hw)
    | tcb t w ht hw =>
      rcases F.tcb t ht with old | new
      · exact O (.tcb t w old hw)
      · refine Or.inr (new w ?_)
        rcases hw with e | e | e | e | e <;> simp [e]
    | sc c hc =>
      rcases F.sc c hc with old | new
      · exact O (.sc c old)
      · exact Or.inr (new _ (Or.inl rfl))
    | vcpu v w hv hw =>
      rcases F.vcpu v hv with old | new
      · exact O (.vcpu v w old hw)
      · exact Or.inr (new w hw)
    | irq i hi =>
      rw [hks]
      exact Or.inl (.nslot _ (.irq i hi))
    | cur2 w hw =>
      simp only [na, hcpu] at hw
      exact O (.cur2 w hw)
    | glob w hw =>
      rw [hks] at hw
      exact O (.glob w hw)
    | tcb2 t w ht hw =>
      rcases F.tcb t ht with old | new
      · exact O (.tcb2 t w old hw)
      · refine Or.inr (new w ?_)
        rcases hw with e | e <;> simp [e]
    | sc2 c hc =>
      rcases F.sc c hc with old | new
      · exact O (.sc2 c old)
      · exact Or.inr (new _ (Or.inr rfl))
    | vs w hw =>
      rw [hks, F.pp] at hw
      cases hw with
      | asid hi h => exact O (.vs _ (.asid hi h))
      | pool p lo hp h => exact O (.vs _ (.pool p lo hp h))
      | pt p i hp h =>
        rcases F.s1 p hp with old | new
        · exact O (.vs _ (.pt p i old h))
        · exact Or.inr (new i h)
      | high y i hy h =>
        rcases F.y y hy with old | new
        · exact O (.vs _ (.high y i old h))
        · exact Or.inr (new.1 i h)
    | ext w hw =>
      rw [F.t2] at hw
      cases hw with
      | s2lo r i hr hi =>
        rcases F.x r hr with old | new
        · exact O (.ext _ (.s2lo r i old hi))
        · exact Or.inr (new i hi).1
      | s2hi r i hr hi =>
        rcases F.x r hr with old | new
        · exact O (.ext _ (.s2hi r i old hi))
        · exact Or.inr (new i hi).2
      | s2pt t i ht hi => exact O (.ext _ (.s2pt t i ht hi))
      | wl0 y hy =>
        rcases F.y y hy with old | new
        · exact O (.ext _ (.wl0 y old))
        · exact Or.inr new.2.1
      | wlo y i hy hi =>
        rcases F.y y hy with old | new
        · exact O (.ext _ (.wlo y i old hi))
        · exact Or.inr (new.2.2 i hi)

/-- A Stage-1 table of the grown sets is off their footprint: it is off the old one (`hold`: old tables by `tabS1`,
new ones by the clear window), off the new words (`hN`) and names no related object (`hobj`). -/
theorem utRt_tabOffA {Z Z' : XSetsA} {N : U64 → Prop} {m' : McState} {s s' : S} {p : U64}
    (F : UtFootNewA { Z with S1 := ∅ } { Z' with S1 := ∅ } N) (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hold : ∀ i : U64, i.val < 512 → ¬ FootA (L := L) { Z with S1 := ∅ } s (peAF p i))
    (hN : ∀ i : U64, i.val < 512 → ¬ N (peAF p i))
    (hobj : ∀ q, RelPA { Z' with S1 := ∅ } m' q → q ≠ specPtr p) : TabOffA (L := L) Z' m' s' p :=
  ⟨fun i hi k => (utRt_footSplitA F hks hcpu k).elim (hold i hi) (hN i hi), hobj⟩

theorem utRt_extTabOffA {Z Z' : XSetsA} {N : U64 → Prop} {m' : McState} {s s' : S}
    (F : UtFootNewA (extZA Z) (extZA Z') N) (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hold : ∀ q, (q ∈ S2PgE Z'.X Z'.T2 ∨ ∃ y ∈ Z'.Y, q = wa y 4096#u64) → ∀ i : U64, i.val < 512 →
      ¬ FootA (L := L) (extZA Z) s (peAF q i))
    (hN : ∀ q, (q ∈ S2PgE Z'.X Z'.T2 ∨ ∃ y ∈ Z'.Y, q = wa y 4096#u64) → ∀ i : U64, i.val < 512 → ¬ N (peAF q i))
    (hobj : ∀ p, (p ∈ Z'.X ∨ p ∈ Z'.Y ∨ p ∈ Z'.T2) → ¬ RelPA (extZA Z') m' (specPtr p)) :
    ExtTabOffA (L := L) Z' m' s' :=
  ⟨fun q hq i hi k => (utRt_footSplitA F hks hcpu k).elim (hold q hq i hi) (hN q hq i hi), hobj⟩

/-- `unmPt`. `hk…`: an old unmapped table stays unmapped under the creation (its words, spec object and footprint
placement are kept); `hn…`: a new one is unmapped (zeroed words, fresh spec object, off the grown footprint). -/
theorem utRt_unmPtA {Z Z' : XSetsA} {OS OS' : Set U64} {s s' : S} {m m' : McState} {σ σ' : State Unit}
    {x p sb nt us aligned : U64} {win : Nat} (h : UnmPtSpecA st Z m OS s σ)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) (hn : nt.val < 15)
    (hkT : ∀ u ∈ OS, ∀ q asid va, capA st s u = .PageTable q false asid va → capA st s' u = capA st s u →
      UnmTabA st Z m s σ .normalPtT q → UnmTabA st Z' m' s' σ' .normalPtT q)
    (hkP : ∀ u ∈ OS, ∀ q asid, capA st s u = .Pml4 q false asid → capA st s' u = capA st s u →
      UnmTabA st Z m s σ .vsRootPtT q → UnmTabA st Z' m' s' σ' .vsRootPtT q)
    (hkS : ∀ u ∈ OS, ∀ q asid va, capA st s u = .Ept q 0#u64 false asid va → capA st s' u = capA st s u →
      UnmS2RootA st s σ q → UnmS2RootA st s' σ' q)
    (hkH : ∀ u ∈ OS, ∀ q asid, capA st s u = .HighVSpace q false asid → capA st s' u = capA st s u →
      UnmHiRootA st s σ q → UnmHiRootA st s' σ' q)
    (hnT : nt.val = 11 → ∀ j < win, UnmTabA st Z' m' s' σ' .normalPtT (bjA aligned (zA nt.val us) j))
    (hnP : nt.val = 8 → ∀ j < win, UnmTabA st Z' m' s' σ' .vsRootPtT (bjA aligned (zA nt.val us) j))
    (hnS : nt.val = 13 → ∀ j < win, UnmS2RootA st s' σ' (bjA aligned (zA nt.val us) j))
    (hnH : nt.val = 14 → ∀ j < win, UnmHiRootA st s' σ' (bjA aligned (zA nt.val us) j)) :
    UnmPtSpecA st Z' m' OS' s' σ' := by
  refine ⟨fun u hu q asid va e => ?_, fun u hu q asid e => ?_, fun u hu q asid va e => ?_,
    fun u hu q asid e => ?_⟩
  · rcases F u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · have e0 := k.symm.trans e
      exact hkT u uo q asid va e0 k (h.pt u uo q asid va e0)
    · rw [k] at e; cases e
    · obtain ⟨h0, rfl⟩ := (utNewCap_schedA hn _ _ _).1 _ _ _ _ (k.symm.trans e)
      exact hnT h0 j hj
    · rw [k] at e; cases e
  · rcases F u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · have e0 := k.symm.trans e
      exact hkP u uo q asid e0 k (h.vs u uo q asid e0)
    · rw [k] at e; cases e
    · obtain ⟨h0, rfl⟩ := (utNewCap_schedA hn _ _ _).2.1 _ _ _ (k.symm.trans e)
      exact hnP h0 j hj
    · rw [k] at e; cases e
  · rcases F u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · have e0 := k.symm.trans e
      exact hkS u uo q asid va e0 k (h.s2 u uo q asid va e0)
    · rw [k] at e; cases e
    · obtain ⟨h0, rfl⟩ := (utNewCap_schedA hn _ _ _).2.2.1 _ _ _ _ _ (k.symm.trans e)
      exact hnS h0 j hj
    · rw [k] at e; cases e
  · rcases F u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · have e0 := k.symm.trans e
      exact hkH u uo q asid e0 k (h.hv u uo q asid e0)
    · rw [k] at e; cases e
    · obtain ⟨h0, rfl⟩ := (utNewCap_schedA hn _ _ _).2.2.2 _ _ _ (k.symm.trans e)
      exact hnH h0 j hj
    · rw [k] at e; cases e

end

end Fl4ProofsA64.P3
