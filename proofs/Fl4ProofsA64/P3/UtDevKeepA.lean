/-
P3 (AArch64, Stage 6 `dev`, D2): the table-reading fields across a device Retype's cap writes (`P3/Stage3ArmCnMoveA`'s
`SchedPageA.derivBackA` and `UnmPtSpecA.derivA` for `CapsFromDevA`): a fresh device cap is no table cap, so every table
cap of the new state is an old one (`CapsFromDevA.fixed`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A table page after derived-cap writes is one before: derivation keeps every table cap. -/
theorem SchedPageA.devNewBackA {Z Z' : XSetsA} {OS : Set U64} {s s' : S} (F : CapsFromDevA st OS s s')
    (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1) (e3 : Z'.T2 = Z.T2) (e4 : Z'.X = Z.X) (e5 : Z'.Y = Z.Y)
    {q : U64} (h : SchedPageA st Z' OS s' q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rw [e1, e2, e3, e4, e5] at h
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    have fx : ∀ c : capability.Cap, FixedCapA c → c ≠ .Null → capA st s' u = c → ∃ v ∈ OS, capA st s v = c :=
      fun c hc hn e => F.fixed hu hc hn e
    rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inl ⟨_, _, _, e⟩⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inl ⟨_, _, e⟩)⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨_, _, e⟩))⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨q', _, _, e, e'⟩)))⟩
    · obtain ⟨v, hv, e⟩ := fx _ (by trivial) (by simp) h
      exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, _, e, e'⟩)))⟩

/-- **J9 across derived-cap writes** that keep the table words and the arch objects. -/
theorem UnmPtSpecA.devNewA {Z Z' : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (F : CapsFromDevA st OS s s') (HS : SpecSlotA σ σ') (hks : L.ksb s' = L.ksb s)
    (hcpu : L.cpu s' = L.cpu s) {Pt : Set U64} (mem : VsKeep st (L.ksb s) Pt s s')
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (off : ∀ p, TabOffA (L := L) Z m s p → TabOffA (L := L) Z' m s' p)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z' m OS s' σ' := by
  have word : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 → L.mem s' (peAF q i) = L.mem s (peAF q i) := fun q hq i hi =>
    mem _ (Or.inl ⟨q, hq, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega,
      by rw [wm8_valA hi]; omega, rfl⟩)
  have kk : ∀ q ao, σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao) := fun q ao h =>
    HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z' m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    exact ⟨fun i hi => by rw [word q hq i hi]; exact h.inv i hi, ⟨t, kk _ _ k1, k2, k3⟩, off _ h.off⟩
  have bk : ∀ u ∈ OS, ∀ c : capability.Cap, FixedCapA c → c ≠ .Null → capA st s' u = c →
      ∃ v ∈ OS, capA st s v = c := fun u hu c hc hn e => F.fixed hu hc hn e
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inl ⟨_, _, _, o⟩⟩)))))))) (h.pt v hv q asid va o)
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs v hv q asid o)
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 v hv q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun i hi => ?_, es, kk _ _ k1, k2⟩
    by_cases hlo : i.val < 512
    · rw [word q l0 i hlo]; exact h0.inv i hi
    · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
      have := h0.inv i hi
      rw [ej] at this ⊢
      rw [word _ l1 j hj]; exact this
  · obtain ⟨v, hv, o⟩ := bk u hu _ (by trivial) (by simp) hc
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv v hv q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    exact ⟨fun i hi => by rw [word _ l1 i hi]; exact h0.inv i hi, l, kk _ _ k1, k2⟩

end

end

end Fl4ProofsA64.P3
