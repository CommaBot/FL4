/-
P3 (aarch64, A64-P3 Untyped, full-record post, part C): **`devUtOff`, `idleAll`, `origLive`, `nullOrig` and `finCov`
after a RAM creation.** The splits of the post-state's objects, node words and spec slots into old and new are
hypotheses here, discharged at the assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullCapA
import Fl4ProofsA64.P3.UtDropDevA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z Z' : XSetsA} {H H' : Heap} {OS OS' : Set U64} {s s' : S} {x p sb nt us aligned : U64} {win ia ie : Nat}

/-- New device untypeds do not exist (a RAM creation), and the new objects lie in the source's RAM region
(`hlo`, `hhi`, `hobj`). `hks`: the nodes do not move. -/
theorem utRt_devUtOffA (h : DevUtOffA st Z H OS ia ie s)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) (W : UtWinZA nt aligned (zA nt.val us) win)
    {fi : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) (hlo : p.val ≤ aligned.val)
    (hhi : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hobj : ∀ q bytes, JointObjectA Z' H' q bytes → JointObjectA Z H q bytes ∨
      (aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win * 2 ^ (zA nt.val us).val))
    (hks : ∀ lo hi, RegionOffNodes st Z.Cs s lo hi → RegionOffNodes st Z'.Cs s' lo hi) :
    DevUtOffA st Z' H' OS' ia ie s' := by
  -- a device untyped of the new slots is an old one
  have dv : ∀ u ∈ OS', ∀ q b f, capA st s' u = .Untyped q b f true → u ∈ OS ∧ capA st s u = .Untyped q b f true := by
    intro u hu q b f e
    rcases F u hu with ⟨uo, k⟩ | ⟨-, f', k⟩ | ⟨j, -, k⟩ | k
    · exact ⟨uo, k.symm.trans e⟩
    · have g := k.symm.trans e
      simp only [capability.Cap.Untyped.injEq] at g
      exact absurd g.2.2.2 (by simp)
    · obtain ⟨-, -, -, -, ed⟩ := utNewCap_untypedA (k.symm.trans e)
      cases ed
    · rw [k] at e; cases e
  refine ⟨fun u hu q b f e o bytes ho => ?_, fun u hu q b f e => ?_, fun u hu q b f e => ?_,
    fun u hu q b f e v hv q' b' f' e' => ?_⟩
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    rcases hobj o bytes ho with g | ⟨g1, g2⟩
    · exact h.obj u uo q b f k o bytes g
    · rcases h.sep u uo q b f k x hx p sb fi hc with d | d <;> omega
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    exact hks _ _ (h.ks u uo q b f k)
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    exact h.idle u uo q b f k
  · obtain ⟨uo, k⟩ := dv u hu q b f e
    rcases F v hv with ⟨vo, kv⟩ | ⟨-, f2, kv⟩ | ⟨j, hj, kv⟩ | kv
    · exact h.sep u uo q b f k v vo q' b' f' (kv.symm.trans e')
    · have g := kv.symm.trans e'
      simp only [capability.Cap.Untyped.injEq] at g
      rw [← g.1, ← g.2.1]
      exact h.sep u uo q b f k x hx p sb fi hc
    · obtain ⟨h0, eq, eb, -, -⟩ := utNewCap_untypedA (kv.symm.trans e')
      have inw := utBase_inA W (b := bjA aligned (zA nt.val us) j) ⟨j, hj, rfl⟩
      have ez : zA nt.val us = us := by rw [h0]; rfl
      simp only [ez] at inw eq hhi
      rw [eq, eb]
      rcases h.sep u uo q b f k x hx p sb fi hc with d | d <;> omega
    · rw [kv] at e'; cases e'

theorem utRt_idleAllA {m m' : McState} (h : IdleAllA st ia ie Z.Cs m s) (hCs : Z'.Cs = Z.Cs)
    (hidt : m'.idleThreadOf = m.idleThreadOf)
    (hn : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o)) :
    IdleAllA st ia ie Z'.Cs m' s' := by
  rw [hCs]
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [hn c hc _ (Or.inl rfl)]; exact h.tcb c hc
  · rw [hn c hc _ (Or.inr rfl)]; exact h.sc c hc
  · rw [hidt]; exact h.spec c hc

theorem utRt_absSlot_growA {th th' : TypedHeapA} (g : ∀ q k, th q = some k → th' q = some k) {sl : CslotPtr}
    (h : AbsSlotA th sl) : AbsSlotA th' sl := by
  obtain ⟨q, e, k⟩ := h
  exact ⟨q, e, k.imp (g _ _) fun ⟨t, rest⟩ => ⟨g _ _ t, rest⟩⟩

/-- `ho`: an original slot after was original before, or is a new slot of the grown heap. -/
theorem utRt_origLiveA {th th' : TypedHeapA} {σ σ' : State Unit}
    (h : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA th sl) (g : ∀ q k, th q = some k → th' q = some k)
    (ho : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlotA th' sl) :
    ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA th' sl := fun sl e =>
  (ho sl e).elim (fun k => utRt_absSlot_growA g (h sl k)) id

/-- `ho`: an original slot after is an old one with its cap, or holds a non-null cap. -/
theorem utRt_nullOrigA {σ σ' : State Unit}
    (h : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false)
    (ho : ∀ sl, σ'.isOriginalCap sl = true →
      (σ.isOriginalCap sl = true ∧ specCapAtA σ' sl = specCapAtA σ sl) ∨ specCapAtA σ' sl ≠ some .nullCap) :
    ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false := by
  intro sl e
  by_contra c
  rcases ho sl (by simpa using c) with ⟨o, k⟩ | k
  · rw [h sl (k.symm.trans e)] at o
    cases o
  · exact k e

/-- `hc` / `ht`: a spec CNode or TCB after was one before, or is in the grown typed heap. -/
theorem utRt_finCovA {th th' : TypedHeapA} {σ σ' : State Unit} (h : FinCovA th σ)
    (g : ∀ q k, th q = some k → th' q = some k)
    (hc : ∀ q r cs, σ'.kheap q = some (.cnode r cs) → wellFormedCnodeN r cs →
      (∃ cs0, σ.kheap q = some (.cnode r cs0) ∧ wellFormedCnodeN r cs0) ∨ th' (fl4Ptr q) = some (.cnode r))
    (ht : ∀ q y, σ'.kheap q = some (.tcb y) → (∃ y0, σ.kheap q = some (.tcb y0)) ∨ th' (fl4Ptr q) = some .tcb) :
    FinCovA th' σ' := by
  refine ⟨fun q r cs e w => ?_, fun q y e => ?_⟩
  · rcases hc q r cs e w with ⟨cs0, e0, w0⟩ | k
    · exact g _ _ (h.cnode q r cs0 e0 w0)
    · exact k
  · rcases ht q y e with ⟨y0, e0⟩ | k
    · exact g _ _ (h.tcb q y0 e0)
    · exact k

end

end Fl4ProofsA64.P3
