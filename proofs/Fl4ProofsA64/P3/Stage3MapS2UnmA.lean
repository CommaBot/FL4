/-
P3 (AArch64, Stage 4 line vsx-A): **J9 (`UnmPtSpecA`) across one *valid* descriptor write into a Stage-2 page**.

`UnmPtSpecA.ofS2WrA`: the write changes one word `peAF q j` of a Stage-2 table or root page `q ∈ S2PgE Z.X Z.T2` and
the spec heap at one object `o` only. Unmapped page-table and Stage-2-root caps keep their all-invalid tables because
P1's `unmZ` at the final state (`hz`, from the `fin` record) says their words are zero; unmapped Stage-1 roots and
windows keep theirs because their pages are not the written page (`pgd`: Stage-2 pages are no `VsPtA` page, no window).
The unmapped Stage-2 roots' spec objects are all-invalid after the write by `hs2` (the caller's case split: other
object, or a root written with an invalid descriptor).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3MapExtA
import Fl4ProofsA64.P3.DelZeroKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **J9 across one valid Stage-2 page write** (module docstring). -/
theorem UnmPtSpecA.ofS2WrA {Z : XSetsA} {OS Pt : Set U64} {s s' : S} {σ σ' : State Unit} {m : McState}
    {o : ObjRef} {q j : U64} (hj : j.val < 512) (hqal : q.val % 4096 = 0)
    (hpgd : q ∉ VsPtA Z.Pp Z.S1 Z.Y ∧ q ∉ Z.Y) (hrel : RelPA { Z with S1 := ∅ } m o)
    (hoY : ∀ y ∈ Z.Y, specPtr y ≠ o) (hS1al : ∀ p ∈ Z.S1, p.val % 4096 = 0)
    (hYal : ∀ y ∈ Z.Y, 8192 ∣ y.val)
    (hobj : ∀ u ∈ OS, CapObjOkA Z (capA st s u))
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
      capA st s u = c)
    (hz : ∀ u ∈ OS, ∀ (p : U64) (n : Nat), UnmCap (capA st s' u) p n →
      ∀ k : U64, k.val < n → k.val % 8 = 0 → L.mem s' (wa p k) = 0#u64)
    (link : ∀ p, SchedPageA st Z OS s p → p ∈ Pt)
    (hword : ∀ p ∈ Pt, ∀ i : U64, i.val < 512 → peAF p i ≠ peAF q j → L.mem s' (peAF p i) = L.mem s (peAF p i))
    (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hset : ∀ x ao, x ≠ o → σ.kheap x = some (.archObj ao) → σ'.kheap x = some (.archObj ao))
    (hs2 : ∀ u ∈ OS, ∀ (p a v : U64), capA st s' u = .Ept p 0#u64 false a v →
      (∃ es, σ.kheap (specPtr p) = some (.archObj (.ext (.stage2Root es))) ∧ ∀ i : Fin 1024, es i = .invalidPTE) →
      ∃ es, σ'.kheap (specPtr p) = some (.archObj (.ext (.stage2Root es))) ∧ ∀ i : Fin 1024, es i = .invalidPTE)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have wm : ∀ i : U64, i.val < 1024 → (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := fun i hi => by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  refine ⟨fun u hu p asid va hc => ?_, fun u hu p asid hc => ?_, fun u hu p asid va hc => ?_,
    fun u hu p asid hc => ?_⟩
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have h0 := h.pt u hu p asid va old
    obtain ⟨t, k1, k2, k3⟩ := h0.spec
    have hne : specPtr p ≠ o := fun e => h0.off.obj o hrel e.symm
    refine ⟨fun i hi => ?_, ⟨t, hset _ _ hne k1, k2, k3⟩, h0.off.of_ksA hk hcpu⟩
    have e0 := hz u hu p 4096 (Or.inl ⟨rfl, asid, va, hc⟩) (core.num.U64.wrapping_mul i 8#u64)
      (wm8_offA hi).1 (wm8_offA hi).2
    have e1 : L.mem s' (peAF p i) = 0#u64 := e0
    rw [e1]; exact dBitA_zeroA
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have h0 := h.vs u hu p asid old
    obtain ⟨t, k1, k2, k3⟩ := h0.spec
    have hne : specPtr p ≠ o := fun e => h0.off.obj o hrel e.symm
    have hp : p ∈ Z.S1 := ((hobj u hu).2.2.2.1 p false asid (by rw [old])).1
    have hqp : q ≠ p := fun e => hpgd.1 (e ▸ Or.inr (Or.inl hp))
    refine ⟨fun i hi => ?_, ⟨t, hset _ _ hne k1, k2, k3⟩, h0.off.of_ksA hk hcpu⟩
    rw [hword p (link p (Or.inr (Or.inl hp))) i hi (Ne.symm (peAF_ne_tabA (hS1al p hp) hqal hi hj hqp))]
    exact h0.inv i hi
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have h0 := h.s2 u hu p asid va old
    refine ⟨fun i hi => ?_, hs2 u hu p asid va hc h0.spec⟩
    have e0 := hz u hu p 8192 (Or.inr ⟨rfl, asid, va, hc⟩) (core.num.U64.wrapping_mul i 8#u64)
      (by rw [wm i hi]; omega) (by rw [wm i hi]; omega)
    have e1 : L.mem s' (peAF p i) = 0#u64 := e0
    rw [e1]; exact dBitA_zeroA
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have h0 := h.hv u hu p asid old
    obtain ⟨l, k1, k2⟩ := h0.spec
    have hy : p ∈ Z.Y := (hobj u hu).2.2.1 p false asid (by rw [old])
    have hqp : q ≠ wa p 4096#u64 := fun e => hpgd.1 (e ▸ Or.inr (Or.inr ⟨p, hy, rfl⟩))
    refine ⟨fun i hi => ?_, l, hset _ _ (hoY p hy) k1, k2⟩
    have hm := waWin_modA (hYal p hy)
    have hl : wa p 4096#u64 ∈ Pt := link _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨p, hy, rfl⟩)
    rw [hword _ hl i hi (Ne.symm (peAF_ne_tabA hm hqal hi hj hqp))]
    exact h0.inv i hi

end

end

end Fl4ProofsA64.P3
