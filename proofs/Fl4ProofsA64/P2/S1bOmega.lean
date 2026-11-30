/-
# P2 (AArch64, A64-P3 gen 3, stage S1b): `AsidOff` at `Heap.omega` with the ASID table

`AsidOff Ω Sg s` (`P2/VmPre.lean`, [J] group J7) asks the ASID-table words and the pool words of every nonzero
entry to be `Ω` words outside `Sg`. At P1's convention `Ω = H.omega` the pool words are `Ω` words (a pool is a 4 KiB
`other` object, `PlaceA.pool`), but the table words are not: the table lies in the kernel-state block, in no heap
object. As on x86_64 (`OmegaU`), the word set is widened:

* **`OmegaA H ksb`** = `H.omega ∪` the 128 table words `atAF ksb hi`;
* `tabW_out`: the table words are placed like kernel words (outside the TCBs and nodes, off the endpoints and
  notifications), from `PlaceA.ks` and the node bound `hn`;
* **`bxiA_of_P1`**: `BXI` at `OmegaA` (A64 `P1.BXI.reΩ`, `P1/BXIReOmega.lean`);
* **`asidOff_of_P1`**: `AsidOff (OmegaA H (L.ksb s)) H.frame s` — both halves (`∈ Ω`, `∉ Sg`) discharged;
* `userOmA_of_P1`: the user words stay outside the TCBs / nodes and off `OmegaA` (`VmFootHyps.user`,
  `FaultEnt.hU` at `OmegaA`).

All from `EntryInvA ∧ PlaceA` (`P2/S1bLay.lean`) and `hcs` / `hn` (module docstring there); no new premise.
-/
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P1.BXIReOmega
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (InW)
open Fl4ProofsA64.P2.PathObl (AsidOff)

noncomputable section

/-- **P1's kernel words with the ASID table** (module docstring; x86_64's `OmegaU` without the user split). -/
def OmegaA (H : Heap) (ksb : U64) : Set U64 := H.omega ∪ {b | ∃ hi : U64, hi.val < 128 ∧ b = atAF ksb hi}

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-- **The ASID-table words are placed like kernel words.** -/
theorem tabW_out (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {hi : U64} (hhi : hi.val < 128) :
    OutsideObjs st H.tcbs Cs s (atAF (L.ksb s) hi) ∧
      ∀ e, (H e = some .ep ∨ H e = some .ntfn) → (atAF (L.ksb s) hi).val + 8 ≤ e.val ∨
        e.val + 16 ≤ (atAF (L.ksb s) hi).val := by
  have hv := atAF_val E.ksw hhi
  have h8 := E.ksb8
  refine ⟨⟨by unfold Aligned; omega, fun t ht => ?_, fun c hc => ?_⟩, fun e he => ?_⟩
  · rcases P.ks t .tcb ht (by intro z e; cases e) with g | g
    · have g' : t.val + 4096 ≤ (L.ksb s).val := g
      omega
    · omega
  · have := (hcs c).1 hc
    simp only [LawfulStore.nodeBase]
    omega
  · rcases he with he | he
    · rcases P.ks e .ep he (by intro z e; cases e) with g | g
      · have g' : e.val + 16 ≤ (L.ksb s).val := g
        omega
      · omega
    · rcases P.ks e .ntfn he (by intro z e; cases e) with g | g
      · have g' : e.val + 64 ≤ (L.ksb s).val := g
        omega
      · omega

/-- **`BXI` at `OmegaA`** (A64 `BXI.reΩ` with `V` = the table words). -/
theorem bxiA_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    BXI st H.tcbs Cs (OmegaA H (L.ksb s)) H H.frame H.replies H.scs H.ntfns H.scBits Ac s :=
  E.bxi.reΩ (V := {b | ∃ hi : U64, hi.val < 128 ∧ b = atAF (L.ksb s) hi}) (fun _ ha => ha)
    (fun _ ha => by obtain ⟨hi, hhi, rfl⟩ := ha; exact tabW_out E P hcs hn hhi) (fun _ hb => Or.inl (Heap.frame_omega hb))
    (fun o ho h8 => Or.inl (E.bxi.2.2.2.1.ksΩ o ho h8))

/-- **`AsidOff` at `OmegaA`, off `H.frame`** [J] (J7) discharged, both halves. -/
theorem asidOff_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) :
    AsidOff (L := L) (OmegaA H (L.ksb s)) H.frame s := by
  intro hi hhi
  refine ⟨Or.inr ⟨hi, hhi, rfl⟩, asidTabOff_of_P1 E P hhi, fun h0 lo hlo => ?_⟩
  obtain ⟨⟨-, hp⟩, hpv, hpa, hin⟩ := poolW_of_P1 E P hhi h0 hlo
  generalize L.mem s (atAF (L.ksb s) hi) = p at hp hpv hpa hin ⊢
  refine ⟨Or.inl (omega_of (by unfold Aligned; omega) hp (Or.inr (Or.inr ⟨12, rfl⟩)) hin), ?_⟩
  rintro ⟨-, q, k, hq, hk, g1, g2⟩
  by_cases e : q = p
  · subst e
    rw [hp] at hq
    cases hq
    rcases hk with hk | ⟨z, hk⟩ | ⟨hk, -⟩ <;> cases hk
  · have i1 : p.val ≤ (peAF p lo).val := by omega
    have i2 : (peAF p lo).val < p.val + 4096 := by omega
    rcases E.heap.disj q k p _ hq hp e with d | d
    · omega
    · have d' : p.val + 4096 ≤ q.val := d
      omega

/-- The user words are outside the TCBs and nodes and off `OmegaA` (`VmFootHyps.user` at `OmegaA`). -/
theorem userOmA_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s) :
    ∀ b ∈ U, OutsideObjs st H.tcbs Cs s b ∧ b ∉ OmegaA H (L.ksb s) := by
  intro b hb
  refine ⟨(E.uw hb).1, ?_⟩
  rintro (h | ⟨hi, hhi, rfl⟩)
  · exact (E.uw hb).2 h
  · have hv := atAF_val E.ksw hhi
    rcases P.userKs _ hb with g | g <;> omega

end

end

end Fl4ProofsA64.P2.S1b
