/-
P4 (DESIGN.md §9), x86: **`BndSym` clause 3 (SC → notification back-link) at every `JAtZ` state**, from P1's carried
`ScExtra0` (`scn`, `bs.sn`) through the state relation (`ScRelW.ntfn`, `NtfnRel1.sc`).  No new premise, P3 unchanged.
`JAtZ.scNtfnBack J`: an SC whose `scNtfn` is `n` has `n` a notification whose `ntfnSc` is that SC.
-/
import Fl4Proofs.P3.UnrefBnd

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

theorem JAtZ.scNtfnBack (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ c y k n, σ.kheap c = some (.schedContext y k) → y.scNtfn = some n →
      ∃ xn, σ.kheap n = some (.notification xn) ∧ xn.ntfnSc = some c := by
  intro c y k n hk hn
  obtain ⟨cu, hcC, rfl⟩ := J.obj.sc c y k hk
  have hc0 : cu ≠ 0#u64 := J.c0 cu hcC
  obtain ⟨⟨⟨hSch, -, -, -⟩, -⟩, -⟩ := id J.xtop.fin
  obtain ⟨Q, R, -, hS⟩ := hSch.lists
  obtain ⟨y', k', hk', hrel⟩ := hS.scs cu hcC
  rw [hk] at hk'
  cases hk'
  have e40 : scW cu 40#u64 = P1.scNtfnA cu := by unfold P1.scNtfnA scW layout.sc.NTFN; rfl
  have hn' := hrel.ntfn
  rw [hn, e40] at hn'
  have w0 : L.mem s (P1.scNtfnA cu) ≠ 0#u64 := by
    intro e
    simp [Notif.optRef, e] at hn'
  have hnb : (L.mem s (P1.scNtfnA cu)).bv = n := by
    have h1 : Notif.optRef (L.mem s (P1.scNtfnA cu)) = some n := hn'.symm
    unfold Notif.optRef at h1
    rw [if_neg w0] at h1
    exact Option.some.inj h1
  have hE := J.blk.2.2.1.2.2
  have hH : H cu = some (.sc _) := (J.jpl.choose_spec.choose_spec.sc cu _ _ hc0 hk).2
  have hsc : cu ∈ P1.Heap.scs H := ⟨_, hH⟩
  have hwN : L.mem s (P1.scNtfnA cu) ∈ P1.Heap.ntfns H := hE.scn cu hsc w0
  have hNZ : L.mem s (P1.scNtfnA cu) ∈ Z.N := J.hset.2.1 _ hwN
  obtain ⟨xn, hkn, hrelN⟩ := J.xtop.ipc.ntfn _ hNZ
  have sn : L.mem s (P1.ntfnScA (L.mem s (P1.scNtfnA cu))) = cu := hE.bs.sn cu hsc hc0 w0
  refine ⟨xn, by rw [← hnb]; exact hkn, ?_⟩
  rw [hrelN.sc]
  have e32 : ∀ m, Notif.nScA m = P1.ntfnScA m := fun m => by unfold Notif.nScA P1.ntfnScA layout.ntfn.SC; rfl
  have : L.mem s (Notif.nScA (L.mem s (P1.scNtfnA cu))) = cu := by rw [e32]; exact sn
  rw [this]
  simp [Notif.optRef, hc0]

end

end

end Fl4Proofs.P3
