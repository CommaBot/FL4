/-
P3 (line mmuAD, Stage 3 Wave 2): **`update_consumed` of an SC at `JAtZB`, with the native footprint** (moved out of
P3/VmEntryS3XferAll unchanged so that native-only twins can use it without importing VM files: those shadow native names such as
`SW` and `nodeW`).
-/
import Fl4Proofs.P3.XTopJointRegFrame
import Fl4Proofs.P3.IpcTmo
import Fl4Proofs.P3.ScJointConsumed
import Fl4Proofs.P3.NatFoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- **`update_consumed` of an SC at `JAtZB`, with the native footprint** (ScJointConsumed's `JAtZ.updConsumedJ`
through `JAtZB.reg_frameNC`). -/
theorem JAtZB.updConsumedN (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hAT : P0.ArchTotal arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) {p t : U64} (hpC : p ∈ Z.C)
    (ht : t ∈ Z.T) :
    schedcontext.update_consumed st arI s a p ⦃ r => ∃ σ1 c,
      Fl4Spec.schedContextUpdateConsumed (Z := Unit) p.bv σ = ({(c, σ1)}, False) ∧
      ∃ V, JAtZB (L := L) arI AR (Z.mv Z.G V) H Cs Ac Lst D r.2 a σ1 ∧
        NatFoot (L := L) Z s σ r.2 σ1 ⦄ := by
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨z, n, hkz, hz⟩ := hs.scs p hpC
  obtain ⟨x, hkx, -⟩ := hs.tcb t ht
  have hI := J.xtop.irelK J.ks J.buf
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hpS : p ∈ P1.Heap.scs H := ⟨_, (hJ.sc p z n (J.c0 p hpC) hkz).2⟩
  have hal : P1.Aligned (scW p 8#u64) := (hz.hdr (K := 8#u64) (by simp) (by simp)).1
  refine WP.spec_mono (WP.spec_and (update_consumed_irel (ar := arI) J.ip s a σ hI hpC hkz hmax htu)
    (P1.schedcontext.update_consumed.blk hAT s a p J.blk hpS)) ?_
  rintro ⟨cv, s1⟩ ⟨⟨hs1, -, he, hI1⟩, hP1⟩
  simp only at hs1 he hI1 hP1
  set w : Fl4Spec.SchedContext := { z with scConsumed := (0#u64 : U64).bv } with hwd
  have hpt : p.bv ≠ t.bv := fun e => by rw [e, hkx] at hkz; cases hkz
  have hk1 : (updSc σ p.bv w n).kheap t.bv = some (.tcb x) := by
    simp only [updSc, updK, Function.update_of_ne hpt.symm]; exact hkx
  have eS : updK (updSc σ p.bv w n) t.bv (.tcb x) = updSc σ p.bv w n := by
    unfold updK; rw [← hk1, Function.update_eq_self]
  have hA := QKY.upd2 (w := w) (x' := x) hkz hkx rfl rfl
  have hyk := ykeep_upd2 (w := w) (x' := x) hkz hkx rfl rfl
  rw [eS] at hA hyk
  have hInv := J.inv.scFields (y' := w) hkz rfl rfl rfl rfl
  rw [hs1] at hI1 hP1 ⊢
  have hw : P1.WritesIn st s (L.wr s (scW p 8#u64) 0#u64) (RegCW Z.T Z.C) :=
    (P1.writesIn_wr (st := st) (s := s) (v := 0#u64) hal).mono fun b hb => Or.inr ⟨p, hpC, hb⟩
  obtain ⟨V, J1, F1⟩ := J.reg_frameNC hI1 hw hA hyk hInv hP1.1 hP1.2.1
  exact ⟨_, _, he, V, J1, F1⟩

end

end

end Fl4Proofs.P3
