import Fl4ProofsA64.P3.S1aActUtRtEp
import Fl4ProofsA64.P3.S1aMainLayout3

/-!
P3 (aarch64, W36, c3): **`EpGeom` on the main-line layout** (non-emptiness of the geometry premises of `ep_retype`).

* `rrb_le_utb`: the root CNode ends below the root Untyped.
* `epGeom_main`: for any state with the boot `ksb` (`KB`) and `cpu` 0 (so also an exit state of a later step, node positions depend on these two only), a heap whose TCBs are the idle, the root and the second thread, an object address in the root Untyped.
* `epGeom_inst`: a closed instance (`tt = UTb + 4096`, `t = UTb + 8192`, successor `0`).
Premises of `epGeom_main`: hypotheses only; `hnx` (the shape of the source slot's CDT successor) depends on the state and is not geometry: its caller supplies it. No [S]/[J]/[W]. Not covered: the other premises of `ep_retype` (they depend on the step-8 exit state). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts

noncomputable section

/-- **The root CNode ends below the root Untyped.** -/
theorem rrb_le_utb : RRb + 2 ^ 18 ≤ UTb := by norm_num

/-- **`EpGeom` at the main-line addresses** (module docstring). -/
theorem epGeom_main {y : BS} {H : Heap} {t tt nx : U64}
    (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64)
    (tt4 : tt.val % 4096 = 0) (ttlo : UTb + 128 ≤ tt.val) (tthi : tt.val + 4096 ≤ UTb + 2 ^ 20)
    (tlo : UTb ≤ t.val)
    (hheap : ∀ u : U64, H u = some .tcb → u = bwv (IB : U64).val ∨ u = bwv RTb ∨ u = tt)
    (hnx : nx = 0#u64 ∨ ((bwv RRb).val ≤ nx.val ∧ nx.val + 32 ≤ (bwv RRb).val + 2 ^ 18) ∨
      ∃ (u : U64) (i : Nat), H u = some .tcb ∧ i < 7 ∧ nx.val = u.val + 32 * i) :
    EpGeom y H (bwv RTb) (bwv SCb) (bwv RRb) nx t := by
  obtain ⟨M, -, I, -, -, -⟩ := layout3_boot_g (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64)
    lay1 tt4 ttlo tthi hk hc
  have vs : (bwv SCb).val = SCb := vSC
  have vc : (bwv RRb).val = RRb := vRR
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val = (KB : U64).val + 223488 + o.val := fun o ho => by
    have hb : bL.nodeBase y 0#u64 = (KB : U64).val + 223488 := by
      unfold LawfulStore.nodeBase
      rw [hk]
      simp
    have np : NodePlaced bst ∅ y (bL.cpu y) := by
      rw [hc]
      refine ⟨?_, ?_, fun u hu => absurd hu (by simp)⟩
      · rw [hb]; norm_num
      · rw [hb]; norm_num
    rw [nodeAt_val np ho, hc, hb]
  have below : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val < RRb := fun o ho =>
    layout3_nodes (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64) lay1 hk hc ho
  have three : ∀ u : U64, H u = some .tcb → TcbAddr u ∧
      (u.val + 4096 ≤ (bwv SCb).val ∨ (bwv SCb).val + 128 ≤ u.val) ∧
      (∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val < u.val ∨ u.val + 4096 ≤ (bL.nodeAt y (bL.cpu y) o).val) ∧
      (u.val + 4096 ≤ (bwv RRb).val ∨ (bwv RRb).val + 2 ^ 18 ≤ u.val) := by
    intro u hu
    rcases hheap u hu with rfl | rfl | rfl
    · exact ⟨I.ti, I.isc.symm.imp (fun h => by omega) id, I.nI, I.icn.symm⟩
    · exact ⟨M.tr, M.scR.symm, M.nR, M.cnR.symm⟩
    · exact ⟨M.tt, M.scT.symm, M.nT, M.cnT.symm⟩
  exact
    { tc := M.tr, cnFit := M.cnFit, cnAl := by rw [vc], cnc := M.cnR, cnsc := M.cnSc, scFit := M.scFit, scAl := by rw [vs],
      cpu0 := hc, nc := M.nR, nsc := M.nSc, ncn := M.nCn,
      ninj := fun o o' ho ho' hne e => by
        have h1 := nodeV o ho
        have h2 := nodeV o' ho'
        rw [e] at h1
        exact hne (UScalar.eq_of_val_eq (by omega)),
      tcbs := fun u hu => (three u hu).1,
      tcbSc := fun u hu => (three u hu).2.1,
      tcbN := fun u hu => (three u hu).2.2.1,
      nxOk := hnx,
      ne := fun o ho => Or.inl (by have := below o ho; have := rrb_le_utb; omega),
      tcbCn := fun u hu => (three u hu).2.2.2 }

/-- **A closed instance** (module docstring): the geometry premises of `ep_retype` are jointly satisfiable. -/
theorem epGeom_inst : ∃ (y : BS) (H : Heap),
    EpGeom y H (bwv RTb) (bwv SCb) (bwv RRb) 0#u64 (bwv (UTb + 8192)) ∧ H (bwv (UTb + 4096)) = some .tcb := by
  have v4 : (bwv (UTb + 4096)).val = UTb + 4096 := bwv_val (by norm_num)
  have v8 : (bwv (UTb + 8192)).val = UTb + 8192 := bwv_val (by norm_num)
  let H : Heap := fun u => if u = bwv (IB : U64).val ∨ u = bwv RTb ∨ u = bwv (UTb + 4096) then some .tcb else none
  refine ⟨w1S KB IB 1 0#u64 0#u64 0#u64 0#u64 (fun _ => 0#u64), H, ?_, by simp [H]⟩
  refine epGeom_main (tt := bwv (UTb + 4096)) rfl rfl (by rw [v4]) (by rw [v4]; omega) (by rw [v4]; norm_num)
    (by rw [v8]; omega) (fun u hu => ?_) (Or.inl rfl)
  simp only [H] at hu
  split at hu
  · assumption
  · cases hu

end

end Fl4ProofsA64.P3
