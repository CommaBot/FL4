/-
P3 (aarch64, A64-P3 Untyped, reset + creation): **A64 P1's creation-start and creation-end facts at a reset's exit**,
for any successful `reset_untyped` from the restart state.

A64 P1 builds `CrtP` and `UtEnd` at the reset's exit inside its own proofs (`untyped.retype.stZFCRUGB`, and the RAM
branch of `untyped.decode.sysLBH`). These are the same derivations as standalone lemmas, so the record's reset proofs
(which fix the exit state) can compose with the creation. No P1 statement is changed.

* **`utCrtP_resetA`**: `CrtP` over the dropped heap and slot set at the exit, and the retained caps are those of the
  decode's start.
* **`utEnd_resetA`**: `UtEnd` of the creation that follows.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P1.MdbLiveU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`CrtP` at the reset's exit** (module docstring). -/
theorem utCrtP_resetA (hA : P0.ArchTotal ar) {s0 s2 s3 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a a3 : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3)) :
    CrtP st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs H.frame (OffR p.val (p.val + 2 ^ sb.val) OS) s3 slot p
        sb 0#u64 false aligned nt us dest off win ∧
      (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s3 y = capA st s0 y) ∧
      WritesIn st s2 s3 (RstW st s2 slot p sb) := by
  have hH := R.heap
  have hO := R.os
  have hsrc := R.src
  have hcs := R.cap
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac, Q, Rq, q, k, w, hact, q2, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ := R.restart e he
  obtain ⟨hcap0, hpal, hfit, P0, hnode0, hsz⟩ := R.rst rfl he
  have hRin := R.ur.rin R.src R.cap
  have P2 := DropOK.restart P0 q w hact
  have hnode2 : RegionOffNodes st Cs s2 p.val (p.val + 2 ^ sb.val) := by
    unfold RegionOffNodes LawfulStore.nodeBase at hnode0 ⊢; rw [w.1]; exact hnode0
  have hRk2 : ResetOK st H Cs s2 slot p sb fi false := ⟨by rw [capA_eq, hcs2], hpal, hfit, P2, hnode2, hsz⟩
  obtain ⟨hxO, -, -, -, -, -, hnull⟩ := reset_startS hSt2.1 hsrc hcs2 hnd2 (not_islN_region q2 hnode2)
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hz : (zA nt.val us).val < 64 := by rw [← hval]; exact hv64
  have hAr : UtAr (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb 0#u64 false aligned nt us dest off win :=
    R.arith _ _ _ _ _ _ _ hU
  have hS0 := R.stz.1.1
  obtain ⟨G0, par0, hM0, -, -, -, -, hTr0, hU0⟩ := id hS0
  have hdc' := untyped.retype_dest.covC hO R.ty hS0 (R.ext x hxm hx0) erd
  have hdn0 := UtArgs.hdn R.ty R.ext hU
  have hrun := WP.spec_and (untyped.reset_untyped.stZFC hA hH hO hb2 R.slotw hRk2 hSt2 hF2 hCZ2 hsrc hnd2
    hRin hW2 a) (WP.spec_and (untyped.reset_untyped.wr hA hb2 R.slotw hRk2 a)
    (resetP1Step_holds (st := st) hA H Cs Ac s2 a slot p sb fi false hb2 hRk2.1 R.slotw hpal hfit P2 hnode2 hsz))
  rw [eres, WP.spec_ok] at hrun
  obtain ⟨⟨⟨hS1, hF1, hC1⟩, i, hci, hi0⟩, hw1, H2, Ac2, hbR, hsh, -, -⟩ := hrun
  dsimp only at hS1 hF1 hC1 hci hi0 hw1 hbR
  have e2 := reset_heap_eq hsh
  subst e2
  have keep : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s3 y = capA st s0 y :=
    fun y hy hyx => (capA_keepRst hO q2 hW2 hsrc hw1 hy hyx).trans (k.capA hy.1)
  have hi := hi0 rfl
  subst hi
  have hHd : HeapOK (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) := hH.drop
  have hOd := OSOK.dropR hH hO hRin
  have hN2 := q2.nodes _ R.core0
  have hN0 : NodePlaced st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs s3 0#u64 := by
    have h := hN2.ksb hw1.1
    exact ⟨h.align, h.fits, fun t ht => h.disj t (Heap.mem_tcbs_drop.1 ht).1⟩
  have enw : nwA st s3 = nwA st s2 := nodeAt_of_ksb hw1.1 _ _
  have hnC : ¬ W7.CapW (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega H.frame (nwA st s3) := fun hb => by
    rw [enw] at hb
    have hb' : W7.CapW H.tcbs H.omega H.frame (nwA st s2) := by
      rcases hb with ⟨t, ht, K, hK, e'⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t, (Heap.mem_tcbs_drop.1 ht).1, K, hK, e'⟩
      · exact Or.inr ⟨Heap.omega_drop_sub h1, h2⟩
    exact capw_ne_node q2 hb' R.core0 (by rw [debug_val]; omega) rfl
  have hnv : (nwA st s2).val = L.nodeBase s2 0#u64 + 88 := by
    rw [nodeAt_val hN2 (off := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega), debug_val]
  have hmn : L.mem s3 (nwA st s3) = L.mem s2 (nwA st s2) := by
    rw [enw]
    refine hw1.mem_eq (nodeAt_aligned hN2 (by rw [debug_val]; omega) (by rw [debug_val])) ?_
    rintro (⟨h1, h2⟩ | (e' | e') | hp)
    · rcases hnode2.1 _ R.core0 with g | g <;> omega
    · exact capw_ne_node q2 (hO.cw0 hsrc) R.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) e'.symm
    · exact capw_ne_node q2 (hO.cw hsrc (k := 8#u64) (by simp) (by simp)) R.core0 (o := layout.node.DEBUG_TCBS)
        (by rw [debug_val]; omega) e'.symm
    · rcases hp with e' | e' | e'
      · have h3 := congrArg UScalar.val e'
        rw [ks_val q2 (o := layout.ks.WORK_UNITS) (by simp [layout.ks.WORK_UNITS])] at h3
        have : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
        simp only [LawfulStore.nodeBase] at hnv
        omega
      · unfold LawfulStore.nodeA at e'
        exact node_ne_node hN2 (q2.nodes _ q2.cur) (o := layout.node.DEBUG_TCBS) (o' := layout.node.CUR_TIME)
          (by rw [debug_val]; omega) (by simp [layout.node.CUR_TIME])
          (fun _ => by rw [debug_val]; simp [layout.node.CUR_TIME]) (congrArg UScalar.val e')
      · unfold LawfulStore.nodeA at e'
        exact node_ne_node hN2 (q2.nodes _ q2.cur) (o := layout.node.DEBUG_TCBS) (o' := layout.node.CONSUMED)
          (by rw [debug_val]; omega) (by simp [layout.node.CONSUMED])
          (fun _ => by rw [debug_val]; simp [layout.node.CONSUMED]) (congrArg UScalar.val e')
  have hhd0 : L.mem s3 (nwA st s3) = 0#u64 ∨
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (L.mem s3 (nwA st s3)) = some .tcb := by
    rw [hmn]; exact nw_kept P2 R.core0 hDb2
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OffR p.val (p.val + 2 ^ sb.val) OS := fun j hj => by
    obtain ⟨hdj, z, hz, p', r', g', b', ez, hcv⟩ := hdc' j hj
    exact ⟨hdj, reset_offCov hU0 hsrc hcs (hnd0 G0 par0 ⟨hM0, hTr0, hU0⟩) hz (by rw [ez]; exact hcv)⟩
  have hzO : ∀ j, j < win.val → ∃ z ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ∃ p' r' g' b',
      capA st s3 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j) := fun j hj => by
    obtain ⟨-, z, hz, p', r', g', b', ez, hcv⟩ := hdc' j hj
    have hz' : z ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
      by_contra hn'
      have := hnull z hz hn'
      rw [k.capA hz, ez] at this; cases this
    have hzx : z ≠ slot := fun e' => by rw [e', hcs] at ez; cases ez
    exact ⟨z, hz', p', r', g', b', by rw [keep z hz' hzx, ez], hcv⟩
  have hdn : ∀ j, j < win.val → capA st s3 (djA dest off j) = .Null := fun j hj => by
    have hdx : djA dest off j ≠ slot := fun e' => by have := hdn0 j hj; rw [e', hcs] at this; cases this
    rw [keep _ (hdO j hj) hdx]; exact hdn0 j hj
  have hdc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j) :=
    fun j hj => hO.canon R.win (hdO j hj).1
  exact ⟨⟨hHd, hOd, hS1, hF1, hC1, hxO, hci, hn, hus, hz, hAr, R.core0, hN0, hnC, hhd0, hdO, hdn, hdc, hzO⟩, keep, hw1⟩

set_option maxHeartbeats 4000000 in
/-- **`UtEnd` of the creation after a reset** (module docstring). -/
theorem utEnd_resetA (hA : P0.ArchTotal ar) {s0 s2 s3 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {ia ie : Nat} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi false)
    (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a a3 : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
    {H' : Heap}
    (hHH' : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
      (false = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : false = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
      UtEnd st H Cs OS s0 slot p sb false (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) H'
        (OffR p.val (p.val + 2 ^ sb.val) OS) s3 r.2.1 p.val (p.val + 2 ^ sb.val) aligned nt us dest off win ⦄ := by
  obtain ⟨C, keep, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  have hsw : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW H.tcbs H.omega H.frame b := fun b hb' => by
    rcases hb' with e' | e'
    · subst e'; exact R.os.cw0 R.src
    · subst e'; exact R.os.cw R.src (by simp) (by simp)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnd0, -⟩ := R.restart e he
  have F := DropF.of R (R.drop rfl he) hnd0
  obtain ⟨hsrc1, hnn, hRT, hBT, hKT, hIT, hhole, hH1, -, -, hkp, hkps, hoff⟩ := id F
  have hb0 : 0 < aligned.val :=
    lt_of_lt_of_le (LY.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  refine WP.spec_mono (untyped.retype.liveRWH hA C hb0 a3) fun r ⟨E, X, _, _⟩ => ?_
  exact ⟨CrtA.of_args R hU, hH1, hhole, R.stz.2.2 slot R.src p sb fi R.cap, hRT, hKT, fun _ h => h.1, hnn, hsrc1,
    rst_words w hsw hw1, keep, C.dO, E, X, fun _ => ⟨(CrtA.of_args R hU).pa, (CrtA.of_args R hU).aw⟩,
    hHH', hEx, UtArgs.dcv R.ty R.ext hU,
    fun j hj h4 => ⟨rfl, hHn rfl j hj _ (by rw [h4]; simp [newKind])⟩, hoff, hkp, hIT, hHn,
    fun _ => ⟨(CrtA.of_args R hU).pa, (CrtA.of_args R hU).aw⟩, fun _ => C.fr, C.os, C.heap,
    fun x hx h => ⟨hx, h⟩⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
