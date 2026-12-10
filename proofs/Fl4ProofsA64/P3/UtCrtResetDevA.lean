/-
P3 (aarch64, Stage 6 `dev`, D3): **A64 P1's creation-start and creation-end facts at a device reset's exit**
(`UtCrtResetA`'s `utCrtP_resetA` / `utEnd_resetA` at `dev = true`).

A device reset rewrites only the two cap words of the source slot (`untyped.reset_untyped.devZ`): the heap, the slot set and
the bundle are kept, the source cap has free index `0`, every other slot keeps its cap.

* **`utCrtP_resetDevA`**: `CrtP` at the exit (over `H`, `OS`, free index `0`), the other slots' caps are the decode's, and
  the writes are the slot's two words.
* **`utEnd_resetDevA`**: `UtEnd` of the creation that follows (`utEnd_noResetA`'s device branch from the exit).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtCrtResetA
import Fl4ProofsA64.P3.UtRtDecSiteA
import Fl4ProofsA64.P1.MdbRstD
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
/-- **`CrtP` at a device reset's exit** (module docstring). -/
theorem utCrtP_resetDevA {s0 s2 s3 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi true)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a a3 : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3)) :
    CrtP st H Cs H.frame OS s3 slot p sb 0#u64 true aligned nt us dest off win ∧
      (∀ y ∈ OS, y ≠ slot → capA st s3 y = capA st s0 y) ∧
      WritesIn st s2 s3 (fun w => w = slot ∨ w = wa slot 8#u64) := by
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac, Q, Rq, q, k, w, hact, q2, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ := R.restart e he
  have hrun := untyped.reset_untyped.devZ ar R.heap R.os hSt2 hF2 hCZ2 R.src hcs2 hnd2 a
  rw [eres, WP.spec_ok] at hrun
  obtain ⟨-, -, ⟨hS1, hF1, hC1⟩, hci, hk, hw⟩ := hrun
  dsimp only at hS1 hF1 hC1 hci hk hw
  have hO := R.os
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hz : (zA nt.val us).val < 64 := by rw [← hval]; exact hv64
  have hAr : UtAr H p sb 0#u64 true aligned nt us dest off win := R.arith true aligned nt us dest off win hU
  have keep : ∀ y ∈ OS, y ≠ slot → capA st s3 y = capA st s0 y :=
    fun y hy hyx => (hk y hy hyx).trans (k.capA hy)
  have hS0 := R.stz.1.1
  have hdc' := untyped.retype_dest.covC hO R.ty hS0 (R.ext x hxm hx0) erd
  have hdn0 := UtArgs.hdn R.ty R.ext hU
  have hN2 := q2.nodes _ R.core0
  have hN0 : NodePlaced st H.tcbs s3 0#u64 := hN2.ksb hw.1
  have enw : nwA st s3 = nwA st s2 := nodeAt_of_ksb hw.1 _ _
  have hnC : ¬ W7.CapW H.tcbs H.omega H.frame (nwA st s3) := fun hb => by
    rw [enw] at hb
    exact capw_ne_node q2 hb R.core0 (by rw [debug_val]; omega) rfl
  have hmn : L.mem s3 (nwA st s3) = L.mem s2 (nwA st s2) := by
    rw [enw]
    refine hw.mem_eq (nodeAt_aligned hN2 (by rw [debug_val]; omega) (by rw [debug_val])) ?_
    rintro (e' | e')
    · exact capw_ne_node q2 (hO.cw0 R.src) R.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) e'.symm
    · exact capw_ne_node q2 (hO.cw R.src (k := 8#u64) (by simp) (by simp)) R.core0 (o := layout.node.DEBUG_TCBS)
        (by rw [debug_val]; omega) e'.symm
  have hhd0 : L.mem s3 (nwA st s3) = 0#u64 ∨ H (L.mem s3 (nwA st s3)) = some .tcb := by
    rw [hmn]; exact hDb2.dh _ R.core0
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OS := fun j hj => (hdc' j hj).1
  have hdx : ∀ j, j < win.val → djA dest off j ≠ slot := fun j hj e' => by
    have := hdn0 j hj
    rw [e', R.cap] at this
    cases this
  have Cr : CrtP st H Cs H.frame OS s3 slot p sb 0#u64 true aligned nt us dest off win :=
    { heap := R.heap
      os := R.os
      stz := hS1
      fr := hF1
      cz := hC1
      src := R.src
      cap := hci
      hn := hn
      hus := hus
      hz := hz
      ar := hAr
      core0 := R.core0
      n0 := hN0
      nc := hnC
      hd := hhd0
      dO := hdO
      dn := fun j hj => by rw [keep _ (hdO j hj) (hdx j hj)]; exact hdn0 j hj
      dc := fun j hj => hO.canon R.win (hdO j hj)
      zO := fun j hj => by
        obtain ⟨z, hz', p', r', g', b', ez, hcv⟩ := (hdc' j hj).2
        have hzx : z ≠ slot := fun e' => by rw [e', R.cap] at ez; cases ez
        exact ⟨z, hz', p', r', g', b', by rw [keep z hz' hzx, ez], hcv⟩ }
  exact ⟨Cr, keep, hw⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **`UtEnd` at a device reset's exit** (module docstring). -/
theorem utEnd_resetDevA {H H' : Heap} {Cs Rp Nt OS : Set U64} {s0 s2 s3 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {ia ie : Nat}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi true) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a a3 : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3))
    (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (true = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) :
    untyped.retype st ar s3 a3 slot false aligned nt us dest off win true ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H Cs OS s0 slot p sb true H H' OS s3 r.2.1 lo hi aligned nt us dest off win ⦄ := by
  obtain ⟨C, keep, hw1⟩ := utCrtP_resetDevA R e a a3 hU eres
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  have hsw : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW H.tcbs H.omega H.frame b := fun b hb' => by
    rcases hb' with e' | e'
    · subst e'; exact R.os.cw0 R.src
    · subst e'; exact R.os.cw R.src (by simp) (by simp)
  have hw : ∀ lo hi : Nat, WritesIn st s0 s3 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
      (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b) := fun lo hi => by
    have w1' : WritesIn st s0 s2 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
        (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b) := w.mono fun b hb => Or.inl (Or.inr hb)
    have w2' : WritesIn st s2 s3 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
        (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b) := hw1.mono fun b hb => Or.inl (Or.inl (hsw b hb))
    exact (w1'.trans w2').mono fun b h => by rcases h with h | h <;> exact h
  have hAr : UtAr H p sb 0#u64 true aligned nt us dest off win := R.arith true aligned nt us dest off win hU
  obtain ⟨hdev, -, -, hA0, hAw, -⟩ := id hAr
  obtain ⟨a1, a2, a3'⟩ := hdev rfl
  have hRT := RTgt.of_inv hb.2.2.1.2.1
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have hKT : KTgt st H Cs s0 := KTgt.of_inv (XInv.dbg hB0.2.2.1) hB0.2.2.1.2.2.yt
  refine WP.spec_mono (untyped.retype.liveD C a3) fun r ⟨E, X⟩ => ?_
  exact ⟨0, 0, ⟨CrtA.of_args R hU, fun _ _ h => h,
    fun _ _ _ => Or.inr (Nat.zero_le _), ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩, hRT, hKT,
    fun _ h => h, fun x hx _ => hx, R.src, hw 0 0, keep, C.dO, E, X,
    fun h => absurd h (by unfold WKA; omega), hHH', hEx, UtArgs.dcv R.ty R.ext hU,
    fun _ _ h4 => absurd (UtArgs.nt4 hU h4) (by simp), fun _ _ h => by omega, fun _ _ _ h => h, q.idleT,
    fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => C.fr, C.os, C.heap,
    fun x hx _ => hx⟩⟩

end run

end

end Fl4ProofsA64.P3
