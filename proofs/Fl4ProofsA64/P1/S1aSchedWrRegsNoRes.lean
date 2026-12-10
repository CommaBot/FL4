import Fl4ProofsA64.P1.S1aCurRunEnt
import Fl4ProofsA64.P1.QueueDecTcb
import Fl4ProofsA64.P1.S1aActKey

/-!
P1 (aarch64, Wave 36 slot 5, for slot 2's TCB seam): **`tcb.write_registers` without resume keeps `CurKeep`, `SchedAct` and `CurRun`** (`tcb.write_registers.noResume.keep` / `.curAct`).

`tcb.write_registers st ar s a dest false n buf` (the non-`Resume` arm of `WriteRegisters`) writes only TCB words of `dest` below offset `3328`: the register loops (`write_registers_loop0.rf` / `_loop1.rf`, footprint `XferFoot T ∅`), `FAULT_IP → NEXT_IP` (`set_reg.rf`) and the no-op `post_modify_registers`;
no `restart`. With `dest ≠ curW s` (the decoder returns `illegal` for the caller itself) the final `reschedule_required` branch is not taken. That footprint misses every word `CurRun` and `SchedAct` read: the node's `CUR_THREAD`, `IDLE_THREAD`,
`SCHED_ACTION`, `CUR_SC` words (nodes are not TCB fields: `node_ne_field`) and the current thread's `STATE` (3328), `SC` (3464), `IN_QUEUES` (3592) words (offsets `≥ 3328`, so no `K < 3328`: `field_ne`) — `CurKeep.ofW`.

Premises: `SchedQueuesInv` at `s`, `dest ∈ T`, `dest ≠ curW s` (hypotheses only). No [S]/[J]/[W]. Not covered: the `Resume` arm (`sched.restart`, see `sched.restart.rvi`); `dest = curW s` (the `reschedule_required` branch). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`write_registers` without resume keeps `CurKeep`** (module docstring). -/
theorem tcb.write_registers.noResume.keep {s : S} {a : A} {dest n buf : U64} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (h : SchedQueuesInv st T Cs Ω H s Q R) (hd : dest ∈ T) (hne : dest ≠ L.curW s) :
    tcb.write_registers st ar s a dest false n buf ⦃ r => CurKeep st s r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hT := h.tcbs
  have hct : L.curW s ∈ T := h.curT
  unfold tcb.write_registers
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  step as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun nn _ => ?_
  refine WP.spec_bind (tcb.write_registers_loop0.rf (s0 := s) hT hd (WritesIn.refl _ _)) fun s1 w1 => ?_
  refine WP.spec_bind (tcb.write_registers_loop1.rf (s0 := s) hT hd w1) fun s2 w2 => ?_
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st dest s2 _ hS) fun pc _ => ?_
  refine WP.spec_bind (obj.Tcb.set_reg.rf (v := pc) (s := s2) hT hd (by simp [layout.reg.NEXT_IP])) fun s3 w3 => ?_
  refine WP.spec_bind (tcb.post_modify_registers.rf (s := s3) hT hd) fun s4 w4 => ?_
  have w := rf_trans (rf_trans w2 w3) w4
  have hn : ∀ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24) →
      ¬ XferFoot T ∅ (L.nodeAt s (L.cpu s) o) := by
    rintro o ho (⟨y, hy, K, hK, -, e⟩ | hb)
    · exact node_ne_field (h.nodes _ h.cur) (by omega) hy (hT y hy) (by omega) e
    · exact hb
  have hf : ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) →
      ¬ XferFoot T ∅ (core.num.U64.wrapping_add (L.curW s) K) := by
    rintro K hK (⟨y, hy, K', hK', -, e⟩ | hb)
    · exact field_ne (hT _ hct) (hT y hy) (by omega) (by omega) (fun _ => by omega) e
    · exact hb
  have k : CurKeep st s s4 := CurKeep.ofW h w hn hf
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  refine WP.spec_bind (sched.cur_thread.spec s4) fun t1 ht1 => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · rename_i hb
    exfalso
    have : t1 = L.curW s := ht1.trans k.1
    exact hne (by rw [← this]; exact of_decide_eq_true hb)
  · exact (WP.spec_ok _).2 k

/-- **`write_registers` without resume keeps `SchedAct` and `CurRun`** (module docstring). -/
theorem tcb.write_registers.noResume.curAct {s : S} {a : A} {dest n buf : U64} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (h : SchedQueuesInv st T Cs Ω H s Q R) (hd : dest ∈ T) (hne : dest ≠ L.curW s)
    (hSA : SchedAct st s) (hCR : CurRun st s) :
    tcb.write_registers st ar s a dest false n buf ⦃ r => SchedAct st r.1 ∧ CurRun st r.1 ⦄ :=
  WP.spec_mono (tcb.write_registers.noResume.keep (ar := ar) (a := a) (n := n) (buf := buf) h hd hne) fun r k =>
    ⟨hSA.ofKey (by
      obtain ⟨k1, k2, k3, -, k5, k6, -⟩ := k
      simp only [ActKey, Prod.mk.injEq]
      exact ⟨k3, k1, k2, by rw [k1]; exact k5, by rw [k1]; exact k6⟩), hCR.of_keep k⟩

end

end Fl4ProofsA64.P1
