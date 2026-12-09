/-
P1 (aarch64, A64-P1 entry composition, E2): **the scheduler-side stages over the chain**.

The stage theorems `schedule.sw`, `activate_thread.sw`, `switch_to_thread.dmd` consume `DelIn` at the walk's start state and a walk bundle `SW s0 s`
(`RpW ∧ OSKeep ∧ VKeep`), not the `S1aStepR2K` post. So the chain that crosses a stage carries `DelIn` too (the abstract `K` / `Ty` stay parameters
of the structure; nothing about them is assumed beyond `DelIn`'s own fields):
* **`DelIn.ofSW`**: `DelIn` at the end of a walk, from `DelIn` at its start: `del` / `fin` / `tyk` by `ksb` kept, `vty` by `VKeep`, `ty` by `tyk`
  and the walk's `VsKeep`, `irq` by `IrqN.oka`, `vcc` / `fu` from the walk's `ArmQIAt` / `XV`; `kl`, `kv`, `s2`, `ts` are state-free.
* **`S1aChain.ofSW`**, **`S1aChainD`** (`S1aChain ∧ DelIn`), **`S1aChainD.ofSW`**.
* **`sched.schedule.chainD`**, **`sched.activate_thread.chainD`**, **`sched.switch_to_thread.chainD`**.
Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (`schedule`), and `switch_to_thread`'s per-state facts, as in the stage theorems. No new [J]/[W]/`Ty`.
-/
import Fl4ProofsA64.P1.S1aEntryChain
import Fl4ProofsA64.P1.S1aCFinish

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`DelIn` at the end of a walk** (module docstring). -/
theorem DelIn.ofSW {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := W.1.ksb
  have kp := W.1.keepPost W.2.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := kp.2.2.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep W.2.2
      ty := I.tyk s0 s I.ty vs
      irq := ?_
      vcc := kp.1.2.2.2.1 I.vcc
      fu := W.1.xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
  · rw [hk]; exact I.irq.oka I.del.irq (OKA.of_osk W.2.1)

/-- **A walk keeps the chain** (`S1aChain.ofKeep` on the walk's keep post). -/
theorem S1aChain.ofSW {s0 s : S}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s0) (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s :=
  C.ofKeep (W.1.keepPost W.2.1) W.1.blk

/-- **The chain with the deletion inputs** (module docstring). -/
structure S1aChainD {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (Ac : Set U64)
    (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) : Prop where
  ch : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s
  I : DelIn st ar H Cs OS Vc Uq Pt K Ty s

theorem S1aChainD.ofSW {s0 s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0)
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s :=
  let ⟨Ub', hs, c⟩ := D.ch.ofSW W
  ⟨Ub', hs, ⟨c, D.I.ofSW W⟩⟩

/-- **`schedule` maps a chain state to a chain state.** -/
theorem sched.schedule.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.schedule st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W

/-- **`activate_thread` maps a chain state to a chain state.** -/
theorem sched.activate_thread.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.activate_thread st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.activate_thread.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk)) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W.1

/-- **`switch_to_thread` maps a chain state to a chain state** (a `DMD 0` step; the thread's per-state facts as in `.dmd`). -/
theorem sched.switch_to_thread.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (t : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (ht : t ∈ H.tcbs) (hbd : L.mem s (scA t) ≠ 0#u64) (hta : L.mem s (scA t) ∈ Ac) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.switch_to_thread.dmd hA 0#u64 a t D.ch.blk D.ch.sys.ly.h0 D.ch.sym D.ch.sys.vr ht hbd hta)
    fun r d => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at d ⊢
      exact D.ofSW (SW.dmd0 D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) d.1 d.2)

end Fl4ProofsA64.P1.W7.R.ST
