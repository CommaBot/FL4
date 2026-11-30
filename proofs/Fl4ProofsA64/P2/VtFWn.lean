-- GENERATED from Fl4Proofs/P2/FootTimerFireOwn.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (p2lf): the fire case without a woken thread: ownership, `PathObl.acc` and `PathObl.move`

With the ownership map `OwnMap.own K`, at the entry state `s` of an accepted fire-case run (`IrqOk`, the due thread
`TM` this core's, `TmHere`):

* `ftree_own`: a timer field of a thread armed in this core's tree is this core's (`tOwner`: armed, its height's
  core); `fnt_ownE` / `fnt_own`: a word of `TM`'s bound notification `N` is `ntfnOwner`'s, so all but `BOUND_TCB` (the
  gate's) are `TM`'s home core's, this core (`BndS.tb`: `N` is bound back to `TM`);
* `fire_rd_own` / `fire_wr_own`: every word of `FireRd` is readable (`RPerm`), every word of `FireWr` writable
  (`WPerm`); `fire_wr_nondecC`: the words of `FireWr` other than the current thread's `STATE` decide no owner;
* `irq_acc_fire_nw`: `PathObl.acc` of a fire-case run whose signal wakes nobody (`NoWake`): the run on
  `guard st (MaxR …) (MaxW …)` is the real run (`irq_accG_fire_pre` with `fire_rd` and `fire_tail_nw`; the tree
  code's height / deadline writes and the current thread's `STATE` write are this core's words);
* `irq_move_fire_nw`: `PathObl.move` of such a run (run on `gd st ⊤ (StWrOK …)`: the tree code's height / deadline
  writes by `stepOK_height` / `stepOK_deadline`, the current thread's `RESTART → RUNNING` by `stepOK_state`, the
  rest decides nothing; then `interp_gd` through `IsProg`).

No lock is needed: a non-waking signal writes no lock-owned word (`PlanLk` is for the waking branches).

Premises: `IrqLayC` [J], `StLay` [J] (`IrqEntK.lay`), `AsidOff` [J] (`IrqEntK.asid`), `hAff` [J] (p2j `AffSc`), as
`irq_acc_own`; `hNt` (P1's notifications are its heap's, `fun _ h => h` at the canonical instantiation); `hp` [P]
(`IsProg`).

AArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `fire_wr_nondecC` is `P2/FootTimerFireOwn.lean`'s
non-deciding-writes lemma over `IrqLayC` (`P2/VtOwn.lean`), for the VM-timer path's `move`.
-/
import Fl4ProofsA64.P2.VtOwn
import Fl4ProofsA64.P2.FootTimerFireOwn  -- a64: x86_64 P2.FootTimerFireNw
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4Proofs.P2.Serial (Owner)
open Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P2.PathObl
open Classical

section own
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}

-- a64: not ported ftree_own

-- a64: not ported fnt_ownE

-- a64: not ported fnt_own

-- a64: not ported fire_rd_own

-- a64: not ported fire_rd_nu

-- a64: not ported fire_wr_own

/-- **The words of `FireWr` other than the current thread's `STATE` decide nothing** (`OwnMap.DecW`). -/
theorem fire_wr_nondecC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s) {w : U64} (h : FireWr st T Z s w)
    (hn : w ≠ stA (L.curW s)) : ¬ DecW K w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  rcases h with h | ⟨y, hy, -, k, h1, h2, -, rfl⟩ | ⟨hne, hb, k, hk, -, h24, rfl⟩
  · exact irq_wr_nondec hK hI hL h hn
  · apply nondec_of_region hK
    have e : (core.num.U64.wrapping_add y k).val - y.val = k.val := by
      rw [field_val (hT y hy) (by omega)]; omega
    exact Or.inl ⟨y, hL.tcb y hy k (by omega) (by omega), by omega, by omega, by omega, by omega, by omega⟩
  · apply nondec_of_region hK
    obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    obtain ⟨p1, p2⟩ := hI.2.2.1.1.ntP _ hNt
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hY.ntw _ hNt k hk, ?_⟩))))
    rw [ntfn_word_val p1 p2 hk]
    omega

end own

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {A : Type} (ar : machine.Arch A) {m : U64 → U64}

-- a64: not ported fire_tmHere

-- a64: not ported fire_eqs

-- a64: not ported irq_acc_fire_nw

variable {irq : U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop} {p : SProg Bool}

-- a64: not ported irq_move_fire_nw

end acc

end Fl4ProofsA64.P2
