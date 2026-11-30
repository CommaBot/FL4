-- GENERATED from Fl4Proofs/P2/FootTimerFireOwn.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (p2lf): the fire case without a woken thread: ownership, `PathObl.acc` and `PathObl.move`

With the ownership map `OwnMap.own K`, at the entry state `s` of an accepted fire-case run (`IrqOk`, the due thread
`TM` this core's, `TmHere`):

* `ftree_own`: a timer field of a thread armed in this core's tree is this core's (`tOwner`: armed, its height's
  core); `fnt_ownEC` / `fnt_ownC`: a word of `TM`'s bound notification `N` is `ntfnOwner`'s, so all but `BOUND_TCB` (the
  gate's) are `TM`'s home core's, this core (`BndS.tb`: `N` is bound back to `TM`);
* `fire_rd_ownC` / `fire_wr_own`: every word of `FireRd` is readable (`RPerm`), every word of `FireWr` writable
  (`WPerm`); `fire_wr_nondec`: the words of `FireWr` other than the current thread's `STATE` decide no owner;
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

AArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `fnt_ownEC` / `fnt_ownC` / `fire_rd_ownC` /
`fire_rd_nuC` are `P2/FootTimerFireOwn.lean`'s read lemmas over `IrqLayC` (`P2/VtOwn.lean`), for the
VM-timer path.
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

/-- The owner of a word of the due thread's bound notification. -/
theorem fnt_ownEC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hY : IrqLayC K st Nt irq s)
    (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hb : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64) {k : U64}
    (hk : k.val < 64) :
    own K (L.mem s) (core.num.U64.wrapping_add
        (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) k) =
      ntfnOwner K (L.mem s) (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) k.val := by
  have h0 := hI.1.choose_spec.choose_spec
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  have hNt := hI.2.2.1.2.2.bnd _ q1 hb
  obtain ⟨p1, p2⟩ := hI.2.2.1.1.ntP _ hNt
  simp only [own, hY.ntw _ hNt k hk]
  rw [ntfn_word_val p1 p2 hk, Nat.add_sub_cancel_left]

/-- A word of the due thread's bound notification other than `BOUND_TCB` is this core's. -/
theorem fnt_ownC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s)
    (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hh : TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))
    (hb : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64) {k : U64}
    (hk : k.val < 64) (h24 : k.val ≠ 24) :
    own K (L.mem s) (core.num.U64.wrapping_add
        (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) k) = .core (L.cpu s) := by
  have h0 := hI.1.choose_spec.choose_spec
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  have ha : L.mem s (affA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) = L.cpu s := by
    have e := hh.1
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s _)] at e
    exact ok_inj_ff e
  have hbt := hI.2.2.1.2.2.bs.tb _ q1 hb
  have eB : L.mem s (fld (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) 24#u64) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) := by
    have eA : fld (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) 24#u64 =
        ntfnBtA (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) := by
      unfold fld ntfnBtA layout.ntfn.BOUND_TCB
      rfl
    rw [eA]; exact hbt
  have ht : K.heap (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) = some .tcb :=
    hK.tcbOf _ _ (hL.tcb _ q1 3328#u64 (by simp) (by simp))
  rw [fnt_ownEC hK hI hY hne hb hk, ntfnOwner, if_neg h24, eB, if_pos ht]
  exact congrArg Owner.core ha

/-- **Every word of `FireRd` is readable** at an accepted fire-case run's entry. -/
theorem fire_rd_ownC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hok : IrqOk st s)
    (hTm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))
    {lk : U64 → Prop} {w : U64} (h : FireRd st T Z s w) :
    RPerm (own K) (L.cpu s) lk (L.mem s) w := by
  have hT : TcbPlaced T := hI.1.choose_spec.choose_spec.tcbs
  rcases h with h | ⟨y, hy, ha, k, h1, h2, h8, rfl⟩ | ⟨hne, hb, k, hk, -, rfl⟩
  · exact irq_rd_ownC hK hI hL hY hAff hok h
  · exact Or.inl (held_core (ftree_own hL hT hy ha h1 h2 h8))
  · by_cases h24 : k.val = 24
    · refine Or.inr ?_
      unfold GateOnly
      rw [fnt_ownEC hK hI hY hne hb hk, ntfnOwner, if_pos h24]
    · exact Or.inl (held_core (fnt_ownC hK hI hL hY hne (hTm hne) hb hk h24))

/-- **No word of `FireRd` is a user word** (the case split of `fire_rd_ownC`). -/
theorem fire_rd_nuC {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s) {w : U64} (h : FireRd st T Z s w) : w ∉ K.user := by
  rcases h with h | ⟨y, hy, -, k, h1, h2, -, rfl⟩ | ⟨hne, hb, k, hk, -, rfl⟩
  · exact irq_rd_nuC hI hL hY h
  · exact hL.nu_tcb hy (by omega) (by omega)
  · have h0 := hI.1.choose_spec.choose_spec
    obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    exact hL.nu (by rw [hY.ntw _ hNt k hk]; intro e; cases e)

-- a64: not ported fire_wr_own

-- a64: not ported fire_wr_nondec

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
