-- GENERATED from Fl4Proofs/P2/FootTimerIrqOwn.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the words an accepted timer interrupt touches are its own (`PathObl.acc` with `MaxR` / `MaxW`)

With the ownership map `OwnMap.own K`, at the entry state of an accepted run (`IrqOk`):

* `irq_rd_ownC`: every word of `IrqRd` is readable (`RPerm`): this core's node words; the current thread's words
  (the gate's or, the thread homed here, this core's: `IrqRd` leaves out its endpoint queue links); the current SC
  (`CORE` the gate's, the rest this core's); the release head's `SC` word (the gate's) and SC (this core's, by
  `AffSc`); of the earliest armed thread `tm`: `AFFINITY` / `BOUND_NTFN` (the gate's), the timer words (this core's
  tree's, `tm` armed in it), and once `tm` is this core's (`TmHere`) its `STATE`, `BLOCK_OBJ`, `REPLY_OBJ` (its home
  core's) and its bound notification (bound back to `tm`, P1 `BndS.tb`: `tm`'s home core's; `BOUND_TCB` the
  gate's); the current thread's slot cap words (the gate's).
* `irq_wr_own`: every word of `IrqWr` is this core's (`WPerm`).
* `irq_acc_own`: `PathObl.acc` for `ReadSet` / `WriteSet` = `MaxR` / `MaxW`, quiet or round-robin (`irq_accG`), the
  fire case a premise.

Premises: `IrqLayC` [J] (layout facts beyond `StLay`, as `OwnMap.RegionOK`, from P1's typed-heap disjointness: the
IRQ state words, the kernel root word, the ASID table and pool words lie in no object; a notification of `Nt` is
its region's; the current thread's slot cap words (offsets below 192, its six TCB slots; p2lf gen14, was 256) lie in
its own TCB slots); `hAff` [J] (p2j `AffSc`, as
`st_rd_own`'s); `IrqEntK.lay` [J] / `asid` [J]; `hF` (the fire case, p2j's line).

AArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `IrqLayC` is P2-A64T's IRQ layout (IRQ range
`irq < 5376`, 128-entry ASID table) without its `hv` / `rv` fields, for the VM-timer path (whose current
thread runs a VCPU); `tmw_ownC` / `irq_rd_ownC` / `tmw_nuC` / `irq_rd_nuC` are `P2/FootTimerIrqOwn.lean`'s four
read lemmas over it.
-/
import Fl4ProofsA64.P2.FootTimerIrqOwn  -- a64: x86_64 P2.FootTimerIrqLP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4Proofs.P2.Serial (Owner)
open Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P2.PathObl
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}

/-- **Layout facts of the timer interrupt** [J] (module docstring) at the entry state `s`. -/
structure IrqLayC (K : KLayout) (st : machine.Store S) [L : LawfulStore st] (Nt : Set U64) (irq : U64) (s : S) :
    Prop where
  iq : irq.val < 5376 → ∀ i, interrupt.state_off irq = ok i →
    Aligned (core.num.U64.wrapping_add (L.ksb s) i) ∧ region K (core.num.U64.wrapping_add (L.ksb s) i) = .none
  kr : Aligned (krA (L := L) s) ∧ region K (krA (L := L) s) = .none
  tab : ∀ hi : U64, hi.val < 128 →
    (Aligned (atAF (L.ksb s) hi) ∧ region K (atAF (L.ksb s) hi) = .none) ∧
    ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 →
      Aligned (peAF (L.mem s (atAF (L.ksb s) hi)) lo) ∧ region K (peAF (L.mem s (atAF (L.ksb s) hi)) lo) = .none
  ntw : ∀ n ∈ Nt, ∀ k : U64, k.val < 64 → region K (core.num.U64.wrapping_add n k) = .ntfn n
  cs : ∀ k : U64, k.val < 192 → k.val % 32 < 16 → ∃ p, region K (core.num.U64.wrapping_add (L.curW s) k) = .slot p ∧
    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16
  /-- The IRQ state words, the kernel root word, the ASID table and pool words (region `.none`) are no user
  words. -/
  iqU : irq.val < 5376 → ∀ i, interrupt.state_off irq = ok i → core.num.U64.wrapping_add (L.ksb s) i ∉ K.user
  krU : krA (L := L) s ∉ K.user
  tabU : ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ∉ K.user ∧
    ∀ lo : U64, lo.val < 512 → L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ K.user

-- a64: not ported rperm_none

/-- **What `plan_objects` / `timer_due` read of the earliest armed thread is readable** (`TmWords`; no
`current_ok` needed): its `AFFINITY` / `BOUND_NTFN` (the gate's), its timer words (this core's tree's), and once it is
this core's its `STATE`, `BLOCK_OBJ`, `REPLY_OBJ` (its home core's) and its bound notification's words. -/
theorem tmw_ownC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s) {lk : U64 → Prop} {w : U64}
    (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) :
    RPerm (own K) (L.cpu s) lk (L.mem s) w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have gate : ∀ {x k : U64}, x ∈ T → 256 ≤ k.val → k.val < 4096 → GateField k.val →
      RPerm (own K) (L.cpu s) lk (L.mem s) (core.num.U64.wrapping_add x k) := fun hx h1 h2 hg =>
    Or.inr (by
      have e := hL.own_tcb hT (L.mem s) hx h1 h2
      unfold fld at e
      unfold GateOnly; rw [e, tcbOwner, if_pos hg])
  have home : ∀ {x k : U64}, x ∈ T → 256 ≤ k.val → k.val < 4096 → L.mem s (affA x) = L.cpu s →
      ¬ TimerField k.val → ¬ GField k.val →
      RPerm (own K) (L.cpu s) lk (L.mem s) (core.num.U64.wrapping_add x k) := @fun x k hx h1 h2 ha hti hg => by
    have e := hL.own_tcb hT (L.mem s) hx h1 h2
    unfold fld at e
    unfold RPerm GateOnly
    rw [e]
    unfold tcbOwner
    by_cases hga : GateField k.val
    · rw [if_pos hga]; exact Or.inr rfl
    · rw [if_neg hga, if_neg hti, if_neg hg]; exact Or.inl ha
  obtain ⟨q1, harm⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  rcases hw with ⟨k, hk, rfl⟩ | ⟨hh, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
  · rcases hk with hk | hk | hk | hk
    · exact gate q1 (by omega) (by omega) (by unfold GateField; omega)
    rotate_left 2
    · exact gate q1 (by omega) (by omega) (by unfold GateField; omega)
    all_goals
      have e := hL.own_tcb hT (L.mem s) q1 (k := k) (by omega) (by omega)
      unfold fld at e
      refine Or.inl ?_
      rw [e, tcbOwner, if_neg (show ¬ GateField k.val by unfold GateField; omega),
        if_pos (show TimerField k.val by unfold TimerField; omega), tOwner,
        if_pos (show (L.mem s (fld (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) oTIMER_DEADLINE)).val ≠ 0
          from fun h => harm.1 (UScalar.eq_of_val_eq h))]
      have e2 := harm.2
      rw [Nat.shiftRight_eq_div_pow] at e2
      exact MoveTimer.treeCore_of (c := L.cpu s) e2
  · have ha : L.mem s (affA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) = L.cpu s := by
      have e := hh.1
      rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s _)] at e
      exact ok_inj_ff e
    exact home q1 (by omega) (by omega) ha (by unfold TimerField; omega) (by unfold GField; omega)
  all_goals
    have ha : L.mem s (affA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) = L.cpu s := by
      have e := hh.1
      rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s _)] at e
      exact ok_inj_ff e
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    have hbt := hI.2.2.1.2.2.bs.tb _ q1 hb
    obtain ⟨p1, p2⟩ := hI.2.2.1.1.ntP _ hNt
    have nown : ∀ k : U64, k.val < 64 →
        own K (L.mem s) (core.num.U64.wrapping_add
          (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) k) =
        ntfnOwner K (L.mem s) (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) k.val := by
      intro k hk
      simp only [own, hY.ntw _ hNt k hk]
      rw [ntfn_word_val p1 p2 hk, Nat.add_sub_cancel_left]
  · have e := nown layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE])
    have eB : L.mem s (fld (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) 24#u64) =
        L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) := by
      have eA : fld (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) 24#u64 =
          ntfnBtA (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))) := by
        unfold fld ntfnBtA layout.ntfn.BOUND_TCB
        rfl
      rw [eA]; exact hbt
    have ht : K.heap (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) = some .tcb :=
      hK.tcbOf _ _ (hL.tcb _ q1 3328#u64 (by simp) (by simp))
    have hv : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
    refine Or.inl ?_
    rw [e, hv, ntfnOwner, if_neg (by omega), eB, if_pos ht]
    exact ha
  · have e := nown layout.ntfn.BOUND_TCB (by simp [layout.ntfn.BOUND_TCB])
    have hv : layout.ntfn.BOUND_TCB.val = 24 := by simp [layout.ntfn.BOUND_TCB]
    refine Or.inr ?_
    unfold GateOnly
    rw [e, hv, ntfnOwner, if_pos rfl]

/-- **Every word of `IrqRd` is readable** at an accepted run's entry (module docstring). -/
theorem irq_rd_ownC (hK : RegionOK K) {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hok : IrqOk st s) {lk : U64 → Prop} {w : U64} (h : IrqRd st Z s w) :
    RPerm (own K) (L.cpu s) lk (L.mem s) w := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have scw : ∀ {p b : U64}, p ∈ Scs → InSC p (Z p) b → L.mem s (scCoreA p) = L.cpu s →
      RPerm (own K) (L.cpu s) lk (L.mem s) b := fun hp hb hc => by
    have e := sc_own hL hp hb hc
    split at e
    · exact Or.inr e
    · exact Or.inl (held_core e)
  have gate : ∀ {x k : U64}, x ∈ T → 256 ≤ k.val → k.val < 4096 → GateField k.val →
      RPerm (own K) (L.cpu s) lk (L.mem s) (core.num.U64.wrapping_add x k) := fun hx h1 h2 hg =>
    Or.inr (by
      have e := hL.own_tcb hT (L.mem s) hx h1 h2
      unfold fld at e
      unfold GateOnly; rw [e, tcbOwner, if_pos hg])
  have home : ∀ {x k : U64}, x ∈ T → 256 ≤ k.val → k.val < 4096 → L.mem s (affA x) = L.cpu s →
      ¬ TimerField k.val → ¬ GField k.val →
      RPerm (own K) (L.cpu s) lk (L.mem s) (core.num.U64.wrapping_add x k) := @fun x k hx h1 h2 ha hti hg => by
    have e := hL.own_tcb hT (L.mem s) hx h1 h2
    unfold fld at e
    unfold RPerm GateOnly
    rw [e]
    unfold tcbOwner
    by_cases hga : GateField k.val
    · rw [if_pos hga]; exact Or.inr rfl
    · rw [if_neg hga, if_neg hti, if_neg hg]; exact Or.inl ha
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, h4, h5, h6, rfl⟩ | h | ⟨hne, rfl | h⟩ | ⟨hne, hw⟩ |
      ⟨k, hk, hk32, -, rfl⟩
  · exact Or.inl (held_core (hL.own_node _ ho))
  · exact home hcT h1 h2 hok.aff (by unfold TimerField; omega) (by unfold GField; omega)
  · exact scw hcs h hok.core
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact gate r1 (by simp) (by simp) (by simp [GateField])
  · obtain ⟨r1, r2, r3, r4, -⟩ := rel_facts hI hne
    exact scw r4 h (by rw [hAff _ r1 r3, r2])
  · exact tmw_ownC hK hI hL hY hne hw
  · obtain ⟨p, hr, hts, hlt⟩ := hY.cs k hk hk32
    refine Or.inr ?_
    unfold GateOnly
    simp only [own, hr, slotOwner]
    rw [if_neg (by omega), if_pos hts]

/-- **No word of `TmWords` is a user word** (the case split of `tmw_ownC`). -/
theorem tmw_nuC {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s) {w : U64}
    (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) : w ∉ K.user := by
  have h0 := hI.1.choose_spec.choose_spec
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
  rcases hw with ⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
  · exact hL.nu_tcb q1 (by omega) (by omega)
  · exact hL.nu_tcb q1 (by omega) (by omega)
  all_goals
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
  · exact hL.nu (by rw [hY.ntw _ hNt layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE])]; intro e; cases e)
  · exact hL.nu (by rw [hY.ntw _ hNt layout.ntfn.BOUND_TCB (by simp [layout.ntfn.BOUND_TCB])]; intro e; cases e)

/-- **No word of `IrqRd` is a user word** (the case split of `irq_rd_ownC`). -/
theorem irq_rd_nuC {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hL : StLay K st T Scs Z s) (hY : IrqLayC K st Nt irq s) {w : U64} (h : IrqRd st Z s w) : w ∉ K.user := by
  have h0 := hI.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, h4, h5, h6, rfl⟩ | h | ⟨hne, rfl | h⟩ | ⟨hne, hw⟩ |
      ⟨k, hk, hk32, -, rfl⟩
  · exact hL.nu_node ho
  · exact hL.nu_tcb hcT h1 h2
  · exact hL.nu_sc hcs h
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts hI hne
    exact hL.nu_tcb r1 (by simp) (by simp)
  · obtain ⟨r1, r2, r3, r4, -⟩ := rel_facts hI hne
    exact hL.nu_sc r4 h
  · exact tmw_nuC hI hL hY hne hw
  · obtain ⟨p, hr, -, -⟩ := hY.cs k hk hk32
    exact hL.nu (by rw [hr]; intro e; cases e)

-- a64: not ported irq_wr_own

variable {A : Type} (ar : machine.Arch A) {m : U64 → U64}

-- a64: not ported irq_acc_own

end

end Fl4ProofsA64.P2
