-- GENERATED from Fl4Proofs/P2/AccessNbwOwn.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the NBWait path's accesses against the ownership map (line P2-NBW)

`PathObl.acc` for `syscall.handle_nbwait_local` with the I/O port path's maximal sets `IoRS` / `IoWS`
(`AccessIoOwn`): an accepted run on `guard st (IoRS K Locks s) (IoWS K Locks s)` ends as the real run.

* `NbwPre`: the entry facts, `IoPre` and the notification `n`'s facts (below);
* `ntfnK K n`: `n`'s 64 bytes as a two-slot layout, so that `SlotW (ntfnK K n)` is `InW n 64` and `InvBlkFin`'s
  `KeepS` / `SwOK.frameE` (the CNodeDelete route's slot-word frame) carry `finish`'s facts across the receive's
  `TAIL_STATE` write; `NbwPre.nk_notNode` / `nk_notTcb` / `nk_notSc`: `n`'s words are no node, TCB-field or SC word
  (their regions differ);
* `NbwPre.nw`: `n`'s words other than `BOUND_TCB` are readable and writable once `n` is unbound (`n`'s lock) or
  bound to the caller (this core); `NbwPre.nbt`: `BOUND_TCB` is gate-owned; `IoPre.slot_lk`: a locked capability
  slot's cap words are readable (`.lock` or gate-owned);
* `nbw_inv`: an accepted run's prefix and its `schedulable_here`;
* `nbw_hmid`: `guard_acc`'s `hmid` (`AccessIoMid.io_hmid'` for the walk and the scheduler words, the found slot
  through `lookup_slot_back`);
* `nbw_hfin`: `guard_acc`'s `hfin` (the CNodeDelete route's `KeepS` / `frameE` tail with `ntfnK`);
* **`nbw_acc`**: `PathObl.acc`.

Premises (fields of `NbwPre`, besides `IoPre`'s):
* `nt` [J]: `n` is a notification of P1's heap (`Nt`): fl4-sync's `local_nbwait` found it through the caller's
  capability register;
* `nreg` [J]: `n`'s 64 bytes are its region of the layout (`RegionOK`'s kind, as `IoLay`);
* `h0` [J]: the null address is no TCB;
* `nout` [J]: `n`'s words lie outside the TCBs and nodes (P1's `ObjsOK` disjointness, as `IoPre.walk`);
* `nlk` [P], `slk` [P]: fl4-sync's `local_nbwait` holds `n`'s lock and the locks of the slots its lookup read
  (the found slot).
-/
import Fl4ProofsA64.P2.AccessNbwPath
import Fl4ProofsA64.P2.InvBlkFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  slotOwner ntfnOwner)

/-- The notification `n`'s 64 bytes as a two-slot layout. -/
def ntfnK (K : KLayout) (n : U64) : KLayout := { K with slots := {n, core.num.U64.wrapping_add n 32#u64} }

theorem wadd_val' {n o : U64} (hf : n.val + o.val < 2 ^ 64) : (core.num.U64.wrapping_add n o).val = n.val + o.val := by
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

theorem ntfnK_inW {K : KLayout} {n b : U64} (hf : n.val + 64 ≤ 2 ^ 64) (h : SlotW (ntfnK K n) b) : InW n 64 b := by
  obtain ⟨q, hq, hb⟩ := h
  simp only [ntfnK, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · exact ⟨hb.1, by have := hb.2; omega⟩
  · rw [InW, wadd_val' (by simp; omega)] at hb
    simp at hb
    exact ⟨by omega, by omega⟩

theorem epTSA_val {n : U64} (hf : n.val + 64 ≤ 2 ^ 64) : (epTSA n).val = n.val + 8 := by
  unfold epTSA; rw [wadd_val' (by simp [layout.ep.TAIL_STATE]; omega)]; simp [layout.ep.TAIL_STATE]

theorem ntfnScA_val {n : U64} (hf : n.val + 64 ≤ 2 ^ 64) : (ntfnScA n).val = n.val + 32 := by
  unfold ntfnScA; rw [wadd_val' (by simp [layout.ntfn.SC]; omega)]; simp [layout.ntfn.SC]

theorem ntfnK_ts {K : KLayout} {n : U64} (hf : n.val + 64 ≤ 2 ^ 64) : SlotW (ntfnK K n) (epTSA n) :=
  ⟨n, by simp [ntfnK], by rw [InW, epTSA_val hf]; omega⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {n : U64}

/-- **The entry facts of the NBWait path** (module docstring). -/
structure NbwPre (st : machine.Store S) [L : LawfulStore st] (K : KLayout) (T Cs Ω : Set U64) (H : Heap)
    (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat) (Ac : Set U64) (Locks : S → U64 → Prop) (n : U64) (s : S) : Prop where
  io : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s
  nt : n ∈ Nt
  nreg : ∀ b, InW n 64 b → region K b = .ntfn n
  h0 : K.heap 0#u64 ≠ some .tcb
  nout : ∀ b, InW n 64 b → Aligned b → OutsideObjs st T Cs s b
  nlk : Locks s n
  slk : ∀ y, cspace.lookup_slot st s (L.curW s) (L.mem s (regA (L.curW s) layout.reg.CAP)) = ok (.Ok y) →
    Locks s y.slot

section
variable (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
include P

theorem NbwPre.nfit : n.val % 64 = 0 ∧ n.val + 64 ≤ 2 ^ 64 := P.io.bxi.2.2.1.1.ntP n P.nt

theorem NbwPre.nk_notNode {o : U64} (ho : o.val < 4288) : ¬ SlotW (ntfnK K n) (L.nodeAt s (L.cpu s) o) := fun hs => by
  have e := P.nreg _ (ntfnK_inW P.nfit.2 hs)
  rw [P.io.lay.node _ _ (P.io.inNode o ho)] at e; cases e

theorem NbwPre.nk_notTcb {t k : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ k.val) (h2 : k.val < 4096) :
    ¬ SlotW (ntfnK K n) (core.num.U64.wrapping_add t k) := fun hs => by
  have e := P.io.lay.tcbw t ht k h1 h2
  unfold fld at e
  rw [P.nreg _ (ntfnK_inW P.nfit.2 hs)] at e; cases e

theorem NbwPre.nk_notSc {c : U64} {zb : Nat} (hc : K.heap c = some (.sc zb)) {b : U64} (hin : InSC c zb b) :
    ¬ SlotW (ntfnK K n) b := fun hs => by
  have e := P.io.lay.scw c zb hc b ⟨hin.1, hin.2⟩
  rw [P.nreg _ (ntfnK_inW P.nfit.2 hs)] at e; cases e

/-- `n`'s words at offset `o` other than `BOUND_TCB`: readable and writable once `n` is unbound or bound to the
caller. -/
theorem NbwPre.nwo (hb : L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s) {o : U64} (ho : o.val < 64)
    (h8 : o.val % 8 = 0) (h24 : o.val ≠ 24) :
    IoRS (st := st) K Locks s (core.num.U64.wrapping_add n o) ∧
      IoWS (st := st) K Locks s (core.num.U64.wrapping_add n o) := by
  obtain ⟨n64, nf⟩ := P.nfit
  have hv := wadd_val' (n := n) (o := o) (by omega)
  have hin : InW n 64 (core.num.U64.wrapping_add n o) := by rw [InW, hv]; omega
  have ha : Aligned (core.num.U64.wrapping_add n o) := by unfold Aligned; rw [hv]; omega
  have ebt : fld n 24#u64 = ntfnBtA n := by unfold fld ntfnBtA; simp [layout.ntfn.BOUND_TCB]
  have hw : WPerm (own K) (L.cpu s) (Locks s) (L.mem s) (core.num.U64.wrapping_add n o) := by
    unfold WPerm
    have eo : (core.num.U64.wrapping_add n o).val - n.val = o.val := by rw [hv]; omega
    simp only [own, P.nreg _ hin, ntfnOwner, eo, if_neg h24]
    rw [show L.mem s (fld n 24#u64) = L.mem s (ntfnBtA n) by rw [ebt]]
    rcases hb with e | e
    · rw [e, if_neg P.h0]; exact P.nlk
    · rw [e, if_pos (P.io.hT _ P.io.cT)]; exact P.io.curAff
  exact ⟨⟨ha, P.io.region_kernel (Or.inl (by rw [P.nreg _ hin]; simp)), Or.inl hw⟩, ha, hw⟩

/-- `n`'s `BOUND_TCB`: gate-owned, readable. -/
theorem NbwPre.nbt : IoRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) := by
  obtain ⟨n64, nf⟩ := P.nfit
  have hv := wadd_val' (n := n) (o := layout.ntfn.BOUND_TCB) (by simp [layout.ntfn.BOUND_TCB]; omega)
  have hv' : (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB).val = n.val + 24 := by
    rw [hv]; simp [layout.ntfn.BOUND_TCB]
  have hin : InW n 64 (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) := by rw [InW, hv']; omega
  refine ⟨by unfold Aligned; rw [hv']; omega, P.io.region_kernel (Or.inl (by rw [P.nreg _ hin]; simp)), Or.inr ?_⟩
  have eo : (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB).val - n.val = 24 := by rw [hv']; omega
  show own K (L.mem s) _ = .gate
  simp only [own, P.nreg _ hin, ntfnOwner, eo, ↓reduceIte]

/-- `NbwMid.nw` at the entry. -/
theorem NbwPre.nw (hb : L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s) :
    IoRS (st := st) K Locks s (ntfnScA n) ∧ IoRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
      IoWS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
      IoRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.BADGE) := by
  have a := P.nwo hb (o := layout.ntfn.SC) (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC])
  have b := P.nwo hb (o := layout.ntfn.TAIL_STATE) (by simp [layout.ntfn.TAIL_STATE]) (by simp [layout.ntfn.TAIL_STATE])
    (by simp [layout.ntfn.TAIL_STATE])
  have c := P.nwo hb (o := layout.ntfn.BADGE) (by simp [layout.ntfn.BADGE]) (by simp [layout.ntfn.BADGE])
    (by simp [layout.ntfn.BADGE])
  exact ⟨a.1, b.1, b.2, c.1⟩

end

/-- A locked capability slot's cap words are readable (owned by its lock or by the gate). -/
theorem IoPre.slot_lk (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {q : U64} (h : q ∈ K.slots) (hl : Locks s q) :
    IoRS (st := st) K Locks s q ∧ IoRS (st := st) K Locks s (core.num.U64.wrapping_add q 8#u64) := by
  have h8 := P.lay.slot8 q h
  have hf := P.lay.slotf q h  -- a64: `VmLayA` splits x86_64 `slot8`
  have hv : (core.num.U64.wrapping_add q 8#u64).val = q.val + 8 := wadd_val' (by simp; omega)
  have k : ∀ b : U64, InW q 16 b → Aligned b → IoRS (st := st) K Locks s b := fun b hb ha => by
    have hr := P.lay.slotw q h b ⟨hb.1, by have := hb.2; omega⟩
    refine ⟨ha, P.region_kernel (Or.inl (by rw [hr]; simp)), ?_⟩
    by_cases hg : TcbSlot K q ∨ ¬ NullOrFrame (L.mem s q)
    · exact Or.inr (own_slot_gate P.lay h hb hg)
    · left
      push Not at hg
      have h16 : ¬ 16 ≤ b.val - q.val := by have := hb.1; have := hb.2; omega
      show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) b)
      simp only [own, hr, slotOwner, if_neg h16, if_neg hg.1, if_pos hg.2]
      exact hl
  exact ⟨k q ⟨le_refl _, by omega⟩ h8, k _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩ (by unfold Aligned; rw [hv]; omega)⟩

end

end Fl4ProofsA64.P2.PathObl
