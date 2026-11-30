-- GENERATED from Fl4Proofs/P2/FootSlEntry.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line p2sl): the accepted ReplyRecv arm of `handle_syscall_local` at its entry

`sl_rr_entry_foot`: an accepted `handle_syscall_local` of a thread that does
not trap its syscalls (the ReplyRecv arm, fl4-sync's `found = (r, ep)`,
`SlLocks`) writes only `FootSl` words of the entry state `s`: the prefix
(`sl_pre_foot`), then `fastpath.reply_recv_found` from the prefix's state `X`
(`sl_rr_foot`), whose footprint at `X` is one at `s` (`FootSl.pre_mono`, with
the prefix's agreement facts `sl_pre_agree`).

Hypotheses at `s`: the TCBs and the node placed, the current thread a TCB;
at the state `X` the prefix reaches: P1's `BXI`, the placement bundle `RRPl`
of an accepted run, fl4-sync's check that the reply object has no neighbours,
and

* `hy0` [J]: the reply's thread yields to no SC (`FootSlRR`'s module docstring).

AArch64 copy (P2-A64S): a declaration marked `-- a64: dropped` is not ported (its AArch64 statement or body differs,
or AArch64 has it elsewhere with the same statement; `xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.FootSlRR
import Fl4ProofsA64.P1.LocalTimerBase  -- a64: `ut_now` (x86_64 via P1 FastLocalDecline)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type _} {A : Type _} {st : machine.Store S} [L : LawfulStore st] (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **The prefix's state agrees with the entry state** on everything
`FootSl` reads: the kernel base, the core, the TCB words other than
`FAULT_IP`, the current thread and SC, and a placed endpoint's head. -/
theorem sl_pre_agree {T Cs : Set U64} (hA : P0.ArchTotal ar) {s X : S} {a a1 : A}
    (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T)
    (hP : LocalPre (st := st) ar s a (X, a1)) :
    L.ksb X = L.ksb s ∧ L.cpu X = L.cpu s ∧
    (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →  -- a64: 392->528
      L.mem X (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)) ∧
    L.curW X = L.curW s ∧ L.cscW X = L.cscW s ∧
    (∀ ep, EpPlaced T ep → EpOutNodes st Cs X ep → L.cpu X ∈ Cs →
      L.mem X (epHeadA ep) = L.mem s (epHeadA ep)) := by
  obtain ⟨t, nx, s1, et, -, es1, eu⟩ := hP
  have et' : t = L.curW s := by rw [cur_thread_ok] at et; exact (ok_inj_ff et).symm
  subst et'
  have ht' := hT _ hcT
  have e1 := (fun {v : U64} (h : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1) =>
    (by unfold obj.Tcb.set_reg at h; simp only [lift, bind_ok, L.write_eq] at h; exact (ok_inj_ff h).symm :
      s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) es1  -- a64: x86_64 P1 `set_fip_wr`
  have hN1 : NodePlaced st T s1 (L.cpu s1) := by rw [e1, LawfulStore.cpu_wr]; exact hN.wr
  obtain ⟨n1, -, e2⟩ := ut_now ar hA hN1 eu
  try simp only at e2
  obtain ⟨KF, hKF, eKF⟩ := regA_eq ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
  have hKF' : KF.val = 528 := by rw [hKF]; simp [layout.reg.FAULT_IP]  -- a64: 392->528
  have aF : Aligned (regA (L.curW s) layout.reg.FAULT_IP) := by rw [eKF]; exact field_aligned ht' (by omega) (by omega)
  have ag : ∀ b, Aligned b → b ≠ regA (L.curW s) layout.reg.FAULT_IP → b ≠ ctA (L := L) s → b ≠ cnA (L := L) s →
      L.mem X b = L.mem s b := by
    intro b hb h1 h2 h3
    rw [e2, utW_mem hN1 n1 hb (by rw [e1, ctA_wr]; exact h2) (by rw [e1, cnA_wr]; exact h3), e1,
      mem_wr_ne' aF hb (Ne.symm h1)]
  have hk2 : L.ksb X = L.ksb s := by rw [e2, utW_ksb, e1, L.ksb_wr]
  have hc2 : L.cpu X = L.cpu s := by rw [e2, utW_cpu, e1, LawfulStore.cpu_wr]
  have vct : (ctA (L := L) s).val = L.nodeBase s (L.cpu s) + 48 := by
    unfold ctA; rw [nodeAt_val hN (by simp [layout.node.CUR_TIME])]; simp [layout.node.CUR_TIME]
  have vcn : (cnA (L := L) s).val = L.nodeBase s (L.cpu s) + 40 := by
    unfold cnA; rw [nodeAt_val hN (by simp [layout.node.CONSUMED])]; simp [layout.node.CONSUMED]
  have agT : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →  -- a64: 392->528
      L.mem X (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y hy K hK h8 h392
    have hy' := hT y hy
    have vb := field_val hy' hK
    have nd := hN.disj y hy
    refine ag _ (field_aligned hy' hK h8) ?_ ?_ ?_
    · rw [eKF]; exact field_ne hy' ht' hK (by omega) (fun _ => by omega)
    · intro e; have e' := congrArg UScalar.val e; omega
    · intro e; have e' := congrArg UScalar.val e; omega
  have agN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 48 → o.val ≠ 40 →
      L.mem X (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8 h48 h40
    have vo := nodeAt_val hN ho
    refine ag _ (nodeAt_aligned hN ho h8) ?_ ?_ ?_
    · rw [eKF]; exact node_ne_field hN ho hcT ht' (by omega)
    · intro e; have e' := congrArg UScalar.val e; omega
    · intro e; have e' := congrArg UScalar.val e; omega
  refine ⟨hk2, hc2, agT, ?_, ?_, ?_⟩
  · show L.mem X (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD) = _
    rw [hc2, nodeAt_of_ksb hk2]; exact agN _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  · unfold LawfulStore.cscW LawfulStore.nodeA
    rw [hc2, nodeAt_of_ksb hk2]; exact agN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  · intro ep hE hEN hcC
    obtain ⟨vh, -⟩ := sl_ep_vals hE
    have hEN1 := hEN.1 _ hcC
    have nb : L.nodeBase X (L.cpu X) = L.nodeBase s (L.cpu s) := by
      simp only [LawfulStore.nodeBase, hk2, hc2]
    rw [nb] at hEN1
    refine ag _ (ep_aligned hE).1 ?_ ?_ ?_
    · rw [eKF]; exact (sl_ep_ne_field hE hcT ht' (by omega)).1
    · intro e; have e' := congrArg UScalar.val e; rw [vh, vct] at e'; omega
    · intro e; have e' := congrArg UScalar.val e; rw [vh, vcn] at e'; omega

-- a64: dropped sl_rr_entry_foot (AArch64 body differs)

end

end Fl4ProofsA64.P2
