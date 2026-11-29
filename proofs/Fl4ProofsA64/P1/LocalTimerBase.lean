/-
# P1 (AArch64): the timestamp and decline helpers of the local timer / NBWait entries (line p2a64t)

The x86_64 helpers the AArch64 `TCB_SetTimer` / NBWait / timer-interrupt refinements use that no AArch64
module has. Each is one small lemma over `Fl4CoreA64` and names its x86_64 source:

* `RoT` (x86_64 `P1/FastLocalDecline.lean`): the general entry takes no unknown-syscall branch it
  would not take at the entry (the number is in the native range, or the caller traps its syscalls);
* `ctA_wr`, `cnA_wr`, `wrap_twice`, `utW_twice` (`P1/FastVmDecline.lean`): two timestamp updates are
  the later one, as states, under `StoreExt` [P];
* `utW_placed`, `ut_now`, `budget_ok_utW` (`P1/FastLocalDecline.lean`);
* `lt_tcbK` (`P1/LocalTimer.lean`): a placed TCB's word other than `t`'s `FAULT_IP` (offset 528 on
  AArch64) is kept by the prefix's footprint (`lvr_prefix`);
* **`irq_pre_same`** (x86_64 `P1/LocalTimer.lean`): after the declined timer interrupt's
  `update_timestamp` (`irq_local_decline`) the general interrupt entry runs as from the entry state with
  the Arch value the update left.

x86_64's `prefix_cur_keep` (`P1/FastIoLocal.lean`) is not ported: line p2a64's `lvr_prefix` already gives
the current thread at the post-prefix state.

Premises: `StoreExt` [P] (`utW_twice`, `budget_ok_utW`, `irq_pre_same`; `P1/FastDecline.lean`). No others.
-/
import Fl4ProofsA64.P1.LocalVcpuRun
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

variable (st) in
/-- **The general entry takes no unknown-syscall branch it would not take at the entry**: the number is in
the native range, or the current thread traps its syscalls (flags read at the entry state; x86_64
`P1/FastLocalDecline.lean`). -/
def RoT (s : S) (n : I64) : Prop :=
  (¬ n < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ n > fl4_abi.syscall.SYSCALL_MAX) ∨
    ∃ t f, sched.cur_thread st s = ok t ∧ obj.Tcb.flags st t s = ok f ∧
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true

variable [L : LawfulStore st]

theorem ctA_wr (s : S) (b v : U64) : ctA (L := L) (L.wr s b v) = ctA (L := L) s := by
  unfold ctA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
theorem cnA_wr (s : S) (b v : U64) : cnA (L := L) (L.wr s b v) = cnA (L := L) s := by
  unfold cnA; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]

omit L in
/-- The wrapping sums: `c + (n1 - p) + (n2 - n1) = c + (n2 - p)` (x86_64 `P1/FastVmDecline.lean`). -/
theorem wrap_twice (c p n1 n2 : U64) :
    core.num.U64.wrapping_add (core.num.U64.wrapping_add c (core.num.U64.wrapping_sub n1 p))
      (core.num.U64.wrapping_sub n2 n1) =
    core.num.U64.wrapping_add c (core.num.U64.wrapping_sub n2 p) := by
  apply UScalar.eq_of_val_eq
  have hc := c.hBounds; have hp := p.hBounds; have h1 := n1.hBounds; have h2 := n2.hBounds
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits] at hc hp h1 h2 ⊢
  omega

/-- **Two timestamp updates are the later one** (as states, under `StoreExt` [P]; x86_64
`P1/FastVmDecline.lean`). -/
theorem utW_twice (hX : StoreExt st) {T : Set U64} {s : S} (hN : NodePlaced st T s (L.cpu s)) (n1 n2 : U64) :
    utW (L := L) (utW (L := L) s n1) n2 = utW (L := L) s n2 := by
  obtain ⟨hct, hcn, hne⟩ := ct_cn hN
  have k1 : ctA (L := L) (utW (L := L) s n1) = ctA (L := L) s := by unfold utW; rw [ctA_wr, ctA_wr]
  have k2 : cnA (L := L) (utW (L := L) s n1) = cnA (L := L) s := by unfold utW; rw [cnA_wr, cnA_wr]
  have m1 : L.mem (utW (L := L) s n1) (ctA (L := L) s) = n1 := by
    unfold utW; rw [mem_wr_ne' hcn hct (Ne.symm hne), LawfulStore.mem_wr_same hct]
  have m2 : L.mem (utW (L := L) s n1) (cnA (L := L) s) =
      core.num.U64.wrapping_add (L.mem s (cnA (L := L) s)) (core.num.U64.wrapping_sub n1 (L.mem s (ctA (L := L) s))) := by
    unfold utW; rw [LawfulStore.mem_wr_same hcn]
  generalize hU : utW (L := L) s n1 = U at k1 k2 m1 m2 ⊢
  unfold utW
  rw [k1, k2, m1, m2, wrap_twice, ← hU]
  unfold utW
  rw [wr_comm hX _ _ _ hcn hct (Ne.symm hne), wr_wr hX _ _ _ hct, wr_wr hX _ _ _ hcn]

/-- The node stays placed across a timestamp update (x86_64 `P1/FastLocalDecline.lean`). -/
theorem utW_placed {T : Set U64} {X : S} (hN : NodePlaced st T X (L.cpu X)) (n : U64) :
    NodePlaced st T (utW (L := L) X n) (L.cpu (utW (L := L) X n)) := by
  rw [utW_cpu]; unfold utW; exact hN.wr.wr

/-- **`budget_ok` after a timestamp update is `budget_ok`** (one domain, under `StoreExt` [P]; x86_64
`P1/FastLocalDecline.lean`). -/
theorem budget_ok_utW (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} {X : S}
    (hN : NodePlaced st T X (L.cpu X)) (n1 : U64) (a' : A) :
    syscall.budget_ok st ar (utW (L := L) X n1) a' = syscall.budget_ok st ar X a' := by
  obtain ⟨⟨n2, b2⟩, hn, -⟩ := spec_ex_fd (hA.now a')
  unfold syscall.budget_ok
  rw [update_timestamp_ok ar (utW_placed hN n1) hn, update_timestamp_ok ar hN hn, utW_twice hX hN]

/-- **The prefix's clock reading** (x86_64 `P1/FastLocalDecline.lean`): a timestamp update ending at `r`
read the clock value `n1` with `ar.now a = ok (n1, r.2)` and wrote `utW X n1`. -/
theorem ut_now (hA : P0.ArchTotal ar) {T : Set U64} {X : S} {a : A} {r : S × A}
    (hN : NodePlaced st T X (L.cpu X)) (h : sched.update_timestamp st ar X a = ok r) :
    ∃ n1, ar.now a = ok (n1, r.2) ∧ r.1 = utW (L := L) X n1 := by
  obtain ⟨⟨n1, b1⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar hN hn] at h
  have e := ok_inj_ff h
  subst e
  exact ⟨n1, hn, rfl⟩

/-- A word of a placed TCB other than `t`'s `FAULT_IP` (offset 528), across the prefix's footprint
(x86_64 `P1/LocalTimer.lean` `lt_tcbK`). -/
theorem lt_tcbK {T : Set U64} {s s2 : S} {t : U64} (hT : TcbPlaced T)
    (hN : NodePlaced st T s (L.cpu s)) (htT : t ∈ T)
    (hW : WritesIn st s s2 (fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = ctA (L := L) s ∨
      b = cnA (L := L) s))
    {u K : U64} (huT : u ∈ T) (hK : K.val < 4096) (h8 : K.val % 8 = 0) (hne : u = t → K.val ≠ 528) :
    L.mem s2 (core.num.U64.wrapping_add u K) = L.mem s (core.num.U64.wrapping_add u K) := by
  have hu := hT u huT
  refine hW.mem_eq (field_aligned hu hK h8) ?_
  rintro (e | e | e)
  · exact tcb_word_ne hu (hT t htT) hK (by simp) (fun h => by have := hne h; simp; omega) e
  · exact tcb_node_ne hN huT hu hK (by simp [layout.node.CUR_TIME]) e
  · exact tcb_node_ne hN huT hu hK (by simp [layout.node.CONSUMED]) e

/-- **After a timestamp update the general interrupt entry runs as from the entry state** with the Arch
value the update left (x86_64 `irq_pre_same`; `StoreExt` [P]). -/
theorem irq_pre_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} {s : S}
    (hN : NodePlaced st T s (L.cpu s)) {a : A} {r : S × A} (h : sched.update_timestamp st ar s a = ok r)
    (irq : U64) :
    syscall.handle_interrupt_entry st ar r.1 r.2 irq = syscall.handle_interrupt_entry st ar s r.2 irq := by
  obtain ⟨n1, -, er⟩ := ut_now ar hA hN h
  rw [er]
  obtain ⟨⟨n2, b2⟩, hn, -⟩ := spec_ex_fd (hA.now r.2)
  unfold syscall.handle_interrupt_entry
  rw [update_timestamp_ok ar (utW_placed hN n1) hn, update_timestamp_ok ar hN hn, utW_twice hX hN]

end

end Fl4ProofsA64.P1
