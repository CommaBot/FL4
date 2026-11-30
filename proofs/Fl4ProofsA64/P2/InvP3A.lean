-- GENERATED from Fl4Proofs/P2/../P3/StPostInvAcc.lean by port_p2_a64.py (do not edit; rerun the script)
/-
P3 (line stpost, generations 8–9): **an accepted frame-cap invocation's dispatch-state facts**
(`P1.inv_local_acc`; the P1 side of StPostInvTop's route).

fl4-sync's plan `localinv.plan s n = some p` decides from the invoked cap and the label
(`localinv.plan_with`): a CNode Copy / Mint / Delete runs only on a `CNode` cap, an `X86PageMap`
only on a small, non-device, non-EPT frame cap (read once, `Plan.read_cap`, from a fresh plan:
the words read are the slot's cap words). So:

* `P1.InvLocCap st s lbl sl`: the label is one of the four local labels, a CNode label goes with
  a `CNode` cap in `sl`, the page-map label with a small RAM frame cap (non-EPT).
* `P1.read_cap_new`: `Plan.read_cap` from a plan that has read nothing yet reads the slot's cap
  (`obj.Slot.cap`).
* `P1.plan_with_cap`: `plan_with … lbl slot extra = some p → InvLocCap st s lbl slot`.
* `P1.plan_fieldsW`: `plan_fields` with the `plan_with` call it ends in.
* **`P1.inv_local_acc`**: an accepted `handle_invocation_local … n p` has number `SysCall`, and
  at the general entry's dispatch state (after its `FAULT_IP` write and passing `budget_ok`) the
  current thread is unchanged, the `CAP` lookup finds the plan's slot, and with the message info
  there `InvLocCap` holds (the message-info register and the slot's cap words survive the
  prefix: `reg_keepK`, `found_cap_keep`); at `CNodeDelete` (gen 9) `InvDelDest` holds there.
  `inv_local_same`'s walk, stopped at the budget check.
* (gen 9) `P1.InvDelDest st s t sl`: with the first two message registers (any buffer: they are
  registers, `sarg0_reg` / `sarg1_reg`), the cap in `sl` resolves a target slot holding a small RAM
  frame cap. `P1.plan_with_del`: the plan at `CNodeDelete` gives it at the entry state (the target cap
  read first from a fresh plan, `read_cap_new`; `small_ram_frame`). `P1.target_keep`: the target
  lookup from the cap the `CAP` lookup found, and the target's cap, survive a write that misses the
  cap-slot words the walks reach (`CnOff`'s closure: the invoked CNode is reached from the root,
  `rab_loop_slot`, `rab_loop_congr2`).

No premise added (the placement facts `BXI` / `CnOff` are those of `inv_local_same`).

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P1.LocalInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported InvLocCap

-- a64: not ported lbl_mint_ne_copy, lbl_del_ne_copy, lbl_del_ne_mint, lbl_map_ne_copy, lbl_map_ne_mint, lbl_map_ne_del

/-- (stpost) `Plan.read_cap` from a plan that has read nothing yet reads the slot's cap. -/
theorem read_cap_new {q : localinv.Plan} {s : S} {sl : obj.Slot} {x : capability.Cap × localinv.Plan}
    (hq : q.nseen = 0#usize) (h : localinv.Plan.read_cap st q s sl = ok x) :
    obj.Slot.cap st sl s = ok x.1 := by
  unfold localinv.Plan.read_cap at h
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  obtain ⟨⟨w0, q1⟩, e1, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨i1, ei1, h⟩ := bind_eq_ok h
  obtain ⟨⟨w1, q2⟩, e2, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  have e := ok_inj_ff h
  subst e
  simp only [lift, ok.injEq] at ei ei1
  have hM : localinv.MAX_LOCKS.val = 4 := by unfold localinv.MAX_LOCKS; rfl
  unfold localinv.Plan.read at e1
  have nlt0 : ¬ (q.nseen >= localinv.MAX_LOCKS) := by
    show ¬ (localinv.MAX_LOCKS ≤ q.nseen)
    intro hc; have h2 : localinv.MAX_LOCKS.val ≤ q.nseen.val := hc; rw [hM, hq] at h2; simp at h2
  rw [if_neg nlt0] at e1
  obtain ⟨v0, ev0, e1⟩ := bind_eq_ok e1
  obtain ⟨a0, -, e1⟩ := bind_eq_ok e1
  obtain ⟨n0, en0, e1⟩ := bind_eq_ok e1
  have e1' := ok_inj_ff e1
  simp only [Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl⟩ := e1'
  have hn1 : n0.val = 1 := by
    obtain ⟨z, hze, hzv⟩ := spec_ex_fd (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [hq, hze] at en0
    rw [← ok_inj_ff en0, hzv]; simp
  unfold localinv.Plan.read at e2
  have nlt1 : ¬ (n0 >= localinv.MAX_LOCKS) := by
    show ¬ (localinv.MAX_LOCKS ≤ n0)
    intro hc; have h2 : localinv.MAX_LOCKS.val ≤ n0.val := hc; rw [hM, hn1] at h2; simp at h2
  rw [if_neg nlt1] at e2
  obtain ⟨v1, ev1, e2⟩ := bind_eq_ok e2
  obtain ⟨a1, -, e2⟩ := bind_eq_ok e2
  obtain ⟨n1, -, e2⟩ := bind_eq_ok e2
  have e2' := ok_inj_ff e2
  simp only [Prod.mk.injEq] at e2'
  obtain ⟨rfl, rfl⟩ := e2'
  rw [L.read_eq] at ev0 ev1
  have h0 : i = sl := by
    rw [← ei]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq]; simp only [layout.cte.CAP0.val_eq, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have h1 : i1 = core.num.U64.wrapping_add sl 8#u64 := by
    rw [← ei1]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq, layout.cte.CAP1.val_eq]; rfl
  subst h0 h1
  unfold obj.Slot.cap
  rw [L.read_pair_eq, ok_inj_ff ev0, ok_inj_ff ev1]
  simp only [bind_ok]
  exact ec

-- a64: not ported plan_with_cap

-- a64: not ported plan_fieldsW

-- a64: not ported InvDelDest

theorem sarg0_reg (s : S) (t buf : U64) :
    msg.syscall_arg st s t buf 0#u64 = obj.Tcb.reg st t s layout.reg.X2 := by
  unfold msg.syscall_arg
  rw [if_pos (by simp [msg.N_MSG_REGISTERS])]
  simp [msg.msg_register]

theorem sarg1_reg (s : S) (t buf : U64) :
    msg.syscall_arg st s t buf 1#u64 = obj.Tcb.reg st t s layout.reg.X3 := by
  unfold msg.syscall_arg
  rw [if_pos (by simp [msg.N_MSG_REGISTERS])]
  simp [msg.msg_register]

-- a64: not ported plan_with_del

-- a64: not ported target_keep

end

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

-- a64: not ported inv_local_acc

end

end Fl4ProofsA64.P1
