/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 1): **the CNode `Copy` / `Mint` arm of `decode_invocation` never returns `Err Preempted`**.

`decode_invocation` at a CNode cap runs `cnode.decode`; at `Copy` / `Mint` its only errors are `Sys` errors (the argument-count checks, the target / source
lookups, `ensure_empty_slot`, `copied_cap` and `derive_cap`), so the `Err` arm of the entry's per-run fact `SnRun` is vacuous there.
* **`NPe`**: a result is not `Err Preempted`.
* **`cspace.lookup_slot_for_cnode_op.np`** (and the target / source slot lookups), **`cdt.ensure_empty_slot.np`**, **`cdt.ensure_no_children.np`**,
  **`objects.derive_cap.np`**, **`cnode.copied_cap.np`**: each result is `NPe`.
* **`cnode.decode_copy.np`**, **`cnode.decode.np`** (at `Copy` / `Mint`), **`syscall.decode_invocation.cnNP`** (the `CNode` arm, `first_phase = false`).
Named premises: none (totality of the store only). No [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S3Np
import Fl4ProofsA64.P1.MdbLook

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- **A result that is not `Err Preempted`**. -/
def NPe {α : Type _} (r : core.result.Result α error.Exc) : Prop := ∀ e, r = core.result.Result.Err e → e ≠ error.Exc.Preempted

theorem NPe.ok {α : Type _} (x : α) : NPe (core.result.Result.Ok x : core.result.Result α error.Exc) :=
  fun e h => by cases h

theorem NPe.sys {α : Type _} (k : error.SysError) :
    NPe (core.result.Result.Err (error.Exc.Sys k) : core.result.Result α error.Exc) :=
  fun e h => by cases h; intro h'; cases h'

theorem NPe.err {α β : Type _} {e : error.Exc} (h : NPe (core.result.Result.Err e : core.result.Result α error.Exc)) :
    NPe (core.result.Result.Err e : core.result.Result β error.Exc) :=
  fun e' hh => by cases hh; exact h _ rfl

/-- `ensure_empty_slot` never returns `Err Preempted`. -/
theorem cdt.ensure_empty_slot.np (s : S) (slot : obj.Slot) :
    cdt.ensure_empty_slot st s slot ⦃ r => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.ensure_empty_slot
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st slot s hS) fun c _ => ?_
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 c) fun b _ => ?_
  split
  · exact (WP.spec_ok _).2 (NPe.ok _)
  · exact (WP.spec_ok _).2 (NPe.sys _)

/-- `ensure_no_children` never returns `Err Preempted`. -/
theorem cdt.ensure_no_children.np (s : S) (slot : obj.Slot) :
    cdt.ensure_no_children st s slot ⦃ r => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.ensure_no_children
  refine WP.spec_bind (P0.obj.Slot.next.p0 st slot s hS) fun nx _ => ?_
  refine WP.spec_bind (P0.obj.Slot.is_null.p0 nx) fun b _ => ?_
  split
  · exact (WP.spec_ok _).2 (NPe.ok _)
  · refine WP.spec_bind (P0.cdt.is_mdb_parent_of.p0 st s slot nx hS) fun b1 _ => ?_
    split
    · exact (WP.spec_ok _).2 (NPe.sys _)
    · exact (WP.spec_ok _).2 (NPe.ok _)

/-- The CNode-op slot lookups never return `Err Preempted` (their errors are `FailedLookup` / `RangeError`). -/
theorem cspace.lookup_slot_for_cnode_op.np (s : S) (is_source : Bool) (root : capability.Cap) (cptr depth : U64) :
    cspace.lookup_slot_for_cnode_op st s is_source root cptr depth ⦃ r => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cspace.lookup_slot_for_cnode_op
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun b _ => ?_
  · split <;> exact (WP.spec_ok _).2 trivial
  split
  · split
    · exact (WP.spec_ok _).2 (NPe.sys _)
    · split
      · exact (WP.spec_ok _).2 (NPe.sys _)
      · refine WP.spec_bind (P0.cspace.resolve_address_bits.p0 st s root cptr depth hS) fun r _ => ?_
        rcases r with r1 | lf
        · dsimp only
          split
          · exact (WP.spec_ok _).2 (NPe.sys _)
          · exact (WP.spec_ok _).2 (NPe.ok _)
        · exact (WP.spec_ok _).2 (NPe.sys _)
  · exact (WP.spec_ok _).2 (NPe.sys _)

theorem cspace.lookup_target_slot.np (s : S) (root : capability.Cap) (cptr depth : U64) :
    cspace.lookup_target_slot st s root cptr depth ⦃ r => NPe r ⦄ := by
  unfold cspace.lookup_target_slot
  exact cspace.lookup_slot_for_cnode_op.np s false root cptr depth

theorem cspace.lookup_source_slot.np (s : S) (root : capability.Cap) (cptr depth : U64) :
    cspace.lookup_source_slot st s root cptr depth ⦃ r => NPe r ⦄ := by
  unfold cspace.lookup_source_slot
  exact cspace.lookup_slot_for_cnode_op.np s true root cptr depth

/-- `derive_cap` never returns `Err Preempted`. -/
theorem objects.derive_cap.np (s : S) (slot : obj.Slot) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => NPe r ⦄ := by
  unfold objects.derive_cap
  split <;> (try split) <;> first
    | exact (WP.spec_ok _).2 (NPe.ok _)
    | exact (WP.spec_ok _).2 (NPe.sys _)
    | skip
  refine WP.spec_bind (cdt.ensure_no_children.np s slot) fun r hr => ?_
  rcases r with u | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact (WP.spec_ok _).2 (NPe.ok _)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (NPe.err hr)

/-- `copied_cap` never returns `Err Preempted`. -/
theorem cnode.copied_cap.np (s : S) (lbl len buf : U64) (src : obj.Slot) (src_cap : capability.Cap) :
    cnode.copied_cap st s lbl len buf src src_cap ⦃ r => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cnode.copied_cap
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  have derive : ∀ c : capability.Cap, (do
      let r1 ← objects.derive_cap st s src c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, false))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (capability.Cap × Bool) (core.convert.FromSame error.Exc) residual) ⦃ r => NPe r ⦄ := by
    intro c
    refine WP.spec_bind (objects.derive_cap.np s src c) fun r1 h1 => ?_
    rcases r1 with v | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact (WP.spec_ok _).2 (NPe.ok _)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      exact (WP.spec_ok _).2 (NPe.err h1)
  split
  · split
    · simp only [error.truncated]; exact (WP.spec_ok _).2 (NPe.sys _)
    · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun i _ => ?_
      refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun r _ => ?_
      refine WP.spec_bind (P0.capability.mask_cap_rights.p0 r src_cap) fun c _ => ?_
      exact derive c
  · split
    · split
      · simp only [error.truncated]; exact (WP.spec_ok _).2 (NPe.sys _)
      · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun i _ => ?_
        refine WP.spec_bind (P0.capability.Rights.from_word.p0 i) fun r _ => ?_
        refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun data _ => ?_
        refine WP.spec_bind (P0.capability.mask_cap_rights.p0 r src_cap) fun c _ => ?_
        refine WP.spec_bind (P0.objects.update_cap_data.p0 false data c) fun c1 _ => ?_
        exact derive c1
    · split
      · exact (WP.spec_ok _).2 (NPe.ok _)
      · split
        · simp only [error.truncated]; exact (WP.spec_ok _).2 (NPe.sys _)
        · refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun data _ => ?_
          refine WP.spec_bind (P0.objects.update_cap_data.p0 true data src_cap) fun c _ => ?_
          exact (WP.spec_ok _).2 (NPe.ok _)

set_option maxHeartbeats 2000000 in
/-- `decode_copy` never returns `Err Preempted`. -/
theorem cnode.decode_copy.np (s : S) (lbl len buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (dest : obj.Slot) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => NPe r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cnode.decode_copy
  simp only [error.illegal, error.truncated, cnode.missing_source, bind_ok]
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl _ => ?_
  simp only [obj.Slot.is_null, bind_ok]
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun si _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun sd _ => ?_
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st sl s hS) fun src_root _ => ?_
  refine WP.spec_bind (cdt.ensure_empty_slot.np s dest) fun r1 h1 => ?_
  rcases r1 with u | e1
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (NPe.err h1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (cspace.lookup_source_slot.np s src_root si sd) fun r2 h2 => ?_
  rcases r2 with v | e2
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (NPe.err h2)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st v s hS) fun src_cap _ => ?_
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 src_cap) fun b1 _ => ?_
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  refine WP.spec_bind (cnode.copied_cap.np s lbl len buf v src_cap) fun r3 h3 => ?_
  rcases r3 with ⟨nc, mv⟩ | e3
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (NPe.err h3)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 nc) fun b2 _ => ?_
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  refine WP.spec_bind (P0.sched.set_thread_state.p0 st s _ _ hS) fun s2 _ => ?_
  split
  · refine WP.spec_bind (P0.cdt.move_cap.p0 st s2 nc v dest hS) fun s3 _ => ?_
    exact (WP.spec_ok _).2 (NPe.ok _)
  · refine WP.spec_bind (P0.cdt.insert_with_cap.p0 st s2 nc src_cap v dest hS) fun s3 _ => ?_
    exact (WP.spec_ok _).2 (NPe.ok _)

set_option maxHeartbeats 2000000 in
/-- `cnode.decode` at Copy / Mint never returns `Err Preempted`. -/
theorem cnode.decode.np (s : S) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (c : capability.Cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r _ _ => NPe r ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨hl1, hl2⟩ := lbl_cm lbl (hl.elim Or.inl fun h => Or.inr (Or.inl h))
  unfold cnode.decode
  simp only [error.illegal, error.truncated, bind_ok]
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  split
  · exact (WP.spec_ok _).2 (NPe.sys _)
  refine WP.spec_bind (sched.cur_thread.spec s) fun ct _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dep _ => ?_
  refine WP.spec_bind (cspace.lookup_target_slot.np s c idx dep) fun r hr => ?_
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (NPe.err hr)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try rw [if_pos hl1, if_pos hl2]
  refine WP.spec_bind (cnode.decode_copy.np s lbl len buf extra v) fun r2 h2 => ?_
  rcases r2 with ⟨r1, s1⟩
  exact (WP.spec_ok _).2 h2

/-- **The CNode arm of `decode_invocation` at Copy / Mint never returns `Err Preempted`** (module docstring). -/
theorem syscall.decode_invocation.cnNP (s : S) (a : A) {lbl len slot : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) {p r gs g : U64}
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) blk call don false buf extra ⦃ r _ _ => NPe r ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact cnode.decode.np s a hl _ extra

end Fl4ProofsA64.P1.W7.R.ST
