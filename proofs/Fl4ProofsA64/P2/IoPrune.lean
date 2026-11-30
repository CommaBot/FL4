-- GENERATED from Fl4Proofs/P2/IoPrune.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the I/O port body pruned to its I/O port arm (line hpzf)

`IsProg (ioBody S number) p ∧ NoZero p` is false (`handoff/hpz.md`): on an arbitrary store
`handle_invocation`'s re-read of `CUR_THREAD` after the prefix writes can name another thread, whose
CSpace holds any cap, so `decode_invocation` reaches every arm (`zero`, `clear_free`, `vcpu_sync`).
The bridge needs the program premise only on stores narrowing the path's lawful store and from the
entry states and their alternatives (`PathBridge`, `IsProgOn`). There the re-read agrees, and the body is
`ioBodyP`, the same body with `decode_invocation` cut to its I/O port arm:

* `decIo` / `hinvIo` / `ioTailP` / `ioBodyP`: the extracted text of `decode_invocation` /
  `handle_invocation` / `ioTail` (`AccessIoPath`) / `handle_ioport_local` with the one call replaced
  (every non-I/O-port cap is `fail`); generic in the Store and Arch instances, so a tree of `ioBodyP` is
  a tree of a body with no `zero` / `clear_free` / `vcpu_sync` / `vcpu_release` in its call closure
  (checked by script over `Funs.lean`: 402 functions, of which 385 are in the closure of the five other
  local paths and 17 are the I/O port path's own);
* `hinv_eq`: on any store, `handle_invocation` is `hinvIo` when the re-read thread is `t` and the cap
  `t`'s lookup finds is an I/O port cap; `ioTail_eq`: `ioTail` is `ioTailP` when, after the prefix's
  writes, the re-read thread is the entry's (a passing `invocation_ok` at the same state and thread gives
  the cap, `inv_true_m`: two runs of the same `Result` term on the same store and state agree);
* `Nar` transfers (`cur_thread_nar`, `set_reg_nar`, `update_timestamp_nar`): on a store narrowing `st`
  these steps answer as on `st` or fail;
* `io_prune`: on every store narrowing `st`, from every entry state (`IoPre`) and every alternative of
  one, `handle_ioport_local` is `ioBodyP` (the prefix writes `FAULT_IP`, `CUR_TIME`, `CONSUMED`, none of
  them `CUR_THREAD`: `prefix_writes`, `pre_node`; at an alternative, `CUR_THREAD` is in `IoRS`);
* `io_isProgOn`: hence `IsProg (ioBodyP S number) p` gives the relativised premise of `E2E.LocalPath`.

Premises: `hA` (Arch totality), `hPE` (`Pre` gives `IoPre`). None new.

AArch64 copy (P2-A64NB): the declarations the invocation local path uses (P2-A64I); a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoMv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

/-! ## The pruned body -/

section defs
variable {S : Type}

-- a64: not ported decIo

-- a64: not ported hinvIo

-- a64: not ported ioTailP

-- a64: not ported ioBodyP

end defs

/-! ## Equal where the cap is an I/O port cap -/

section eqs
variable {S : Type}

-- a64: not ported inv_true_m

-- a64: not ported hinv_eq

-- a64: not ported ioTail_eq

end eqs

/-! ## Steps on a narrowing store -/

section nar
variable {S : Type} {st m : machine.Store S}

theorem Narrow.ksb' (N : Narrow st m) (s : S) : Nar (m.ks_base s) (st.ks_base s) := by
  rw [N.ksb]; exact .refl _

theorem Narrow.cpu' (N : Narrow st m) (s : S) : Nar (m.cur_cpu s) (st.cur_cpu s) := by
  rw [N.cpu]; exact .refl _

theorem Nar.ite2 {T : Type} {c : Prop} [Decidable c] {x' x y' y : Result T} (h1 : c → Nar x' x)
    (h2 : ¬ c → Nar y' y) : Nar (if c then x' else y') (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h1 h
  · rw [if_neg h, if_neg h]; exact h2 h

/-- Walks two copies of one extracted body, on a narrowing store and on `st`. -/
macro "nar_walk" N:term : tactic => `(tactic| repeat' (first
  | exact Nar.refl _
  | exact ($N).read _ _
  | exact ($N).write _ _ _
  | exact Narrow.ksb' $N _
  | exact Narrow.cpu' $N _
  | (refine Nar.bind ?_ (fun ⟨_, _⟩ _ => ?_); simp only [Aeneas.Std.uncurry_apply_pair])
  | (refine Nar.bind ?_ (fun _ _ => ?_))
  | (refine Nar.ite2 (fun _ => ?_) (fun _ => ?_))))

theorem cur_thread_nar (N : Narrow st m) (s : S) : Nar (sched.cur_thread m s) (sched.cur_thread st s) := by
  unfold sched.cur_thread obj.node_get obj.node_base
  nar_walk N

theorem set_reg_nar (N : Narrow st m) (t : U64) (s : S) (r v : U64) :
    Nar (obj.Tcb.set_reg m t s r v) (obj.Tcb.set_reg st t s r v) := by
  unfold obj.Tcb.set_reg
  nar_walk N

theorem update_timestamp_nar {A : Type} (N : Narrow st m) (ar : machine.Arch A) (s : S) (a : A) :
    Nar (sched.update_timestamp m ar s a) (sched.update_timestamp st ar s a) := by
  unfold sched.update_timestamp sched.cur_time sched.consumed sched.set_consumed sched.domain_time
    obj.node_get obj.node_set obj.node_base obj.ks_set obj.ks_get
  nar_walk N

end nar

/-! ## The pruning on the bridge's stores and states -/

section prune
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

-- a64: not ported io_prune

-- a64: not ported io_isProgOn

end prune

end Fl4ProofsA64.P2.PathObl
