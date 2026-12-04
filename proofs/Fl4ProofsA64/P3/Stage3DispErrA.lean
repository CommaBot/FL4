/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the `Err` returns of the non-arch caps** (`Stage3DispBaseA`).

* `NonArchA cap`: the cap kinds outside the arch decoders (Null, Untyped, Endpoint, Notification, Reply, CNode,
  Thread, IRQ handler, Zombie, Domain, SchedContext, SchedControl). IRQ control is left out: its MSI path calls
  `msi_map`, which changes the arch state, before returning an `Err`.
* `syscall.decode_invocation.errKA`: on such a cap an `Err` other than `Preempted` comes with the entry state and arch
  state (`P3/Stage3ErrKeepA`, `P3/Stage3ErrKeep2A`), whatever the label: the decode checks of every arm, the TCB
  arms' included, come before the caller's Restart, and the perform steps after it fail only by preemption.
* `ErrScopeA.nonArch` / `ErrScopeA.sound`: such an outcome at record level; the spec state is kept (`Out σ' := σ' = σ`).
  The spec decoder's matching error is not stated here (per cap kind).

Named premises: [P] `ArchTotal`; [S] `hst` (the remote stall of every thread is a no-op at the entry state, as the
Lift 3 arms). New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeep2A
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

/-- The cap kinds outside the arch decoders (module docstring). -/
def NonArchA : capability.Cap → Prop
  | .Null | .Untyped .. | .Endpoint .. | .Notification .. | .Reply .. | .CNode .. | .Thread _
  | .IrqHandler _ | .Zombie .. | .Domain | .SchedContext .. | .SchedControl _ => True
  | _ => False

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 8000000 in
/-- **A non-arch decode's `Err` other than `Preempted` keeps the state** (module docstring). -/
theorem syscall.decode_invocation.errKA (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len : U64) (slot : obj.Slot)
    (cap : capability.Cap) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hcap : NonArchA cap) (hst : ∀ t, smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ ErrKeepA s a ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h_ut := @untyped.decode.errKA S A st ar L hA s a
  have h_cn := @cnode.decode.errKA S A st ar L hA s a
  have h_tcb := fun lbl t c => @tcb.decode.errKA S A st ar L hA s a lbl t c hst
  have h_irqh := @interrupt.decode_irq_handler.errKA S A st ar L hA s a
  have hst' : ∀ t, smp.remote_tcb_stall st ar s a t ⦃ x => x = (s, a) ⦄ := fun t => by rw [hst t]; exact (WP.spec_ok _).2 rfl
  have h_dom := fun lbl len buf extra => @domain.decode.errKA S A st ar L s a lbl len buf extra hst'
  have h_sc := fun lbl sc call extra => @schedcontext.decode.errKA S A st ar L hA s a lbl sc call extra hst
  have h_scc := @schedcontext.decode_sched_control.errKA S A st ar L hA s a
  unfold syscall.decode_invocation
  cases cap <;> simp only [NonArchA] at hcap <;> (try exact hcap.elim) <;> errk_steps <;> errk_close

end

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The non-arch `Err` returns** (module docstring). -/
inductive ErrScopeA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | nonArch (hA : P0.ArchTotal ar) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hcap : NonArchA (capA st s slot))
      (hst : ∀ t, smp.remote_tcb_stall st ar s a t = ok (s, a)) (e : error.Exc) (s' : S) (a' : A)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Err e, s', a'))
      (hne : e ≠ .Preempted) :
      ErrScopeA AR ar s a σ lbl len slot blk call don fp buf extra (fun σ' => σ' = σ)

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The non-arch `Err` group is sound.** -/
theorem ErrScopeA.sound
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : ErrScopeA st AR ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | nonArch hA _ _ _ _ _ _ _ _ _ hcap hst e s' a' hd hne =>
    have k := syscall.decode_invocation.errKA hA s a lbl len slot (capA st s slot) blk call don fp buf extra hcap hst
    rw [hd, WP.spec_ok] at k
    have e2 := Prod.mk.inj (k e rfl hne)
    refine ⟨_, s', a', σ, hd, rfl, ?_⟩
    rw [e2.1, e2.2]
    exact A64RelS3.ofJ J.toJStage3A

end

end

end Fl4ProofsA64.P3
