/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the `Err` returns of the non-arch caps** (`Stage3DispBaseA`).

* `NonArchA cap`: the cap kinds outside the arch decoders (Null, Untyped, Endpoint, Notification, Reply, CNode,
  Thread, IRQ handler, Zombie, Domain, SchedContext, SchedControl). IRQ control has its own constructor below.
* `syscall.decode_invocation.errKA`: on such a cap an `Err` other than `Preempted` comes with the entry state and arch
  state (`P3/Stage3ErrKeepA`, `P3/Stage3ErrKeep2A`), whatever the label: the decode checks of every arm, the TCB
  arms' included, come before the caller's Restart, and the perform steps after it fail only by preemption.
* `ErrScopeA.nonArch` / `ErrScopeA.sound`: such an outcome at record level; the spec state is kept (`Out σ' := σ' = σ`).
  The spec decoder's matching error is not stated here (per cap kind).

* `ErrScopeA.irqControl`: an `Err` of the IRQ control cap, the arch state possibly changed by `msi_map`
  (`P3/Stage3ErrIrqA`).

Named premises: [P] `ArchTotal`, `hCs`, `MsiKeepA`; [S] `h1` (`numNodes = 1`: the decoder stalls stall nothing,
`P3/Stage3StallA`). New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeep2A
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3StallA
import Fl4ProofsA64.P3.Stage3ErrIrqA
import Fl4ProofsA64.P3.MachKeepA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.Stage3LiftBodyA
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
    (hcap : NonArchA cap) (hst : StallSitesA st ar s a cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ ErrKeepA s a ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h_ut := @untyped.decode.errKA S A st ar L hA s a
  have h_cn := @cnode.decode.errKA S A st ar L hA s a
  have h_irqh := @interrupt.decode_irq_handler.errKA S A st ar L hA s a
  have h_dom := fun lbl len buf extra => @domain.decode.errKA S A st ar L hA s a lbl len buf extra
  have h_scc := @schedcontext.decode_sched_control.errKA S A st ar L hA s a
  unfold syscall.decode_invocation
  cases cap
  case Thread t =>
    have h_tcb := fun lbl c => tcb.decode.errKA hA s a lbl t c (hst.1 t rfl)
    errk_steps <;> errk_close
  case SchedContext p b =>
    have h_sc := fun lbl call extra => schedcontext.decode.errKA hA s a lbl p call extra (hst.2 p b rfl)
    errk_steps <;> errk_close
  all_goals (simp only [NonArchA] at hcap <;> (try exact hcap.elim) <;> errk_steps <;> errk_close)

end

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The non-arch `Err` returns** (module docstring). -/
inductive ErrScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | nonArch (hA : P0.ArchTotal ar) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hcap : NonArchA (capA st s slot))
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
      (hsl : slot ∈ OS) (e : error.Exc) (s' : S) (a' : A)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Err e, s', a'))
      (hne : e ≠ .Preempted) :
      ErrScopeA AR Z OS ar s a σ lbl len slot blk call don fp buf extra (fun σ' => σ' = σ)
  | irqControl (hA : P0.ArchTotal ar) (hM : MsiKeepA ar AR) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hcap : capA st s slot = .IrqControl) (e : error.Exc) (s' : S)
      (a' : A)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Err e, s', a'))
      (hne : e ≠ .Preempted) :
      ErrScopeA AR Z OS ar s a σ lbl len slot blk call don fp buf extra (fun σ' => σ' = σ)

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The non-arch `Err` group is sound.** -/
theorem ErrScopeA.sound
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : ErrScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | nonArch hA _ _ _ _ _ _ _ _ _ hcap hCs h1 hsl e s' a' hd hne =>
    have hst := J.stallSitesA hCs h1 hsl
    have k := syscall.decode_invocation.errKA hA s a lbl len slot (capA st s slot) blk call don fp buf extra hcap hst
    rw [hd, WP.spec_ok] at k
    have e2 := Prod.mk.inj (k e rfl hne)
    refine ⟨_, s', a', σ, hd, rfl, by rw [e2.1], ?_, fun h => hne (by injection h)⟩
    rw [e2.1, e2.2]
    exact A64RelS3.ofJ J.toJStage3A J.bodyOKA
  | irqControl hA hM _ _ _ _ _ _ _ _ _ hcap e s' a' hd hne =>
    have k := interrupt.decode_irq_control.errKA (st := st) (ar := ar) hA s a (fun a => AR a Z.hw) J.j.1.ar
      (fun irq dev ev cpu => hM.msi_map a irq dev ev cpu _ J.j.1.ar) lbl len slot buf extra
    have hd' := hd
    rw [hcap, decodeIrqControl_programA] at hd'
    rw [hd', WP.spec_ok] at k
    obtain ⟨es, har⟩ := k e rfl hne
    dsimp only at es har
    refine ⟨_, s', a', σ, hd, rfl, by rw [es], ?_, fun h => hne (by injection h)⟩
    rw [es]
    exact A64RelS3.ofJ (J.toJStage3A.arStateA har) J.bodyOKA

end

end

end Fl4ProofsA64.P3
