/-
P3 (AArch64, delete hooks W0; Architect freeze E1/E2/E7, 2026-12-03 04:50Z): **the record the deletion loop carries**.

`P3/CnodeDelWA`'s `DelJWA` pins the ready / release queue ghosts and the hardware root (`JAtZAX` at `Z` but for `G`),
which the finalisers change. So the delete hooks are stated at:

* **`DelXA`** (E2): the unified record `JStage3A` at the loop's MDB ghost `G`, with the queue ghosts `Q` / `R`, the
  hardware root `hw`, the active SCs `Ac`, the IPC buffers `Bf`, the reply `stack` and the view `m` existential, and
  `ParentAdjA` (revoke's [J]);
* **`DelJWQA`** (E1): `DelXA` at the entry state's kernel-state base and CPU;
* **`DelRdA`** (E2): what a final cap of a removable remainder leaves behind, for `DeadExtA` at the slot's emptying: a
  Reply is in no SC's reply stack and names no TCB; an AsidPool is in no ASID-table entry. `Rv` is S4's VCPU part;
* **`DelRzA`** (E2): the TCB of a Thread cap (about to become a zombie) has no VCPU.

Named hypotheses until the merge line's D1 edit puts them into `JStage3A` (E6), with the Gate-1 shapes:
* **[J] `IpcHeapCovA`**: the heap's notifications, endpoints and replies are in the IPC ghosts (converse of
  `UtIpcHeapA`);
* **[J] `ZombieTcbNoVcpuA`**: a TCB under a TCB zombie has no VCPU (carried here as a conjunct of `DelXA`).

**[P] `DelArchA`** (E7): the arch facts the finalisers need beyond `ArchKeepsA` (TLB and cache maintenance) and
`ArchSwFA.execThread` (the store side of `set_vm_root`).

No existing statement changed.
-/
import Fl4ProofsA64.P3.DelHookKindA
import Fl4ProofsA64.P3.CnodeDelWA
import Fl4ProofsA64.P3.CnodeRevokeA
import Fl4ProofsA64.P3.Stage3A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

/-- **[J] The IPC ghosts cover the heap's IPC objects** (module docstring). -/
structure IpcHeapCovA (H : Heap) (N E Rp : Set U64) : Prop where
  ntfn : ∀ p, H p = some .ntfn → p ∈ N
  ep : ∀ p, H p = some .ep → p ∈ E
  reply : ∀ p, H p = some .reply → p ∈ Rp

/-- **[P] The arch facts of the finalisers beyond `ArchKeepsA`** (module docstring): `fpu_release` keeps the arch
relation, and `set_vm_root` leaves it at some hardware root. -/
structure DelArchA {S A : Type} (st : machine.Store S) (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  fpuRelease : ∀ a h (t : U64), AR a h → ar.fpu_release a t ⦃ a' => AR a' h ⦄
  vmRoot : ∀ s a h (t : U64), AR a h → vspace.set_vm_root st ar s a t ⦃ r => ∃ h', AR r.2 h' ⦄

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **[J] A TCB under a TCB zombie has no VCPU** (module docstring). -/
def ZombieTcbNoVcpuA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p n, capA st s u = .Zombie p capability.ZOMBIE_TCB n →
    L.mem s (core.num.U64.wrapping_add p 3664#u64) = 0#u64

/-- **The deletion loop's record** (module docstring). -/
def DelXA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) : DelWA S A := fun s a σ G =>
  (∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : Fl4SpecA64.McState),
    JStage3A st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7
      s a σ m) ∧
  ParentAdjA st G.chains G.par s ∧ ZombieTcbNoVcpuA st OS s

/-- **The loop invariant at the relation, queues and hardware root free** (module docstring). -/
def DelJWQA (s0 : S) (X : DelWA S A) : DelWA S A := fun s a σ G => SameCoreA st s0 s ∧ X s a σ G

/-- **`Rd`**: what the finalisation of a final Reply / AsidPool cap leaves (module docstring; `Rv` is S4's). -/
def DelRdA (Rv : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop) :
    S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop := fun s a σ G x =>
  (∀ r g, capA st s x = .Reply r g → isFinalCap' (absCapA (capA st s x)) σ →
    (∀ p y k, σ.kheap p = some (.schedContext y k) → specPtr r ∉ y.scReplies) ∧ L.mem s (Endp.rTcbA r) = 0#u64) ∧
  (∀ p base, capA st s x = .AsidPool p base → isFinalCap' (absCapA (capA st s x)) σ →
    ∀ i, σ.archState.armAsidTable i ≠ some (specPtr p)) ∧
  (∀ v, capA st s x = .Vcpu v → Rv s a σ G x)

/-- **`Rz`**: the TCB of a Thread slot has no VCPU (module docstring). -/
def DelRzA : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop := fun s _ _ _ x =>
  ∀ t, capA st s x = .Thread t → L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64

variable {st}

/-- A slot whose cap is none of Reply, AsidPool, VCPU is ready. -/
theorem delRdA_other {Rv : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {x : U64}
    (h1 : ∀ r g, capA st s x ≠ .Reply r g) (h2 : ∀ p base, capA st s x ≠ .AsidPool p base)
    (h3 : ∀ v, capA st s x ≠ .Vcpu v) : DelRdA st Rv s a σ G x :=
  ⟨fun r g h => absurd h (h1 r g), fun p base h => absurd h (h2 p base), fun v h => absurd h (h3 v)⟩

/-- **`DelRdA` is `RdTrivHypA`** at every `W`: the caps the loop finalises itself are of none of those kinds. -/
theorem rdTrivHyp_delRdA {th : TypedHeapA} {OS : Set U64} {W : DelWA S A}
    {Rv : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop} :
    RdTrivHypA st th OS W (DelRdA st Rv) := by
  intro s a σ G sl c _ _ _ hc _ hk _ _
  refine delRdA_other (fun r g h => ?_) (fun p base h => ?_) (fun v h => ?_) <;>
    (rw [hc] at h; subst h; exact hk trivial)

end

end

end Fl4ProofsA64.P3
