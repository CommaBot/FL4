/-
P1 (aarch64, gen 38): **the Zombie loop over a VSpace-finaliser class** — gen 37's `ZP` loop (QueueZombieP) with
its `VsCap` arm replaced by **any** class `K` of caps whose finalisation, at the states of a typing `Ty`, returns
`(Null, Null)`, writes only `VsR` words and is a `VsZ` step (`FinK`), with `Ty` kept by every `VsZ` step (`TyZ`).
Gen 37's loop is the instance `K = VsCap`, `Ty = VsTy`; QueueVsK gives the instances with ASID pools, device frames
and page-table caps inside covered slots.

* **`ZQ K Vc D Scs Fp I Is y c`** = (`ZS` cap ∧ `ObjOut Fp`) ∨ (`y ∈ Fp` ∧ `K c`); `DomQ`, `XQ`.
* **`finXQ`**: gen 36's `finXS` (with QueueZombieP's `finVZ`, `remP`) for `ZS` caps; for `K` caps `FinK` and
  QueueVsPool's `JV.vsr` (a `VsR` write set keeps `JV`, every `OS` word, the idle word and every `SC` field).
* The loop (QueueZombieP's texts, `VsTy` replaced by `Ty`, `VsTy.keepZ` by `TyZ`): `cdt.cap_swap_for_delete.zq`,
  **`cdt.finalise_slot_deferred.zq`**, **`cdt.delete_deferred.zq`**, **`cdt.finalise_slot_immediate.zq`**,
  **`cdt.delete.zqI`**, **`cdt.delete.zq`**, **`cdt.delete.threadQ`**.

**Gen 39: the step property strengthened.** The loop's texts now run over the weaker class **`FinKT`** (a `K`
finalisation keeps `Ty` itself, need not be an abstract `VsZ` step) and **`TyK`** (`Ty` kept by every step that keeps
each `VsR` word — QueueVsKeep: the non-VSpace steps keep them, `finVK`, `cdt.empty_slot.vk`,
`sched.preemption_point.vk`, `vsk_cw`): **`finXQG`**, `cdt.cap_swap_for_delete.zqG`,
**`cdt.finalise_slot_deferred.zqG`**, **`cdt.delete_deferred.zqG`**, **`cdt.finalise_slot_immediate.zqG`**,
**`cdt.delete.zqIG`**, **`cdt.delete.zqG`**, **`cdt.delete.threadQG`**. Gen 38's statements (over `FinK` / `TyZ`) are
unchanged and are corollaries (`FinK.toT`, `TyZ.toK`). This lets a typing hold a nonzero `VsR` word fixed (a
`HighVSpace` root's entry 511, QueueHiTy), which no abstract `VsZ` step keeps.

`FinK` and `TyZ` are statements about the kernel functions at every `Ty` state, discharged by proved theorems in
every instance (QueueVsK), not premises. Case hypotheses as gen 37's (state-free, or facts of the start state), with
`Ty s` at the start state for `VsTy`. No named premise; new definitions and theorems only.

**Gen 41: `Ty` in the post.** **`cdt.finalise_slot_immediate.zqGT`** and **`cdt.delete.zqIGT`** carry `Ty` to the
end state (the loop's invariant already held it; the final `empty_slot` keeps it by `cdt.empty_slot.vk`); gen 39's
`zqG` / `zqIG` keep their exact statements as corollaries.

**Gen 48: a loop-invariant field.** `LoopM st ar OS D M`: a state predicate `M` kept by each step of the loops — the
finalisation (`fin`), the in-place `Zombie` cap write (`setz`), `cap_swap_for_delete` of two domain slots (`swap`),
the preemption point (`pre`) and `empty_slot` (`emp`) — as Hoare-triple obligations (an `M` needing context, e.g.
`JV`, includes it; `LoopM.and`). The loop proofs now live in **`cdt.finalise_slot_deferred.zqGM`**,
**`cdt.delete_deferred.zqGM`**, **`cdt.finalise_slot_immediate.zqGTM`**, **`cdt.delete.zqIGTM`** (invariant and post
carry `M`); gen 39/41's `zqG` / `zqGT` / `zqIGT` are their `M := True` instances (`LoopM.triv`) with statements
unchanged (script-checked). This is the slot for the MDB facts `MdbLk ∧ RngOneA64 ∧ KindA` (not a `Ty` instance:
they are not kept by every `VsKeep` step); their obligations are listed in the a64 handoff (gen 48).

**Gen 49: the field with context.** `LoopMC st ar OS D C M`: `LoopM`'s obligations each also given `C s` (and `swap`
the `Zombie` in its second slot); the loop proofs moved (not copied) into **`cdt.finalise_slot_deferred.zqGMC`**,
**`cdt.delete_deferred.zqGMC`**, **`cdt.finalise_slot_immediate.zqGTMC`**, **`cdt.delete.zqIGTMC`** at
`C := JV s0`; gen 48's `zqGM` / `zqGTM` / `zqIGTM` are their `LoopM.toC` instances, statements unchanged
(script-checked). The MDB obligations need `JV` (`pre`: `OSKeep`; `emp`: `ks` base), hence the context.

**Gen 50: the field seeing the finalisation.** `LoopMZ st ar OS D C X Zr M`: `LoopMC`'s obligations, `fin` also given
the loop's facts on the finalised cap (`X`, here `XQF`: `ZQ`, `Ty`, `IrqN` at the round's state) and the finality the
loop computed just before (`is_final_capability_with_cap … = ok f`), returning `Zr` of the slot for a `Zombie`
remainder; `setz` given `Canon p` and `Zr`; `zz` (a `Zombie` already in the slot gives `Zr`). The loop proofs moved
(not copied) into **`cdt.finalise_slot_deferred.zqGMZ`**, **`cdt.delete_deferred.zqGMZ`**,
**`cdt.finalise_slot_immediate.zqGTMZ`**, **`cdt.delete.zqIGTMZ`**; gen 49's `zqGMC` / `zqGTMC` / `zqIGTMC` are
their `LoopMC.toZ` instances, statements unchanged (script-checked, `scratch/a64/g50/loopmz.py`). The MDB field's
`fin` / `setz` need exactly this (MdbFin): the finaliser class to know which caps change `OS` words, the finality to
rule out a second cap of the object being turned into a `Zombie`.

**Gen 65: the field with the end facts** (Architect contract of 2026-11-27 22:49Z). `CycE` / **`EndE`** (the slot
null, or a cyclic `Zombie` based at it) and `LoopME st ar OS D C X Zr Em M`: `LoopMZ`'s obligations with `fin`
returning `Em` of the slot when the remainder is removable, `en` (`Em` of a null slot), `emp` given `Em`, and the
immediate loop's decrement its own obligation `setd`, given the slot's `Zombie p t n` and `EndE` of
`slotIdx p (n − 1)`. The loop proofs moved (not copied) into **`cdt.finalise_slot_deferred.zqGME`** (post: `Em` on
`success`, `CycE` otherwise), **`cdt.delete_deferred.zqGME`** (post: `EndE` of the slot on `Ok`),
**`cdt.finalise_slot_immediate.zqGTME`**, **`cdt.delete.zqIGTME`**; gen 50's `zqGMZ` / `delete_deferred.zqGMZ` /
`zqGTMZ` / `zqIGTMZ` are their `LoopMZ.toE` instances, statements unchanged. Checked against cdt.rs `reduce_zombie`:
see `LoopME`'s docstring.

**Gen 93: the next deletion's facts.** **`IrqK kb s s'`** (every IRQ-node slot keeps its cap or is `Null`; `refl`,
`trans`, `oka`, `okd`, `ck`). The immediate loop's proof moved (not copied) into
**`cdt.finalise_slot_immediate.zqGTMEQ`** and the exposed deletion's into **`cdt.delete.zqIGTMEQ`**, whose posts also
return the loop's `DomQ`, idle word, idle `SC` field, `IrqN` and `IrqK` from the start (the loop invariant carries
`IrqK`); `zqGTME` / `zqIGTME` are their corollaries, statements unchanged.

**Gen 100 (step 1.3: `Fp → BufS`).** `ZQ`, `DomQ`, `XQ`, `XQF` take `T` in `Fp`'s place: **`ZQ K … T I Is y c`** =
(`ZS` cap ∧ `∀ p, ObjPtr c p → p ∉ BufS T ∧ y ∉ BufS T`) ∨ `K c` (the ruled `ZQ''`). **`finXQGB`** (`finXQG`'s proof,
moved; `finXQG` its corollary) returns the remainder slot off `BufS T`; `cdt.cap_swap_for_delete.zqG` is `jvB` +
`swapB_of`; the thread tops take `hpF : p ∉ BufS T`, `hxB : x ∉ BufS T`.
**A64-S1A gen 41 (pending window).** `LoopMP`: `LoopME` with the removable finalisation giving only `Pn` of the slot and
`empty_slot` turning `Pn` back into `M`. The four `LoopME` loop proofs moved to `zqGMPE` (deferred), `delete_deferred.zqGMPE`,
`zqGTMPQ` (immediate) and `zqIGTMPQ` (delete); the `LoopME` theorems are their instances at `LoopME.toP`.
-/
import Fl4ProofsA64.P1.QueueZombieP
import Fl4ProofsA64.P1.QueueVsPool
import Fl4ProofsA64.P1.QueueVsKeep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {P3Ok : S → Prop} {U : Set U64}

namespace W7
namespace R
namespace ST

local notation "wa" => core.num.U64.wrapping_add

section zq
variable {OS Vc Ub D : Set U64} {kb : U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The domain class over a finaliser class -/

/-- **The domain class over `K`** (module docstring; gen 100: `ZQ''`, a `ZS` cap whose object and holder slot are
no IPC-buffer slot of `T`, or a `K` cap anywhere). -/
def ZQ (K : capability.Cap → Prop) (Vc D Scs T : Set U64) (I Is y : U64) (c : capability.Cap) : Prop :=
  (ZS Vc D Scs I Is c ∧ ∀ p, ObjPtr c p → p ∉ BufS T ∧ y ∉ BufS T) ∨ K c

def DomQ (st : machine.Store S) [L : LawfulStore st] (K : capability.Cap → Prop) (Vc D Scs T : Set U64)
    (I Is : U64) (s : S) : Prop :=
  ∀ y ∈ D, ∀ c, obj.Slot.cap st y s = ok c → ZQ K Vc D Scs T I Is y c

def XQ (st : machine.Store S) [L : LawfulStore st] (K : capability.Cap → Prop) (Vc D Scs T : Set U64)
    (I Is : U64) (x : U64) (s : S) : Prop :=
  ∀ c, obj.Slot.cap st x s = ok c → ZQ K Vc D Scs T I Is x c

theorem zq_null {I Is y : U64} : ZQ K Vc D Scs T I Is y .Null := Or.inl ⟨zs_null, fun _ hp => (objptr_null hp).elim⟩

theorem zq_z {I Is y p t n : U64} (hcov : ∀ i : U64, i.val < n.val → slotIdx p i ∈ D) (h : p ∉ BufS T)
    (hy : y ∉ BufS T) : ZQ K Vc D Scs T I Is y (.Zombie p t n) :=
  Or.inl ⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨p, _, _, rfl, hcov⟩))), objB_z h hy⟩

theorem DomQ.oka {I Is kb' : U64} {s s' : S} (h : DomQ st K Vc D Scs T I Is s) (hI : ∀ y ∈ D, ¬ IslN kb' y)
    (hDO : D ⊆ OS) (k : OKA st OS kb' s s') : DomQ st K Vc D Scs T I Is s' := fun y hy c hc => by
  rcases k y (hDO hy) with e | e
  · rw [e] at hc; exact h y hy c hc
  · exact absurd e.1 (hI y hy)

theorem DomQ.upd {I Is : U64} {s s' : S} (h : DomQ st K Vc D Scs T I Is s)
    (hk : ∀ y ∈ D, obj.Slot.cap st y s' = obj.Slot.cap st y s ∨
      ∀ c, obj.Slot.cap st y s' = ok c → ZQ K Vc D Scs T I Is y c) :
    DomQ st K Vc D Scs T I Is s' := fun y hy c hc => by
  rcases hk y hy with e | e
  · rw [e] at hc; exact h y hy c hc
  · exact e c hc

theorem XQ.oka {I Is kb' x : U64} {s s' : S} (h : XQ st K Vc D Scs T I Is x s) (hx : x ∈ OS)
    (hxI : ¬ IslN kb' x) (k : OKA st OS kb' s s') : XQ st K Vc D Scs T I Is x s' := fun c hc => by
  rcases k x hx with e | e
  · rw [e] at hc; exact h c hc
  · exact absurd e.1 hxI

/-! ## The finaliser class -/

variable {A : Type _} {ar : machine.Arch A}

/-- **A VSpace-finaliser class over a typing `Ty`**: at a `Ty` state with `ks` base `kb`, finalising a `K` cap (any
finality) returns `(Null, Null)`, writes only `VsR kb Pt` words and is a `VsZ` step. -/
def FinK (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (kb : U64) (Pt : Set U64)
    (Ty : S → Prop) (K : capability.Cap → Prop) : Prop :=
  ∀ (s : S) (a : A) (c : capability.Cap) (fin : Bool), Ty s → L.ksb s = kb → K c →
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      r.1 = (.Null, .Null) ∧ WritesIn st s r.2.1 (VsR kb Pt) ∧ VsZ st kb Pt s r.2.1 ⦄

/-- **`Ty` is kept by every `VsZ` step.** -/
def TyZ (st : machine.Store S) [L : LawfulStore st] (kb : U64) (Pt : Set U64) (Ty : S → Prop) : Prop :=
  ∀ s s', Ty s → VsZ st kb Pt s s' → Ty s'

/-- **A VSpace-finaliser class carrying its typing** (gen 39; the generic loop's class): at a `Ty` state with `ks`
base `kb`, finalising a `K` cap (any finality) returns `(Null, Null)`, writes only `VsR kb Pt` words, and `Ty` holds
after it. Weaker than `FinK` + `TyZ` (`FinK.toT`): the finaliser need not be an abstract `VsZ` step. -/
def FinKT (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (kb : U64) (Pt : Set U64)
    (Ty : S → Prop) (K : capability.Cap → Prop) : Prop :=
  ∀ (s : S) (a : A) (c : capability.Cap) (fin : Bool), Ty s → L.ksb s = kb → K c →
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      r.1 = (.Null, .Null) ∧ WritesIn st s r.2.1 (VsR kb Pt) ∧ Ty r.2.1 ⦄

/-- **`Ty` is kept by every step keeping each `VsR` word** (gen 39; weaker than `TyZ`, `TyZ.toK`). -/
def TyK (st : machine.Store S) [L : LawfulStore st] (kb : U64) (Pt : Set U64) (Ty : S → Prop) : Prop :=
  ∀ s s', Ty s → VsKeep st kb Pt s s' → Ty s'

theorem TyZ.toK {kb : U64} (h : TyZ st kb Pt Ty) : TyK st kb Pt Ty := fun s s' hy k => h s s' hy k.vsz

/-- **A loop-invariant field** (gen 48): a state predicate `M` kept by each step of the Zombie loops below — the
finalisation, the in-place `Zombie` cap write, `cap_swap_for_delete` of two slots of the domain, the preemption point
and `empty_slot` — stated as Hoare-triple obligations on the kernel functions. `M := True` (`LoopM.triv`) gives back
the loops' earlier statements; an `M` that needs context (e.g. `JV`) includes it. -/
structure LoopM (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS D : Set U64) (M : S → Prop) :
    Prop where
  fin : ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), M s → x ∈ OS → obj.Slot.cap st x s = ok c →
    objects.finalise_cap st ar s a c f false ⦃ r => M r.2.1 ⦄
  setz : ∀ (s : S) (x p t n : U64), M s → x ∈ OS → obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => M s' ⦄
  swap : ∀ (s : S) (p y : U64), M s → p ∈ D → y ∈ D → p ≠ y → cdt.cap_swap_for_delete st s p y ⦃ s' => M s' ⦄
  pre : ∀ (s : S) (a : A), M s → sched.preemption_point st ar s a ⦃ r => M r.2.1 ⦄
  emp : ∀ (s : S) (a : A) (x : U64) (cl : capability.Cap), M s → x ∈ OS → ClOK cl →
    cdt.empty_slot st ar s a x cl ⦃ r => M r.1 ⦄

/-- The trivial field. -/
theorem LoopM.triv (hP : P0.ArchTotal ar) : LoopM st ar OS D (fun _ => True) where
  fin s a _ c f _ _ _ := WP.spec_mono (P0.objects.finalise_cap.p0 st ar s a c f false L.total hP) fun _ _ => trivial
  setz s x _ _ _ _ _ := WP.spec_mono (P0.obj.Slot.set_cap.p0 st x s _ L.total) fun _ _ => trivial
  swap s p y _ _ _ _ := WP.spec_mono (P0.cdt.cap_swap_for_delete.p0 st s p y L.total) fun _ _ => trivial
  pre s a _ := WP.spec_mono (P0.sched.preemption_point.p0 st ar s a L.total hP) fun _ _ => trivial
  emp s a x cl _ _ _ := WP.spec_mono (P0.cdt.empty_slot.p0 st ar s a x cl L.total hP) fun _ _ => trivial

/-- Two fields together. -/
theorem LoopM.and {M1 M2 : S → Prop} (h1 : LoopM st ar OS D M1) (h2 : LoopM st ar OS D M2) :
    LoopM st ar OS D (fun s => M1 s ∧ M2 s) where
  fin s a x c f m hx hc := WP.spec_and (h1.fin s a x c f m.1 hx hc) (h2.fin s a x c f m.2 hx hc)
  setz s x p t n m hx := WP.spec_and (h1.setz s x p t n m.1 hx) (h2.setz s x p t n m.2 hx)
  swap s p y m hp hy hne := WP.spec_and (h1.swap s p y m.1 hp hy hne) (h2.swap s p y m.2 hp hy hne)
  pre s a m := WP.spec_and (h1.pre s a m.1) (h2.pre s a m.2)
  emp s a x cl m hx hc := WP.spec_and (h1.emp s a x cl m.1 hx hc) (h2.emp s a x cl m.2 hx hc)

/-- **A loop-invariant field with context** (gen 49): `LoopM`'s obligations, each also given `C s` (the loops
instantiate `C` with their own `JV` at `s0`, which carries `ks` base and the slot typing), `swap` also given the
`Zombie` its second slot holds (cdt.rs:257–262: `slot` was just rewritten to the `Zombie`). `LoopM.toC`: every
`LoopM` field is one. -/
structure LoopMC (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS D : Set U64)
    (C M : S → Prop) : Prop where
  fin : ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), C s → M s → x ∈ OS →
    obj.Slot.cap st x s = ok c → objects.finalise_cap st ar s a c f false ⦃ r => M r.2.1 ⦄
  setz : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => M s' ⦄
  swap : ∀ (s : S) (p y : U64), C s → M s → p ∈ D → y ∈ D → p ≠ y →
    (∃ p' t n, obj.Slot.cap st y s = ok (.Zombie p' t n)) → cdt.cap_swap_for_delete st s p y ⦃ s' => M s' ⦄
  pre : ∀ (s : S) (a : A), C s → M s → sched.preemption_point st ar s a ⦃ r => M r.2.1 ⦄
  emp : ∀ (s : S) (a : A) (x : U64) (cl : capability.Cap), C s → M s → x ∈ OS → ClOK cl →
    cdt.empty_slot st ar s a x cl ⦃ r => M r.1 ⦄

/-- A context-free field is a field with any context. -/
theorem LoopM.toC {M : S → Prop} (h : LoopM st ar OS D M) (C : S → Prop) : LoopMC st ar OS D C M where
  fin s a x c f _ m hx hc := h.fin s a x c f m hx hc
  setz s x p t n _ m hx := h.setz s x p t n m hx
  swap s p y _ m hp hy hne _ := h.swap s p y m hp hy hne
  pre s a _ m := h.pre s a m
  emp s a x cl _ m hx hc := h.emp s a x cl m hx hc

/-- **The loop's facts on the cap it finalises** (gen 50; `LoopMZ`'s `X` in the loops below): a `ZQ` cap at the
round's idle word and idle `SC` field, `Ty` and `IrqN` at the round's state. -/
abbrev XQF (st : machine.Store S) [L : LawfulStore st] (K : capability.Cap → Prop) (Vc D Scs T : Set U64)
    (Ty : S → Prop) (kb : U64) (s : S) (x : U64) (c : capability.Cap) : Prop :=
  ZQ K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x c ∧ Ty s ∧ IrqN st kb s

/-- **A loop-invariant field with the finalisation's facts** (gen 50): `LoopMC`'s obligations, `fin` also given the
loop's facts `X s x c` on the cap and the finality just computed (cdt.rs: `is_final_capability_with_cap` before
`finalise_cap`), and returning, for a `Zombie p t _` remainder, `Zr` of the slot at the end state; `setz` (the
`Zombie` write right after, or the shrunk `Zombie` of the immediate loop) given `Canon p` and `Zr`; `zz`: a slot
holding `Zombie p t _` satisfies `Zr` (the immediate loop's second write, cdt.rs: only when the slot still holds the
same `Zombie`). `LoopMC.toZ`: every `LoopMC` field is one (`Zr := True`). -/
structure LoopMZ (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS D : Set U64)
    (C : S → Prop) (X : S → U64 → capability.Cap → Prop) (Zr : S → U64 → U64 → U64 → Prop) (M : S → Prop) :
    Prop where
  fin : ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), C s → M s → x ∈ OS →
    obj.Slot.cap st x s = ok c → X s x c → cdt.is_final_capability_with_cap st s x c = ok f →
    objects.finalise_cap st ar s a c f false ⦃ r => M r.2.1 ∧ ∀ p t n, r.1.1 = .Zombie p t n → Zr r.2.1 x p t ⦄
  zz : ∀ (s : S) (x p t n : U64), obj.Slot.cap st x s = ok (.Zombie p t n) → Zr s x p t
  setz : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → Canon p → Zr s x p t →
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => M s' ⦄
  swap : ∀ (s : S) (p y : U64), C s → M s → p ∈ D → y ∈ D → p ≠ y →
    (∃ p' t n, obj.Slot.cap st y s = ok (.Zombie p' t n)) → cdt.cap_swap_for_delete st s p y ⦃ s' => M s' ⦄
  pre : ∀ (s : S) (a : A), C s → M s → sched.preemption_point st ar s a ⦃ r => M r.2.1 ⦄
  emp : ∀ (s : S) (a : A) (x : U64) (cl : capability.Cap), C s → M s → x ∈ OS → ClOK cl →
    cdt.empty_slot st ar s a x cl ⦃ r => M r.1 ⦄

/-- A `LoopMC` field is a `LoopMZ` field with any `X` and `Zr := True`. -/
theorem LoopMC.toZ {C M : S → Prop} (h : LoopMC st ar OS D C M) (X : S → U64 → capability.Cap → Prop) :
    LoopMZ st ar OS D C X (fun _ _ _ _ => True) M where
  fin s a x c f hC m hx hc _ _ := WP.spec_mono (h.fin s a x c f hC m hx hc) fun _ m' => ⟨m', fun _ _ _ _ => trivial⟩
  zz _ _ _ _ _ _ := trivial
  setz s x p t n hC m hx _ _ := h.setz s x p t n hC m hx
  swap s p y hC m hp hy hne hz := h.swap s p y hC m hp hy hne hz
  pre s a hC m := h.pre s a hC m
  emp s a x cl hC m hx hc := h.emp s a x cl hC m hx hc

/-- (gen 65) **A cyclic `Zombie` in slot `y`** (cdt.rs `finalise_slot_deferred`'s `success = false` exit: the remainder
is a `Zombie` based at the slot itself and not removable). -/
def CycE (st : machine.Store S) [L : LawfulStore st] (y : U64) (s : S) : Prop :=
  ∃ p t n, obj.Slot.cap st y s = ok (.Zombie p t n) ∧ p = y ∧ cdt.cap_removable (.Zombie p t n) y = ok false

/-- (gen 65) **The end slot after `delete_deferred`**: null (emptied) or a cyclic `Zombie` (`CycE`). -/
def EndE (st : machine.Store S) [L : LawfulStore st] (y : U64) (s : S) : Prop :=
  obj.Slot.cap st y s = ok .Null ∨ CycE st y s

/-- (gen 65) **A loop-invariant field with the end facts** (Architect contract of 2026-11-27 22:49Z, `LoopME`):
`LoopMZ`'s obligations, with `fin` also returning `Em` of the slot whenever the remainder is removable (the slot is
then emptied with its cap still in place) and `en` giving `Em` of a null slot; `emp` receives `Em` of the emptied
slot; the immediate loop's decrement `Zombie p t n → Zombie p t (n − 1)` is its own obligation `setd`, given the slot
still holding `Zombie p t n` and **`EndE` of the end slot `slotIdx p (n − 1)`** (null or a cyclic `Zombie`: the
strengthened `delete_deferred` post). cdt.rs `reduce_zombie`: the decrement happens only when the slot still holds the
same `Zombie` after `delete_deferred(end)`; if `end` were the slot itself it would then be null or a cyclic `Zombie`
based there, neither the same `Zombie` (its base `p` ≠ slot, else count 1 and removable), so no `Zombie p t (n − 1)`
is left at index `n − 1`. `Zr` also sees the `Zombie`'s count, `swap` the `Zombie` (count > 0) based at its first slot. `LoopMZ.toE`: every
`LoopMZ` field is one (`Em := True`, `setd` from `setz` + `zz`). (gen 104) `setd` is also given `n ≠ 0` (the loop
decrements only a non-removable `Zombie`; MdbCtOff's field needs it: the decrement of a count-0 `Zombie` would wrap). -/
structure LoopME (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS D : Set U64)
    (C : S → Prop) (X : S → U64 → capability.Cap → Prop) (Zr : S → U64 → U64 → U64 → U64 → Prop)
    (Em : S → U64 → Prop) (M : S → Prop) : Prop where
  fin : ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), C s → M s → x ∈ OS →
    obj.Slot.cap st x s = ok c → X s x c → cdt.is_final_capability_with_cap st s x c = ok f →
    objects.finalise_cap st ar s a c f false ⦃ r => M r.2.1 ∧ (∀ p t n, r.1.1 = .Zombie p t n → Zr r.2.1 x p t n) ∧
      (cdt.cap_removable r.1.1 x = ok true → Em r.2.1 x) ⦄
  en : ∀ (s : S) (x : U64), obj.Slot.cap st x s = ok .Null → Em s x
  setz : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → Canon p → Zr s x p t n →
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => M s' ⦄
  setd : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → Canon p → obj.Slot.cap st x s = ok (.Zombie p t n) →
    EndE st (slotIdx p (core.num.U64.wrapping_sub n 1#u64)) s → n ≠ 0#u64 →
    obj.Slot.set_cap st x s (.Zombie p t (core.num.U64.wrapping_sub n 1#u64)) ⦃ s' => M s' ⦄
  swap : ∀ (s : S) (p y : U64), C s → M s → p ∈ D → y ∈ D → p ≠ y →
    (∃ t n, obj.Slot.cap st y s = ok (.Zombie p t n) ∧ 0 < n.val) → cdt.cap_swap_for_delete st s p y ⦃ s' => M s' ⦄
  pre : ∀ (s : S) (a : A), C s → M s → sched.preemption_point st ar s a ⦃ r => M r.2.1 ⦄
  emp : ∀ (s : S) (a : A) (x : U64) (cl : capability.Cap), C s → M s → x ∈ OS → ClOK cl → Em s x →
    cdt.empty_slot st ar s a x cl ⦃ r => M r.1 ⦄

/-- A `LoopMZ` field is a `LoopME` field with `Em := True`. -/
theorem LoopMZ.toE {C M : S → Prop} {X : S → U64 → capability.Cap → Prop} {Zr : S → U64 → U64 → U64 → Prop}
    (h : LoopMZ st ar OS D C X Zr M) : LoopME st ar OS D C X (fun s x p t _ => Zr s x p t) (fun _ _ => True) M where
  fin s a x c f hC m hx hc hX hf :=
    WP.spec_mono (h.fin s a x c f hC m hx hc hX hf) fun _ ⟨m', z'⟩ => ⟨m', z', fun _ => trivial⟩
  en _ _ _ := trivial
  setz := h.setz
  setd s x p t n hC m hx hcp hc _ _ := h.setz s x p t _ hC m hx hcp (h.zz s x p t n hc)
  swap s p y hC m hp hy hne := fun ⟨t, n, e, _⟩ => h.swap s p y hC m hp hy hne ⟨p, t, n, e⟩
  pre := h.pre
  emp s a x cl hC m hx hc _ := h.emp s a x cl hC m hx hc

/-- (A64-S1A gen 41) **A loop-invariant field with a pending window** (x86 `WJLx` / `VsPend`): `LoopME`'s
obligations, but a removable finalisation gives only `Pn` of the slot, which `empty_slot` of that slot turns back into
`M`; `M` is owed by the non-removable finalisation. For an invariant that is false between a finalisation and the
`empty_slot` that follows it. `LoopME.toP`: every `LoopME` field is one (`Pn := M ∧ Em`). -/
structure LoopMP (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS D : Set U64)
    (C : S → Prop) (X : S → U64 → capability.Cap → Prop) (Zr : S → U64 → U64 → U64 → U64 → Prop)
    (Pn : S → U64 → Prop) (M : S → Prop) : Prop where
  fin : ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), C s → M s → x ∈ OS →
    obj.Slot.cap st x s = ok c → X s x c → cdt.is_final_capability_with_cap st s x c = ok f →
    objects.finalise_cap st ar s a c f false ⦃ r => (∀ p t n, r.1.1 = .Zombie p t n → Zr r.2.1 x p t n) ∧
      (cdt.cap_removable r.1.1 x = ok true → Pn r.2.1 x) ∧ (cdt.cap_removable r.1.1 x ≠ ok true → M r.2.1) ⦄
  en : ∀ (s : S) (x : U64), M s → obj.Slot.cap st x s = ok .Null → Pn s x
  setz : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → Canon p → Zr s x p t n →
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => M s' ⦄
  setd : ∀ (s : S) (x p t n : U64), C s → M s → x ∈ OS → Canon p → obj.Slot.cap st x s = ok (.Zombie p t n) →
    EndE st (slotIdx p (core.num.U64.wrapping_sub n 1#u64)) s → n ≠ 0#u64 →
    obj.Slot.set_cap st x s (.Zombie p t (core.num.U64.wrapping_sub n 1#u64)) ⦃ s' => M s' ⦄
  swap : ∀ (s : S) (p y : U64), C s → M s → p ∈ D → y ∈ D → p ≠ y →
    (∃ t n, obj.Slot.cap st y s = ok (.Zombie p t n) ∧ 0 < n.val) → cdt.cap_swap_for_delete st s p y ⦃ s' => M s' ⦄
  pre : ∀ (s : S) (a : A), C s → M s → sched.preemption_point st ar s a ⦃ r => M r.2.1 ⦄
  emp : ∀ (s : S) (a : A) (x : U64) (cl : capability.Cap), C s → Pn s x → x ∈ OS → ClOK cl →
    cdt.empty_slot st ar s a x cl ⦃ r => M r.1 ⦄

/-- A `LoopME` field is a `LoopMP` field with `Pn := M ∧ Em`. -/
theorem LoopME.toP {C M : S → Prop} {X : S → U64 → capability.Cap → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop} (h : LoopME st ar OS D C X Zr Em M) :
    LoopMP st ar OS D C X Zr (fun s x => M s ∧ Em s x) M where
  fin s a x c f hC m hx hc hX hf :=
    WP.spec_mono (h.fin s a x c f hC m hx hc hX hf) fun _ ⟨m', z, e⟩ => ⟨z, fun r => ⟨m', e r⟩, fun _ => m'⟩
  en s x m hc := ⟨m, h.en s x hc⟩
  setz := h.setz
  setd := h.setd
  swap := h.swap
  pre := h.pre
  emp s a x cl hC p hx hc := h.emp s a x cl hC p.1 hx hc p.2

theorem FinK.toT {kb : U64} (hK : FinK st ar kb Pt Ty K) (hT : TyZ st kb Pt Ty) : FinKT st ar kb Pt Ty K :=
  fun s a c fin hy hk hc => WP.spec_mono (hK s a c fin hy hk hc) fun r ⟨e, w, z⟩ => ⟨e, w, hT _ _ hy z⟩

set_option maxHeartbeats 4000000 in
/-- **The finalisation of a `ZQ` cap** (at the round's idle word and idle `SC` field, `Ty` at the round's state):
gen 36's `finXS` facts, a `ZRemP` remainder and a `VsZ` step. -/
theorem finXQ (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hK : FinK st ar kb Pt Ty K) {s0 s : S}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hIO : IrqOK OS D (L.ksb s0))
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r => ClOK r.1.2 ∧
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ OKA st OS (L.ksb s0) s r.2.1 ∧ ZRemP D T r.1.1 ∧
      L.idleW r.2.1 = L.idleW s ∧ L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧
      VsZ st kb Pt s r.2.1 ⦄ := by
  rcases hX with ⟨hz, hout⟩ | hk'
  · refine WP.spec_mono (WP.spec_and (WP.spec_and (finXS hP hO hA hV h hIO hN hx hc hz a fin)
      (finVZ hP hO hA hV hR h hIO hN hx hc hz a fin)) (remP hP hO hA hV h hIO hN hx hc hz a fin)) ?_
    rintro r ⟨⟨⟨e, h2, k2, z2, i2, j2⟩, v2⟩, p2⟩
    refine ⟨e, h2, k2, ?_, i2, j2, v2⟩
    rcases z2 with e' | ⟨p, t, n, e', hcp, hcov⟩
    · exact Or.inl e'
    · exact Or.inr ⟨p, t, n, e', hcp, hcov, (hout p (p2 p t n e')).1⟩
  · have hiT := h.idleT
    refine WP.spec_mono (hK s a c fin hY hk hk') ?_
    rintro r ⟨e, w, z⟩
    obtain ⟨h2, k2, i2, K2⟩ := JV.vsr hO hV hR h w
    rw [e]
    exact ⟨Or.inl rfl, h2, OKA.of_osk k2, Or.inl rfl, i2, K2 _ hiT, z⟩

set_option maxHeartbeats 4000000 in
/-- (gen 100) **`finXQG` with the remainder's holder**: a `Zombie` remainder only when the finalised slot is no
IPC-buffer slot (the cap's `ZQ` holder clause; a `K` cap leaves `Null`). -/
theorem finXQGB (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hK : FinKT st ar kb Pt Ty K) (hTy : TyK st kb Pt Ty) {s0 s : S}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hIO : IrqOK OS D (L.ksb s0))
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r => ClOK r.1.2 ∧
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ OKA st OS (L.ksb s0) s r.2.1 ∧ ZRemP D T r.1.1 ∧
      L.idleW r.2.1 = L.idleW s ∧ L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ Ty r.2.1 ∧
      ∀ p t n, r.1.1 = .Zombie p t n → x ∉ BufS T ⦄ := by
  rcases hX with ⟨hz, hout⟩ | hk'
  · refine WP.spec_mono (WP.spec_and (WP.spec_and (finXS hP hO hA hV h hIO hN hx hc hz a fin)
      (finVK hP hO hA hV hR h hIO hN hx hc hz a fin)) (remP hP hO hA hV h hIO hN hx hc hz a fin)) ?_
    rintro r ⟨⟨⟨e, h2, k2, z2, i2, j2⟩, v2⟩, p2⟩
    refine ⟨e, h2, k2, ?_, i2, j2, hTy _ _ hY v2, fun p t n e' => (hout p (p2 p t n e')).2⟩
    rcases z2 with e' | ⟨p, t, n, e', hcp, hcov⟩
    · exact Or.inl e'
    · exact Or.inr ⟨p, t, n, e', hcp, hcov, (hout p (p2 p t n e')).1⟩
  · have hiT := h.idleT
    refine WP.spec_mono (hK s a c fin hY hk hk') ?_
    rintro r ⟨e, w, y⟩
    obtain ⟨h2, k2, i2, K2⟩ := JV.vsr hO hV hR h w
    rw [e]
    exact ⟨Or.inl rfl, h2, OKA.of_osk k2, Or.inl rfl, i2, K2 _ hiT, y, fun _ _ _ e' => by simp at e'⟩

set_option maxHeartbeats 4000000 in
/-- **The finalisation of a `ZQ` cap over `FinKT` / `TyK`** (gen 39): `finXQ`'s facts with `Ty` after it. -/
theorem finXQG (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hK : FinKT st ar kb Pt Ty K) (hTy : TyK st kb Pt Ty) {s0 s : S}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hIO : IrqOK OS D (L.ksb s0))
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r => ClOK r.1.2 ∧
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ OKA st OS (L.ksb s0) s r.2.1 ∧ ZRemP D T r.1.1 ∧
      L.idleW r.2.1 = L.idleW s ∧ L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ Ty r.2.1 ⦄ :=
  WP.spec_mono (finXQGB hP hO hA hV hR hK hTy h hIO hN hY hk hx hc hX a fin) fun _ ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7⟩

/-! ## The swap, the deferred round -/

/-- **`cap_swap_for_delete` of a slot `p` of `D` and a slot `y` of `D` holding a `ZS` cap whose object is `p`**
(gen 100: QueueZombieB's `jvB` + `swapB_of` at `Q := ZQ`; the object / holder clause of `y`'s cap gives
`p, y ∉ BufS T`). -/
theorem cdt.cap_swap_for_delete.zqG (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS)
    (hDC : DCan D) (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s0 s : S} {I Is kb' : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hD : DomQ st K Vc D Scs T I Is s) {p y : U64}
    (hp : p ∈ D) (hy : y ∈ D)
    (hyc : ∀ c, obj.Slot.cap st y s = ok c →
      (ZS Vc D Scs I Is c ∧ ∀ q, ObjPtr c q → q ∉ BufS T ∧ y ∉ BufS T) ∧ ObjPtr c p) (hne : p ≠ y) :
    cdt.cap_swap_for_delete st s p y ⦃ s' => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s' ∧
      DomQ st K Vc D Scs T I Is s' ∧ OKD st OS D kb' s s' ∧ L.idleW s' = L.idleW s ∧ ScK st T s s' ∧
      VsKeep st kb Pt s s' ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  refine WP.spec_mono (cdt.cap_swap_for_delete.jvB (kb' := kb') hO hV hDO hDC h (Q := ZQ K Vc D Scs T I Is) hD hp hy
    hne fun c1 c2 h1 h2 => swapB_of (fun c hc => zs_nf hc) (hD p hp c1 h1) (hyc c2 h2).1 (hyc c2 h2).2) ?_
  rintro s' ⟨h', d', o', i', k', w'⟩
  exact ⟨h', d', o', i', k', vsk_cw q hR w'⟩
/-- **`cap_swap_for_delete.zqG` with the `VsZ` post** (gen 38's statement). -/
theorem cdt.cap_swap_for_delete.zq (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS)
    (hDC : DCan D) (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s0 s : S} {I Is kb' : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hD : DomQ st K Vc D Scs T I Is s) {p y : U64}
    (hp : p ∈ D) (hy : y ∈ D)
    (hyc : ∀ c, obj.Slot.cap st y s = ok c →
      (ZS Vc D Scs I Is c ∧ ∀ q, ObjPtr c q → q ∉ BufS T ∧ y ∉ BufS T) ∧ ObjPtr c p) (hne : p ≠ y) :
    cdt.cap_swap_for_delete st s p y ⦃ s' => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s' ∧
      DomQ st K Vc D Scs T I Is s' ∧ OKD st OS D kb' s s' ∧ L.idleW s' = L.idleW s ∧ ScK st T s s' ∧
      VsZ st kb Pt s s' ⦄ :=
  WP.spec_mono (cdt.cap_swap_for_delete.zqG hO hV hDO hDC hR h hD hp hy hyc hne) fun _ ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨a1, a2, a3, a4, a5, a6.vsz⟩

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`finalise_slot_deferred.zqGME` with a pending window** (`LoopMP`; the loop proof, moved here): `Pn` of the
slot on `success`, `M` otherwise. -/
theorem cdt.finalise_slot_deferred.zqGMPE (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Pn M)
    (hm : M s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ ((∀ v, r.1 = .Ok v → v.success = false) → M r.2.1) ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ∧
        (v.success = true → Pn r.2.1 y) ∧ (v.success = false → CycE st y r.2.1) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨Ac0, hb0⟩ := h.1.parts
  have q0 := hb0.1.choose_spec.choose_spec
  unfold cdt.finalise_slot_deferred cdt.finalise_slot_deferred_loop
  apply loop.spec_decr_nat (measure := fun z => z.2.2.val)
    (inv := fun z => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 z.1 ∧ DomQ st K Vc D Scs T I Is z.1 ∧
      OKD st OS D (L.ksb s0) s z.1 ∧ L.idleW z.1 = I ∧ L.mem z.1 (scA I) = Is ∧ Ty z.1 ∧ M z.1)
  · rintro ⟨s1, a1, fuel⟩ ⟨h1, d1, o1, i1, j1, y1, m1⟩
    simp only at h1 d1 o1 i1 j1 y1 m1
    dsimp only
    unfold cdt.finalise_slot_deferred_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨h1, d1, o1, i1, j1, y1, fun _ => m1, by intro v hv; simp_all⟩
    rename_i hf
    have hf' : 0 < fuel.val := by simpa using hf
    step as ⟨fuel1, hf1⟩
    obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st y s1 hS)
    rw [hc, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 c)) fun bn hbn => ?_
    split
    · rename_i hbt
      have hc0 : obj.Slot.cap st y s1 = ok .Null := by
        rw [hc]; congr 1; subst hbt; cases c <;> first | rfl | (simp [capability.Cap.is_null] at hbn)
      exact (WP.spec_ok _).2 ⟨h1, d1, o1, i1, j1, y1, fun h => absurd (h _ rfl) (by simp), fun v hv => by
        cases hv; exact ⟨Or.inl rfl, fun _ => hM.en s1 y m1 hc0, fun h => by cases h⟩⟩
    refine WP.spec_bind (spec_eqv (P0.cdt.is_final_capability_with_cap.p0 st s1 y c hS)) fun fin hfe => ?_
    have hN1 : IrqN st (L.ksb s0) s1 := hN.okd hIO o1
    refine WP.spec_bind (WP.spec_and (finXQGB hP hO hA hV hR hK hTy h1 hIO hN1 y1 h1.ksb (hDO hy) hc
      (by rw [i1, j1]; exact d1 y hy c hc) a1 fin) (hM.fin s1 a1 y c fin h1 m1 (hDO hy) hc ⟨(by rw [i1, j1]; exact d1 y hy c hc), y1, hN1⟩ hfe.1)) ?_
    rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨hcl, h2, k2, hrem, j2, sc2, v2, hxB⟩, z2, e2, n2⟩
    simp only at hcl hrem j2 sc2 v2 hxB z2 e2 n2
    have d2 : DomQ st K Vc D Scs T I Is s2 := d1.oka hIO.2 hDO k2
    have o2 : OKD st OS D (L.ksb s0) s s2 := o1.trans k2.okd
    have i2 : L.idleW s2 = I := j2.trans i1
    have js2 : L.mem s2 (scA I) = Is := by rw [i1] at sc2; exact sc2.trans j1
    have y2 : Ty s2 := v2
    rcases hrem with rfl | ⟨p, t, n, rfl, hcp, hcov, hpF⟩
    · try dsimp only
      have e2' := e2 rfl
      simp [cdt.cap_removable, WP.spec_ok]
      exact ⟨h2, d2, o2, i2, js2, y2, hcl, e2'⟩
    refine WP.spec_bind (spec_eqv (P0.cdt.cap_removable.p0 (.Zombie p t n) y)) fun b1 hb1 => ?_
    try dsimp only
    split
    · rename_i hrm
      exact (WP.spec_ok _).2 ⟨h2, d2, o2, i2, js2, y2, fun h => absurd (h _ rfl) (by simp), fun v hv => by
        cases hv; exact ⟨hcl, fun _ => e2 (by rw [hb1.1, hrm]), fun h => by cases h⟩⟩
    rename_i hnr
    have m2 := n2 (by rw [hb1.1]; simpa using hnr)
    have hn0 : n ≠ 0#u64 := by
      have hb := hb1.1
      rintro rfl
      simp [cdt.cap_removable] at hb
      simp_all
    have hnp : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by simpa using e)) hn0
      · exact e
    have hp0 : p ∈ D := by have := hcov 0#u64 (by simpa using hnp); rwa [slotIdx0] at this
    refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (JV.setz hO hV h2 (hDO hy) hcp ⟨hDO hp0, fun i hi =>
      hDO (hcov i hi)⟩) (W7.obj.Slot.set_cap.capw (hO.slot _ (hDO hy)))) (W7.obj.Slot.set_cap.capw (osw hO (hDO hy))))
      (hM.setz s2 y p t n h2 m2 (hDO hy) hcp (z2 p t n rfl))) ?_
    rintro s3 ⟨⟨⟨⟨h3, k3, c3⟩, w3⟩, ow3⟩, m3⟩
    have i3 : L.idleW s3 = I := (JV.idle_cw h2 w3).trans i2
    have js3 : L.mem s3 (scA I) = Is := ((JV.sik_cw h2 w3) I (i2 ▸ h2.idleT)).trans js2
    have y3 : Ty s3 := hTy _ _ y2 (vsk_cw q0 hR ow3)
    have d3 : DomQ st K Vc D Scs T I Is s3 := DomQ.upd d2 fun z hz => by
      by_cases e : z = y
      · right; subst e; intro c' hc'; rw [c3] at hc'; rw [← okinj hc']
        exact zq_z hcov hpF (hxB p t n rfl)
      · left; exact capk4 k3 (hDO hz) e
    have o3 : OKD st OS D (L.ksb s0) s s3 := o2.trans fun z hz hzD => Or.inl (capk4 k3 hz (fun e => hzD (e ▸ hy)))
    refine WP.spec_bind (spec_eqv (P0.cdt.cap_cyclic_zombie.p0 (.Zombie p (t) n) y)) fun b2 hb2 => ?_
    try dsimp only
    split
    · rename_i hcy
      have hpy : p = y := by have hb := hb2.1; rw [hcy] at hb; simpa [cdt.cap_cyclic_zombie] using hb
      have hrf : cdt.cap_removable (.Zombie p t n) y = ok false := by
        rw [hb1.1]; simpa using hnr
      exact (WP.spec_ok _).2 ⟨h3, d3, o3, i3, js3, y3, fun _ => m3, fun v hv => by
        cases hv; exact ⟨by first | exact Or.inl rfl | exact hcl, (fun h => by cases h), fun _ => ⟨p, _, n, c3, hpy, by first | exact hrf | simpa [cdt.cap_removable] using hrf⟩⟩⟩
    rename_i hcy
    have hpy : p ≠ y := by
      intro e
      have hb := hb2.1
      subst e
      simp [cdt.cap_cyclic_zombie] at hb
      simp_all
    try dsimp only
    try simp only []
    have hyc : ∀ c', obj.Slot.cap st y s3 = ok c' →
        (ZS Vc D Scs I Is c' ∧ ∀ q, ObjPtr c' q → q ∉ BufS T ∧ y ∉ BufS T) ∧ ObjPtr c' p := fun c' hc' => by
      rw [c3] at hc'; rw [← okinj hc']
      exact ⟨⟨Or.inl (Or.inl (Or.inr (Or.inr ⟨p, _, _, rfl, hcov⟩))), objB_z hpF (hxB p t n rfl)⟩,
        Or.inr (Or.inr ⟨_, _, rfl⟩)⟩
    refine WP.spec_bind (WP.spec_and (cdt.cap_swap_for_delete.zqG (kb' := L.ksb s0) hO hV hDO hDC hR h3 d3 hp0 hy
      hyc hpy) (hM.swap s3 p y h3 m3 hp0 hy hpy ⟨_, n, c3, hnp⟩)) ?_
    rintro s4 ⟨⟨h4, d4, o4, j4, K4, v4⟩, m4⟩
    refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.preemption_point.jv hP hO hV h4 (by
      rw [h4.ksb]; exact hW)) (sched.preemption_point.si hP h4)) (sched.preemption_point.vk hP hR h4 h4.ksb))
      (hM.pre s4 _ h4 m4)) ?_
    rintro ⟨rr, s5, a5⟩ ⟨⟨⟨⟨h5, k5, j5⟩, K5⟩, v5⟩, m5⟩
    try simp only [uncurry_apply_pair] at h5 k5 j5 K5 v5 m5 ⊢
    have i5 : L.idleW s5 = I := j5.trans (j4.trans i3)
    have hIT : I ∈ T := i3 ▸ h3.idleT
    have js5 : L.mem s5 (scA I) = Is := (K5 I hIT).trans ((K4 I hIT).trans js3)
    have d5 : DomQ st K Vc D Scs T I Is s5 := DomQ.oka d4 hIO.2 hDO (OKA.of_osk k5)
    have o5 : OKD st OS D (L.ksb s0) s s5 := (o3.trans o4).trans (OKA.of_osk k5).okd
    have y5 : Ty s5 := hTy _ _ (hTy _ _ y3 v4) v5
    rcases rr with _ | ee
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨h5, d5, o5, i5, js5, y5, m5, ?_⟩
      show fuel1.val < fuel.val
      omega
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨h5, d5, o5, i5, js5, y5, fun _ => m5, fun v hv => by cases hv⟩
  · exact ⟨h, hD, OKD.refl s, hI, hIs, hY, hm⟩

/-- (gen 65) **`finalise_slot_deferred.zqG` with a `LoopME` field**: gen 50's loop proof (moved here), the `Ok` post
also giving `Em` of the slot on `success` and a cyclic `Zombie` there (`CycE`) otherwise. -/
theorem cdt.finalise_slot_deferred.zqGME (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ∧
        (v.success = true → Em r.2.1 y) ∧ (v.success = false → CycE st y r.2.1) ⦄ := by
  refine WP.spec_mono (cdt.finalise_slot_deferred.zqGMPE (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs
    hN hY hM.toP hm) ?_
  rintro r ⟨h1, d1, o1, i1, j1, y1, m1, v1⟩
  refine ⟨h1, d1, o1, i1, j1, y1, ?_, fun v hv => ⟨(v1 v hv).1, fun hs => ((v1 v hv).2.1 hs).2, (v1 v hv).2.2⟩⟩
  by_cases failed : ∀ v, r.1 = .Ok v → v.success = false
  · exact m1 failed
  · simp only [not_forall] at failed
    obtain ⟨v, hv, hs⟩ := failed
    exact ((v1 v hv).2.1 (by simpa using hs)).1

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_deferred.zqG` with a field `M` seeing the finalisation** (gen 50, `LoopMZ` at `C := JV s0`, `X := XQF`). -/
theorem cdt.finalise_slot_deferred.zqGMZ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → Prop}
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr M) (hm : M s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  WP.spec_mono (cdt.finalise_slot_deferred.zqGME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs hN hY
    hM.toE hm) fun _ ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, fun v hv => (a8 v hv).1⟩

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_deferred.zqG` with a context field `M`** (gen 49, `LoopMC` at `C := JV s0`). -/
theorem cdt.finalise_slot_deferred.zqGMC (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} (hM : LoopMC st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) M) (hm : M s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_deferred.zqGMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs hN hY (hM.toZ _) hm

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_deferred.zqG` with a loop-invariant field `M`** (gen 48, `LoopM`). -/
theorem cdt.finalise_slot_deferred.zqGM (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} (hM : LoopM st ar OS D M) (hm : M s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_deferred.zqGMC (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs hN hY (hM.toC _) hm

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_deferred` of a slot of a domain of `ZQ` caps**: gen 36's facts, `DomQ` and `Ty`. -/
theorem cdt.finalise_slot_deferred.zqG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  WP.spec_mono (cdt.finalise_slot_deferred.zqGM (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs hN hY
    (LoopM.triv hP) trivial) fun _ ⟨a1, a2, a3, a4, a5, a6, _, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`delete_deferred.zqGME` with a pending window** (`LoopMP`; the proof, moved here). -/
theorem cdt.delete_deferred.zqGMPE (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Pn M)
    (hm : M s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ (r.1 = .Ok () → EndE st y r.2.1) ⦄ := by
  unfold cdt.delete_deferred
  refine WP.spec_bind (cdt.finalise_slot_deferred.zqGMPE (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO h hy hD hI hIs
    hN hY hM hm) ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, d1, o1, i1, j1, y1, m1, hv1⟩
  try simp only [uncurry_apply_pair] at h1 d1 o1 i1 j1 y1 m1 hv1 ⊢
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · rename_i hsu
      refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.empty_slot.zs (a := a1) hP hO hV h1 (hDO hy) (hv1 v rfl).1 hap)
        (cdt.empty_slot.vk hP hO hR h1 (hDO hy) (hv1 v rfl).1 h1.ksb))
        (hM.emp s1 a1 y _ h1 ((hv1 v rfl).2.1 hsu) (hDO hy) (hv1 v rfl).1)) ?_
      rintro ⟨s2, a2⟩ ⟨⟨⟨h2, k2, c2, w2, K2⟩, v2⟩, m2⟩
      try simp only [uncurry_apply_pair] at h2 k2 c2 w2 K2 v2 m2 ⊢
      refine (WP.spec_ok _).2 ⟨h2, DomQ.upd d1 fun z hz => ?_, o1.trans (OKD.of_ck k2 hy), w2.trans i1,
        (K2 I (i1 ▸ h1.idleT)).trans j1, hTy _ _ y1 v2, m2, fun _ => Or.inl c2⟩
      by_cases e : z = y
      · right; subst e; intro c hc; rw [c2] at hc; rw [← okinj hc]; exact zq_null
      · left; exact k2.cap (hDO hz) e
    · rename_i hsu
      exact (WP.spec_ok _).2 ⟨h1, d1, o1, i1, j1, y1, m1 (fun v' hv => by cases hv; simpa using hsu), fun _ => Or.inr ((hv1 v rfl).2.2 (by simpa using hsu))⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨h1, d1, o1, i1, j1, y1, m1 (fun _ h => by cases h), fun h => by cases h⟩

/-- (gen 65) **`delete_deferred.zqG` with a `LoopME` field**: gen 50's proof (moved here), `emp` given `Em`, and on
`Ok` the slot ends null or holding a cyclic `Zombie` (**`EndE`**, the strengthened post). -/
theorem cdt.delete_deferred.zqGME (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ∧ (r.1 = .Ok () → EndE st y r.2.1) ⦄ := by
  exact cdt.delete_deferred.zqGMPE (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY hM.toP hm

set_option maxHeartbeats 4000000 in
/-- **`delete_deferred.zqG` with a field `M` seeing the finalisation** (gen 50, `LoopMZ` at `C := JV s0`, `X := XQF`). -/
theorem cdt.delete_deferred.zqGMZ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → Prop}
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr M) (hm : M s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    hM.toE hm) fun _ ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨a1, a2, a3, a4, a5, a6, a7⟩

set_option maxHeartbeats 4000000 in
/-- **`delete_deferred.zqG` with a context field `M`** (gen 49, `LoopMC` at `C := JV s0`). -/
theorem cdt.delete_deferred.zqGMC (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} (hM : LoopMC st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) M) (hm : M s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  cdt.delete_deferred.zqGMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY (hM.toZ _) hm

set_option maxHeartbeats 4000000 in
/-- **`delete_deferred.zqG` with a loop-invariant field `M`** (gen 48, `LoopM`). -/
theorem cdt.delete_deferred.zqGM (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    {M : S → Prop} (hM : LoopM st ar OS D M) (hm : M s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  cdt.delete_deferred.zqGMC (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY (hM.toC _) hm

set_option maxHeartbeats 4000000 in
/-- **`delete_deferred` of a slot of a domain of `ZQ` caps.** -/
theorem cdt.delete_deferred.zqG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGM (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hy hD hI hIs hN hY
    (LoopM.triv hP) trivial) fun _ ⟨a1, a2, a3, a4, a5, a6, _⟩ => ⟨a1, a2, a3, a4, a5, a6⟩

/-! ## The IRQ-node slots kept or emptied (gen 93) -/

/-- (gen 93) **Every IRQ-node slot keeps its cap from `s` to `s'` or is `Null`.** -/
def IrqK (st : machine.Store S) [L : LawfulStore st] (kb : U64) (s s' : S) : Prop :=
  ∀ i : U64, i.val < 5376 → obj.Slot.cap st (irqSlotA kb i) s' = obj.Slot.cap st (irqSlotA kb i) s ∨
    obj.Slot.cap st (irqSlotA kb i) s' = ok .Null

theorem IrqK.refl {kb : U64} (s : S) : IrqK st kb s s := fun _ _ => Or.inl rfl

theorem IrqK.trans {kb : U64} {s1 s2 s3 : S} (h1 : IrqK st kb s1 s2) (h2 : IrqK st kb s2 s3) :
    IrqK st kb s1 s3 := fun i hi => by
  rcases h2 i hi with e | e
  · rw [e]; exact h1 i hi
  · exact Or.inr e

theorem IrqK.oka {kb : U64} {s s' : S} (hIO : IrqOK OS D kb) (k : OKA st OS kb s s') : IrqK st kb s s' :=
  fun i hi => (k _ (hIO.1 i hi)).imp id And.right

theorem IrqK.okd {kb : U64} {s s' : S} (hIO : IrqOK OS D kb) (k : OKD st OS D kb s s') : IrqK st kb s s' :=
  fun i hi => (k _ (hIO.1 i hi) (fun hD => hIO.2 _ hD ⟨i, hi, rfl⟩)).imp id And.right

theorem IrqK.ck {kb x : U64} {s s' : S} (hIO : IrqOK OS D kb) (hxI : ¬ IslN kb x)
    (k : ∀ y ∈ OS, y ≠ x → obj.Slot.cap st y s' = obj.Slot.cap st y s) : IrqK st kb s s' :=
  fun i hi => Or.inl (k _ (hIO.1 i hi) (fun e => hxI ⟨i, hi, e.symm⟩))

/-! ## The immediate loop -/

set_option hygiene false in
/-- The preemption-point tail of an immediate round, `Ty` kept on the error exit (gen 41), `M` kept (gen 48). -/
local macro "ztailQT" : tactic => `(tactic| (
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.preemption_point.jv hP hO hV h5 (by
    rw [h5.ksb]; exact hW)) (sched.preemption_point.si hP h5)) (sched.preemption_point.vk hP hR h5 h5.ksb))
    (hM.pre s5 _ h5 m5)) ?_
  rintro ⟨rr, s6, a6⟩ ⟨⟨⟨⟨h6, k6, i6⟩, K6⟩, v6⟩, m6⟩
  try simp only [uncurry_apply_pair] at h6 k6 i6 K6 v6 m6 ⊢
  rcases rr with _ | ee
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨h6, DomQ.oka d5 hIO.2 hDO (OKA.of_osk k6), XQ.oka x5 hx hxI (OKA.of_osk k6),
      i6.trans j5, (K6 I (j5 ▸ h5.idleT)).trans js5, IrqN.oka hIO N5 (OKA.of_osk k6), hTy _ _ y5 v6, m6,
      q5.trans (IrqK.oka hIO (OKA.of_osk k6)), ?_⟩
    show fuel1.val < fuel.val
    omega
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨h6, hTy _ _ y5 v6, (fun _ => m6), (fun v hv => by cases hv), DomQ.oka d5 hIO.2 hDO (OKA.of_osk k6),
      i6.trans j5, (K6 I (j5 ▸ h5.idleT)).trans js5, IrqN.oka hIO N5 (OKA.of_osk k6),
      q5.trans (IrqK.oka hIO (OKA.of_osk k6))⟩))

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`finalise_slot_immediate.zqGTMEQ` with a pending window** (`LoopMP`; the loop proof, moved here): `Pn` of the
slot on `Ok`, `M` otherwise. -/
theorem cdt.finalise_slot_immediate.zqGTMPQ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Pn M)
    (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ ((∀ v, r.1 ≠ .Ok v) → M r.2.1) ∧
        (∀ v, r.1 = .Ok v → ClOK v.cleanup ∧ Pn r.2.1 x) ∧ DomQ st K Vc D Scs T I Is r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨Ac0, hb0⟩ := h.1.parts
  have q0 := hb0.1.choose_spec.choose_spec
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  apply loop.spec_decr_nat (measure := fun y => y.2.2.val)
    (inv := fun y => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 y.1 ∧ DomQ st K Vc D Scs T I Is y.1 ∧
      XQ st K Vc D Scs T I Is x y.1 ∧ L.idleW y.1 = I ∧ L.mem y.1 (scA I) = Is ∧ IrqN st (L.ksb s0) y.1 ∧
      Ty y.1 ∧ M y.1 ∧ IrqK st (L.ksb s0) s y.1)
  · rintro ⟨s1, a1, fuel⟩ ⟨h1, d1, x1, j1, js1, N1, y1, m1, q1⟩
    simp only at h1 d1 x1 j1 js1 N1 y1 m1 q1
    dsimp only
    unfold cdt.finalise_slot_immediate_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨h1, y1, (fun _ => m1), (by intro v hv; simp_all), d1, j1, js1, N1, q1⟩
    rename_i hf
    have hf' : 0 < fuel.val := by simpa using hf
    step as ⟨fuel1, hf1⟩
    obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s1 hS)
    rw [hc, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 c)) fun bn hbn => ?_
    split
    · rename_i hbt
      have hc0 : obj.Slot.cap st x s1 = ok .Null := by
        rw [hc]; congr 1; subst hbt; cases c <;> first | rfl | (simp [capability.Cap.is_null] at hbn)
      exact (WP.spec_ok _).2 ⟨h1, y1, (fun h => absurd rfl (h _)), (fun v hv => by cases hv; exact ⟨Or.inl rfl, hM.en s1 x m1 hc0⟩), d1, j1, js1,
        N1, q1⟩
    refine WP.spec_bind (spec_eqv (P0.cdt.is_final_capability_with_cap.p0 st s1 x c hS)) fun fin hfe => ?_
    refine WP.spec_bind (WP.spec_and (finXQGB hP hO hA hV hR hK hTy h1 hIO N1 y1 h1.ksb hx hc
      (by rw [j1, js1]; exact x1 c hc) a1 fin) (hM.fin s1 a1 x c fin h1 m1 hx hc ⟨(by rw [j1, js1]; exact x1 c hc), y1, N1⟩ hfe.1)) ?_
    rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨hcl, h2, k2, hrem, j2', sc2, v2, hxB'⟩, z2, e2, n2⟩
    simp only at hcl hrem j2' sc2 v2 hxB' z2 e2 n2
    have d2 : DomQ st K Vc D Scs T I Is s2 := d1.oka hIO.2 hDO k2
    have j2 : L.idleW s2 = I := j2'.trans j1
    have js2 : L.mem s2 (scA I) = Is := by rw [j1] at sc2; exact sc2.trans js1
    have N2 : IrqN st (L.ksb s0) s2 := N1.oka hIO k2
    have y2 : Ty s2 := v2
    have q2 : IrqK st (L.ksb s0) s s2 := q1.trans (IrqK.oka hIO k2)
    rcases hrem with rfl | ⟨p, t, n, rfl, hcp, hcov, hpF⟩
    · try dsimp only
      have e2' := e2 rfl
      simp [cdt.cap_removable, WP.spec_ok]
      exact ⟨h2, y2, hcl, e2', d2, j2, js2, N2, q2⟩
    have hxB := hxB' p t n rfl
    refine WP.spec_bind (spec_eqv (P0.cdt.cap_removable.p0 (.Zombie p t n) x)) fun b1 hb1 => ?_
    try dsimp only
    split
    · rename_i hrm
      exact (WP.spec_ok _).2 ⟨h2, y2, (fun h => absurd rfl (h _)), (fun v hv => by cases hv; exact ⟨hcl, e2 (by rw [hb1.1, hrm])⟩), d2, j2,
        js2, N2, q2⟩
    rename_i hnr
    have m2 := n2 (by rw [hb1.1]; simpa using hnr)
    have hn0 : n ≠ 0#u64 := by
      have hb := hb1.1
      rintro rfl
      simp [cdt.cap_removable] at hb
      simp_all
    have hnp : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by simpa using e)) hn0
      · exact e
    have hp0 : p ∈ D := by have := hcov 0#u64 (by simpa using hnp); rwa [slotIdx0] at this
    refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (JV.setz hO hV h2 hx hcp ⟨hDO hp0, fun i hi =>
      hDO (hcov i hi)⟩) (W7.obj.Slot.set_cap.capw (hO.slot _ hx))) (W7.obj.Slot.set_cap.capw (osw hO hx)))
      (hM.setz s2 x p t n h2 m2 hx hcp (z2 p t n rfl))) ?_
    rintro s3 ⟨⟨⟨⟨h3, k3, c3⟩, w3⟩, ow3⟩, m3⟩
    have j3 : L.idleW s3 = I := (JV.idle_cw h2 w3).trans j2
    have hIT : I ∈ T := j2 ▸ h2.idleT
    have js3 : L.mem s3 (scA I) = Is := ((JV.sik_cw h2 w3) I hIT).trans js2
    have N3 : IrqN st (L.ksb s0) s3 := N2.ck hIO hxI fun y hy e => capk4 k3 hy e
    have q3 : IrqK st (L.ksb s0) s s3 := q2.trans (IrqK.ck hIO hxI fun y hy e => capk4 k3 hy e)
    have y3 : Ty s3 := hTy _ _ y2 (vsk_cw q0 hR ow3)
    have d3 : DomQ st K Vc D Scs T I Is s3 := DomQ.upd d2 fun z hz => by
      by_cases e : z = x
      · right; subst e; intro c' hc'; rw [c3] at hc'; rw [← okinj hc']
        exact zq_z hcov hpF hxB
      · left; exact capk4 k3 (hDO hz) e
    try dsimp only
    first
      | (refine WP.spec_bind (Pₘ := fun i => i = core.num.U64.wrapping_sub n 1#u64) ((WP.spec_ok _).2 rfl)
          fun i hi => ?_; subst hi)
      | simp only [lift, bind_ok]
    refine WP.spec_bind (slot_index_in p _) fun e he => ?_
    subst he
    have heD : slotIdx p (core.num.U64.wrapping_sub n 1#u64) ∈ D := hcov _ (by rw [wsub1 hn0]; omega)
    refine WP.spec_bind (cdt.delete_deferred.zqGMPE (a := a2) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h3 heD d3 j3 js3
      N3 y3 hM m3) ?_
    rintro ⟨r4, s4, a4⟩ ⟨h4, d4, o4, j4, js4, y4, m4, en4⟩
    try simp only [uncurry_apply_pair] at h4 d4 o4 j4 js4 y4 m4 en4 ⊢
    have N4 : IrqN st (L.ksb s0) s4 := N3.okd hIO o4
    have q4 : IrqK st (L.ksb s0) s s4 := q3.trans (IrqK.okd hIO o4)
    have xo4 : XQ st K Vc D Scs T I Is x s4 := fun c' hc' => by
      by_cases hxD : x ∈ D
      · exact d4 x hxD c' hc'
      · rcases o4 x hx hxD with e | e
        · rw [e, c3] at hc'
          rw [← okinj hc']
          exact zq_z hcov hpF hxB
        · exact absurd e.1 hxI
    rcases r4 with _ | ee
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨c4, hc4⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s4 hS)
      rw [hc4, bind_ok]
      try dsimp only
      refine WP.spec_bind (Pₘ := fun y : S × A => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 y.1 ∧
        DomQ st K Vc D Scs T I Is y.1 ∧ XQ st K Vc D Scs T I Is x y.1 ∧ L.idleW y.1 = I ∧ L.mem y.1 (scA I) = Is ∧
        IrqN st (L.ksb s0) y.1 ∧ Ty y.1 ∧ M y.1 ∧ IrqK st (L.ksb s0) s y.1) ?_ ?_
      · split
        all_goals first
          | exact (WP.spec_ok _).2 ⟨h4, d4, xo4, j4, js4, N4, y4, m4, q4⟩
          | skip
        split
        · split
          · refine WP.spec_bind (Pₘ := fun s5 => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s5 ∧
              DomQ st K Vc D Scs T I Is s5 ∧ XQ st K Vc D Scs T I Is x s5 ∧ L.idleW s5 = I ∧ L.mem s5 (scA I) = Is ∧
              IrqN st (L.ksb s0) s5 ∧ Ty s5 ∧ M s5 ∧ IrqK st (L.ksb s0) s s5) ?_ fun s5 h5 => (WP.spec_ok _).2 h5
            split
            · try simp only [lift, bind_ok]
              refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (JV.setz hO hV h4 hx hcp ⟨hDO hp0,
                fun i hi => hDO (hcov i (by rw [wsub1 hn0] at hi; omega))⟩) (W7.obj.Slot.set_cap.capw (hO.slot _ hx)))
                (W7.obj.Slot.set_cap.capw (osw hO hx))) (hM.setd s4 x p _ _ h4 m4 hx hcp (by subst_vars; exact hc4) (by subst_vars; exact en4 rfl) (by subst_vars; exact hn0))) ?_
              rintro s5 ⟨⟨⟨⟨h5, k5, c5⟩, w5⟩, ow5⟩, m5⟩
              refine ⟨h5, DomQ.upd d4 fun z hz => ?_, fun c' hc' => ?_, (JV.idle_cw h4 w5).trans j4,
                ((JV.sik_cw h4 w5) I (j4 ▸ h4.idleT)).trans js4, N4.ck hIO hxI fun y hy e => capk4 k5 hy e,
                hTy _ _ y4 (vsk_cw q0 hR ow5), m5, q4.trans (IrqK.ck hIO hxI fun y hy e => capk4 k5 hy e)⟩
              · by_cases e : z = x
                · right; subst e; intro c' hc'; rw [c5] at hc'; rw [← okinj hc']
                  exact zq_z (fun i hi => hcov i (by rw [wsub1 hn0] at hi; omega)) hpF hxB
                · left; exact capk4 k5 (hDO hz) e
              · rw [c5] at hc'; rw [← okinj hc']
                exact zq_z (fun i hi => hcov i (by rw [wsub1 hn0] at hi; omega)) hpF hxB
            · exact (WP.spec_ok _).2 ⟨h4, d4, xo4, j4, js4, N4, y4, m4, q4⟩
          · exact (WP.spec_ok _).2 ⟨h4, d4, xo4, j4, js4, N4, y4, m4, q4⟩
        · exact (WP.spec_ok _).2 ⟨h4, d4, xo4, j4, js4, N4, y4, m4, q4⟩
      rintro ⟨s5, a5⟩ ⟨h5, d5, x5, j5, js5, N5, y5, m5, q5⟩
      try simp only [uncurry_apply_pair] at h5 d5 x5 j5 js5 N5 y5 m5 q5 ⊢
      try dsimp only
      ztailQT
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨h4, y4, (fun _ => m4), (fun v hv => by cases hv), d4, j4, js4, N4, q4⟩
  · exact ⟨h, hD, hX, hI, hIs, hN, hY, hm, IrqK.refl s⟩

/-- (gen 65) **`finalise_slot_immediate.zqGT` with a `LoopME` field**: gen 50's loop proof (moved here), the decrement
by `setd` with the end slot's `EndE` from `delete_deferred.zqGME`, the `Ok` post also giving `Em` of the slot; (gen 93)
the post also returns the domain class, the idle word / idle `SC` field, `IrqN` and the IRQ-node slots kept or
emptied (`IrqK`), carried by the loop. -/
theorem cdt.finalise_slot_immediate.zqGTMEQ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧
        (∀ v, r.1 = .Ok v → ClOK v.cleanup ∧ Em r.2.1 x) ∧ DomQ st K Vc D Scs T I Is r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  refine WP.spec_mono (cdt.finalise_slot_immediate.zqGTMPQ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI
    hD hX hI hIs hN hY hM.toP hm) ?_
  rintro r ⟨h1, y1, m1, v1, d1, j1, js1, N1, q1⟩
  refine ⟨h1, y1, ?_, fun v hv => ⟨(v1 v hv).1, (v1 v hv).2.2⟩, d1, j1, js1, N1, q1⟩
  by_cases ok : ∃ v, r.1 = .Ok v
  · obtain ⟨v, hv⟩ := ok
    exact (v1 v hv).2.1
  · exact m1 fun v hv => ok ⟨v, hv⟩

set_option maxHeartbeats 4000000 in
/-- (gen 65) **`finalise_slot_immediate.zqGT` with a `LoopME` field** (gen 93: `zqGTMEQ` without the loop's facts). -/
theorem cdt.finalise_slot_immediate.zqGTME (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧
        ∀ v, r.1 = .Ok v → ClOK v.cleanup ∧ Em r.2.1 x ⦄ :=
  WP.spec_mono (cdt.finalise_slot_immediate.zqGTMEQ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX
    hI hIs hN hY hM hm) fun _ ⟨a1, a2, a3, a4, _⟩ => ⟨a1, a2, a3, a4⟩

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_immediate.zqGT` with a field `M` seeing the finalisation** (gen 50, `LoopMZ` at `C := JV s0`, `X := XQF`). -/
theorem cdt.finalise_slot_immediate.zqGTMZ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → Prop}
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr M) (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  WP.spec_mono (cdt.finalise_slot_immediate.zqGTME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX
    hI hIs hN hY hM.toE hm) fun _ ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, fun v hv => (a4 v hv).1⟩

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_immediate.zqGT` with a context field `M`** (gen 49, `LoopMC` at `C := JV s0`). -/
theorem cdt.finalise_slot_immediate.zqGTMC (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} (hM : LoopMC st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) M) (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_immediate.zqGTMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY (hM.toZ _) hm

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_immediate.zqGT` with a loop-invariant field `M`** (gen 48, `LoopM`). -/
theorem cdt.finalise_slot_immediate.zqGTM (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} (hM : LoopM st ar OS D M) (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_immediate.zqGTMC (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY (hM.toC _) hm

set_option maxHeartbeats 4000000 in
/-- **`finalise_slot_immediate` of a slot of `OS` whose cap is `ZQ` over a domain `D` of `ZQ` caps**: `JV` to
`JV`, `Ty` kept (gen 41), a `ClOK` cleanup. -/
theorem cdt.finalise_slot_immediate.zqGT (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  WP.spec_mono (cdt.finalise_slot_immediate.zqGTM (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI
    hIs hN hY (LoopM.triv hP) trivial) fun _ ⟨a1, a2, _, a3⟩ => ⟨a1, a2, a3⟩

/-- Gen 39's statement (a corollary of `zqGT`). -/
theorem cdt.finalise_slot_immediate.zqG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  WP.spec_mono (cdt.finalise_slot_immediate.zqGT (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI
    hIs hN hY) fun _ h => ⟨h.1, h.2.2⟩

/-! ## The exposed deletion -/

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`delete.zqIGTMEQ` with a pending window** (`LoopMP`; the proof, moved here). -/
theorem cdt.delete.zqIGTMPQ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Pn M)
    (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧
      IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  unfold cdt.delete
  simp only [↓reduceIte]
  refine WP.spec_bind (cdt.finalise_slot_immediate.zqGTMPQ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI
    hD hX hI hIs hN hY hM hm) ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, y1, m1, hv1, d1, j1, js1, N1, q1⟩
  try simp only [uncurry_apply_pair] at h1 y1 m1 hv1 d1 j1 js1 N1 q1 ⊢
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.empty_slot.zs hP hO hV h1 hx (hv1 v rfl).1 hap)
      (cdt.empty_slot.vk hP hO hR h1 hx (hv1 v rfl).1 h1.ksb)) (hM.emp s1 a1 x _ h1 (hv1 v rfl).2 hx (hv1 v rfl).1)) ?_
    rintro ⟨s2, a2⟩ ⟨⟨h2, v2⟩, m2⟩
    try simp only [uncurry_apply_pair] at h2 v2 m2 ⊢
    obtain ⟨h2, k2, c2, i2, sc2⟩ := h2
    have kc : ∀ y ∈ OS, y ≠ x → obj.Slot.cap st y s2 = obj.Slot.cap st y s1 := fun y hy e => by
      rw [DPF.slot_cap_dec, DPF.slot_cap_dec, (k2 y hy e).1, (k2 y hy e).2]
    refine (WP.spec_ok _).2 ⟨h2, hTy _ _ y1 v2, m2, DomQ.upd d1 fun z hz => ?_, i2.trans j1,
      (sc2 I (j1 ▸ h1.idleT)).trans js1, N1.ck hIO hxI kc, q1.trans (IrqK.ck hIO hxI kc)⟩
    by_cases e : z = x
    · right; subst e; intro c' hc'; rw [c2] at hc'; rw [← okinj hc']; exact zq_null
    · left; exact kc z (hDO hz) e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨h1, y1, m1 (fun _ h => by cases h), d1, j1, js1, N1, q1⟩

/-- (gen 65) **`cdt.delete.zqIGT` with a `LoopME` field** (gen 50's proof moved here; `emp` given `Em`); (gen 93) the
post also returns the domain class, the idle word / idle `SC` field, `IrqN` and `IrqK` for the next deletion
(`zqGTMEQ`; `empty_slot` keeps the other `OS` slots' caps, the idle word and the `SC` fields). -/
theorem cdt.delete.zqIGTMEQ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧
      IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  exact cdt.delete.zqIGTMPQ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY hM.toP hm

set_option maxHeartbeats 4000000 in
/-- (gen 65) **`cdt.delete.zqIGT` with a `LoopME` field** (gen 93: `zqIGTMEQ` without the next deletion's facts). -/
theorem cdt.delete.zqIGTME (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop}
    {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr Em M)
    (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY hM
    hm) fun _ ⟨a1, a2, a3, _⟩ => ⟨a1, a2, a3⟩

set_option maxHeartbeats 4000000 in
/-- **`cdt.delete.zqIGT` with a field `M` seeing the finalisation** (gen 50, `LoopMZ` at `C := JV s0`, `X := XQF`). -/
theorem cdt.delete.zqIGTMZ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → Prop}
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr M) (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  cdt.delete.zqIGTME (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY hM.toE hm

set_option maxHeartbeats 4000000 in
/-- **`cdt.delete.zqIGT` with a context field `M`** (gen 49, `LoopMC` at `C := JV s0`). -/
theorem cdt.delete.zqIGTMC (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} (hM : LoopMC st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) M) (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  cdt.delete.zqIGTMZ (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY (hM.toZ _) hm

set_option maxHeartbeats 4000000 in
/-- **`cdt.delete.zqIGT` with a loop-invariant field `M`** (gen 48, `LoopM`). -/
theorem cdt.delete.zqIGTM (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} (hM : LoopM st ar OS D M) (hm : M s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧ M r.2.1 ⦄ :=
  cdt.delete.zqIGTMC (a := a) hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY (hM.toC _) hm

set_option maxHeartbeats 4000000 in
/-- **The exposed `cdt.delete` of a slot of `OS` whose cap is `ZQ` over a domain of `ZQ` caps keeps `JV`** (ghost
`I`, `Is`: the start state's idle word and idle `SC` field). -/
theorem cdt.delete.zqIGT (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTM hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY
    (LoopM.triv hP) trivial) fun _ ⟨a1, a2, _⟩ => ⟨a1, a2⟩

/-- Gen 39's statement (a corollary of `zqIGT`). -/
theorem cdt.delete.zqIG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGT hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX hI hIs hN hY)
    fun _ h => h.1

/-- **`cdt.delete.zqI` at the start state's idle word and idle `SC` field.** -/
theorem cdt.delete.zqG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  cdt.delete.zqIG hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD hX rfl rfl hN hY

/-- **The thread kind over a domain of `ZQ` caps**: the exposed `cdt.delete` of `Thread p` (`p` not the idle
thread and no frame position, its seven TCB slots in `D`), the slots of `D` holding gen 36's `ZS` caps whose objects
are no frame positions, or — at frame positions — caps of the class `K`, keeps `JV`. -/
theorem cdt.delete.threadQG (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ BufS T) (hxB : x ∉ BufS T)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  cdt.delete.zqG hP hO hA hV hDO hDC hR hK hTy hW hIO hap h hx hxI hD (fun c hc' => by
    rw [hc] at hc'; rw [← okinj hc']
    refine Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨p, rfl, hid, hcov⟩)), ?_⟩
    rintro p' (⟨r, g, b, e⟩ | e | ⟨t', n', e⟩)
    · cases e
    · cases e; exact ⟨hpF, hxB⟩
    · cases e) hN hY

/-! ## Gen 38's statements over `FinK` / `TyZ` (corollaries of the generic forms) -/

theorem cdt.finalise_slot_deferred.zq (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.finalise_slot_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_deferred.zqG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO h hy hD hI hIs hN hY

theorem cdt.delete_deferred.zq (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {y I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hy : y ∈ D) (hD : DomQ st K Vc D Scs T I Is s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.delete_deferred st ar s a y ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧
      DomQ st K Vc D Scs T I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
      L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ⦄ :=
  cdt.delete_deferred.zqG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO hap h hy hD hI hIs hN hY

theorem cdt.finalise_slot_immediate.zq (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ∧ ∀ v, r.1 = .Ok v → ClOK v.cleanup ⦄ :=
  cdt.finalise_slot_immediate.zqG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO hap h hx hxI hD hX hI hIs hN hY

theorem cdt.delete.zqI (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x I Is : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T I Is s) (hX : XQ st K Vc D Scs T I Is x s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  cdt.delete.zqIG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO hap h hx hxI hD hX hI hIs hN hY

theorem cdt.delete.zq (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  cdt.delete.zqG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO hap h hx hxI hD hX hN hY

theorem cdt.delete.threadQ (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinK st ar (L.ksb s0) Pt Ty K) (hTy : TyZ st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    {a : A} {x p : U64}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hxI : ¬ IslN (L.ksb s0) x)
    (hD : DomQ st K Vc D Scs T (L.idleW s) (L.mem s (scA (L.idleW s))) s) (hN : IrqN st (L.ksb s0) s)
    (hY : Ty s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ BufS T) (hxB : x ∉ BufS T)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) :
    cdt.delete st ar s a x true ⦃ r => JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 r.2.1 ⦄ :=
  cdt.delete.threadQG (a := a) hP hO hA hV hDO hDC hR (hK.toT hTy) hTy.toK hW hIO hap h hx hxI hD hN hY hc hid hpF hxB hcov

end zq

end ST
end R
end W7

end

end Fl4ProofsA64.P1
