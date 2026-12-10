/-
P4 (DESIGN.md §9), x86_64 confidentiality **W22 S2 (A1): deterministic lookups in a radix-1 root CNode** (`ConfEntryRadix1LookX`, over `ConfEntrySendLX`; prefix `r1_`).

`cewt_resolve` / `cewt_look` only say the lookup does not fault (and only for the all-zero address, slot `[false]`). Here the outcome is **exactly one**: `r1_D m σ a` says the outcomes of `m` from `σ` are exactly `ok a` at the unchanged `σ`.
For any state `σ` whose thread `t` has the root CNode `rootCnCap` (radix 1, no guard) as its CSpace root, and whose slot `[b]` of the root CNode `rC` holds a non-CNode cap `nxt`:
* `r1_resolve`: `resolveAddressBits (rootCnCap, b :: rest)` (`rest ≠ []`, i.e. any `toBl cptr` of 64 bits with first bit `b`) returns `((rC, [b]), rest)`;
* `r1_lookupSlot`: `lookupSlotForThread t (b :: rest)` returns the same;
* `r1_lookupCap`: `lookupCapAndSlot t (b :: rest)` returns `(nxt, (rC, [b]))`, and under `capFaultOnFailure` too (`r1_lookupCapF`).
Nothing here mentions a world: the statements are for any state and any CPtr (`toBl cptr = b :: rest`).
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntrySendLX
import Fl4Proofs.P3.CnodeRevoke

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- **`m` has exactly one outcome from `σ`**: `ok a` at the unchanged `σ`. -/
def r1_D {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) (a : α) : Prop :=
  ∀ x, x ∈ (m σ).1 ↔ x = (Except.ok a, σ)

theorem r1_D_pure {ε α : Type} (a : α) (σ : State Unit) : r1_D (NonDetE.returnOk a : NonDetE (State Unit) ε α) σ a :=
  fun _ => Iff.rfl

theorem r1_D_bind {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {σ : State Unit}
    {a : α} {b : β} (hm : r1_D m σ a) (hf : r1_D (f a) σ b) : r1_D (m >>= f) σ b := by
  intro x
  constructor
  · intro hx
    rcases bindE_mem hx with ⟨a', s', h1, h2⟩ | ⟨e, s', h1, -⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj ((hm _).1 h1)
      have e1' := Except.ok.inj e1
      subst e1'
      subst e2
      exact (hf _).1 h2
    · exact absurd (Prod.mk.inj ((hm _).1 h1)).1 (by simp)
  · intro hx
    subst hx
    exact Fl4Proofs.P3.mem_bindE_ok ((hm _).2 rfl) ((hf _).2 rfl)

theorem r1_D_liftE {ε α : Type} {m : SMonad Unit α} {σ : State Unit} {a : α}
    (h : ∀ y, y ∈ (m σ).1 ↔ y = (a, σ)) : r1_D (NonDetE.liftE m : NonDetE (State Unit) ε α) σ a := by
  intro x
  constructor
  · intro hx
    obtain ⟨a', s', hm, e⟩ := liftE_mem hx
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((h _).1 hm)
    subst e1
    subst e2
    exact e
  · intro hx
    subst hx
    exact Fl4Proofs.P3.mem_bind_nd (m := m) (f := fun a => NonDet.pure (Except.ok a)) ((h _).2 rfl) rfl

theorem r1_D_handle {ε ε' α : Type} {m : NonDetE (State Unit) ε α} {h : ε → NonDetE (State Unit) ε' α} {σ : State Unit} {a : α}
    (hm : r1_D m σ a) : r1_D (NonDetE.handleE m h) σ a := by
  intro x
  constructor
  · intro hx
    unfold NonDetE.handleE at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain rfl := (hm y).1 hy
    exact hx
  · intro hx
    subst hx
    unfold NonDetE.handleE
    exact Fl4Proofs.P3.mem_bind_nd (m := ExceptT.run m) ((hm _).2 rfl) rfl

theorem r1_D_whenF {ε : Type} {P : Prop} [Decidable P] (hP : ¬ P) (m : NonDetE (State Unit) ε Unit) (σ : State Unit) :
    r1_D (NonDetE.whenE P m) σ () := by
  unfold NonDetE.whenE; rw [if_neg hP]; exact r1_D_pure _ _

/-! ## The lookups -/

/-- `getCap` of a slot with a cap has exactly that outcome. -/
theorem r1_getCap {σ : State Unit} {o : ObjRef} {c : CnodeIndex} {a : Cap} (h : capOpt (σ.kheap o) c = some a) :
    ∀ y, y ∈ (getCap (Z := Unit) (o, c) σ).1 ↔ y = (a, σ) := by
  intro y
  rw [(getCap_set_iff σ o c a).2 h]
  exact Set.mem_singleton_iff

/-- **A radix-1 root CNode resolves any address whose first bit names a non-CNode slot.** -/
theorem r1_resolve {σ : State Unit} {b : Bool} {rest : List Bool} {nxt : Cap} (hr : rest ≠ [])
    (hC : capOpt (σ.kheap rC.bv) [b] = some nxt) (hn : isCnodeCap nxt = false) :
    r1_D (resolveAddressBits (Z := Unit) (rootCnCap, b :: rest)) σ ((rC.bv, [b]), rest) := by
  unfold resolveAddressBits resolveAddressBits'
  rw [dif_neg (by decide)]
  refine r1_D_bind (a := ()) (r1_D_whenF (by simp) _ _) ?_
  try dsimp only
  refine r1_D_bind (a := ()) (r1_D_whenF (by simp) _ _) ?_
  try dsimp only
  refine r1_D_bind (r1_D_pure _ _) ?_
  try dsimp only
  rw [dif_neg (by simpa using hr)]
  refine r1_D_bind (a := nxt) (r1_D_liftE (r1_getCap (by simpa using hC))) ?_
  try dsimp only
  rw [if_neg (by simp [hn])]
  exact r1_D_pure _ _

theorem r1_lookupSlot {σ : State Unit} {t : ObjRef} {x : Tcb} {b : Bool} {rest : List Bool} {nxt : Cap}
    (hk : σ.kheap t = some (.tcb x)) (hc : x.tcbCtable = rootCnCap) (hr : rest ≠ [])
    (hC : capOpt (σ.kheap rC.bv) [b] = some nxt) (hn : isCnodeCap nxt = false) :
    r1_D (lookupSlotForThread (Z := Unit) t (b :: rest)) σ ((rC.bv, [b]), rest) := by
  unfold lookupSlotForThread
  refine r1_D_bind (a := x) (r1_D_liftE fun y => ?_) ?_
  · exact (cewf_getsThe (show getTcb t σ = some x by simp [getTcb, readObject, hk]) y).trans Set.mem_singleton_iff
  · try dsimp only
    rw [hc]
    exact r1_resolve hr hC hn

theorem r1_lookupCap {σ : State Unit} {t : ObjRef} {x : Tcb} {b : Bool} {rest : List Bool} {nxt : Cap}
    (hk : σ.kheap t = some (.tcb x)) (hc : x.tcbCtable = rootCnCap) (hr : rest ≠ [])
    (hC : capOpt (σ.kheap rC.bv) [b] = some nxt) (hn : isCnodeCap nxt = false) :
    r1_D (lookupCapAndSlot (Z := Unit) t (b :: rest)) σ (nxt, (rC.bv, [b])) := by
  unfold lookupCapAndSlot
  refine r1_D_bind (a := ((rC.bv, [b]), rest)) (r1_lookupSlot hk hc hr hC hn) ?_
  try dsimp only
  refine r1_D_bind (a := nxt) (r1_D_liftE (r1_getCap hC)) ?_
  exact r1_D_pure _ _

/-- The same under `capFaultOnFailure`, the form `handleInvocation` uses. -/
theorem r1_lookupCapF {σ : State Unit} {t : ObjRef} {x : Tcb} {b : Bool} {rest : List Bool} {nxt : Cap} (cp : ObjRef) (rp : Bool)
    (hk : σ.kheap t = some (.tcb x)) (hc : x.tcbCtable = rootCnCap) (hr : rest ≠ [])
    (hC : capOpt (σ.kheap rC.bv) [b] = some nxt) (hn : isCnodeCap nxt = false) :
    r1_D (capFaultOnFailure (Z := Unit) cp rp (lookupCapAndSlot t (b :: rest))) σ (nxt, (rC.bv, [b])) := by
  unfold capFaultOnFailure
  exact r1_D_handle (r1_lookupCap hk hc hr hC hn)

end

end Fl4Proofs.P4
