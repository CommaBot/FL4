/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA`): **l4v `transfer_caps_loop`, one iteration at a time** (spec side
of the extra-cap transfer loop).

* `SUnwA ep c`: the spec unwraps `c` (an endpoint cap to the message's endpoint); `miAtA mi n`: the result of
  stopping at `n`.
* Outcome membership, each arm of the loop: `tcl_nilA` (no caps left), `tcl_unwrapA` (the badge stored, then
  the rest), `tcl_noSlotA` (no receive slot left), `tcl_deriveErrA` / `tcl_deriveNullA` (the derivation fails
  or gives the null cap: stop, the state kept), `tcl_insertA` (the derived cap inserted into the receive slot,
  then the rest with no slot).
* `transferCaps_memA`: `transfer_caps` with a receive buffer from the receive-slot lookup's single outcome.

New module; no existing statement changed; no named premise.
-/
import Fl4ProofsA64.P3.IpcRecvSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

/-- The spec unwraps `c`: an endpoint cap to the message's endpoint. -/
def SUnwA (ep : Option ObjRef) (c : Cap) : Prop := isEpCap c = true ∧ ep = some (objRefOf c)

instance (ep : Option ObjRef) (c : Cap) : Decidable (SUnwA ep c) := by unfold SUnwA; infer_instance

/-- The loop's result when it stops at `n`. -/
def miAtA (mi : MessageInfo) (n : Nat) : MessageInfo :=
  ⟨mi.miLength, BitVec.ofNat 64 n, mi.miCapsUnwrapped, mi.miLabel⟩

section
variable {σ ε α β : Type}

theorem run_bind_memA {m : Fl4Spec.NonDetE σ ε α} {f : α → Fl4Spec.NonDetE σ ε β} {s s1 : σ} {a : α}
    {r : Except ε β × σ} (h1 : (.ok a, s1) ∈ (m.run s).1) (h2 : r ∈ ((f a).run s1).1) :
    r ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]
  exact ⟨(.ok a, s1), h1, h2⟩

theorem run_bind_errMemA {m : Fl4Spec.NonDetE σ ε α} {f : α → Fl4Spec.NonDetE σ ε β} {s s1 : σ} {e : ε}
    (h1 : (.error e, s1) ∈ (m.run s).1) : (.error e, s1) ∈ ((m >>= f).run s).1 := by
  rw [ExceptT.run_bind]
  exact ⟨(.error e, s1), h1, rfl⟩

theorem liftE_memA' {m : Fl4Spec.NonDet σ α} {s s1 : σ} {a : α} (h : (a, s1) ∈ (m s).1) :
    (.ok a, s1) ∈ ((Fl4Spec.NonDetE.liftE (ε := ε) m).run s).1 := by
  unfold Fl4Spec.NonDetE.liftE
  rw [ExceptT.run_lift]
  exact ⟨(a, s1), h, rfl⟩

theorem catch_okMemA {m : Fl4Spec.NonDetE σ ε α} {h : ε → Fl4Spec.NonDet σ α} {s s1 : σ} {a : α}
    (hm : (.ok a, s1) ∈ (m.run s).1) : (a, s1) ∈ (Fl4Spec.NonDetE.catch m h s).1 :=
  ⟨(.ok a, s1), hm, rfl⟩

theorem catch_errMemA {m : Fl4Spec.NonDetE σ ε α} {h : ε → Fl4Spec.NonDet σ α} {s s1 : σ} {e : ε}
    {r : α × σ} (hm : (.error e, s1) ∈ (m.run s).1) (hh : r ∈ (h e s1).1) :
    r ∈ (Fl4Spec.NonDetE.catch m h s).1 :=
  ⟨(.error e, s1), hm, hh⟩

end

variable {ep : Option ObjRef} {rb : ObjRef}

theorem tcl_nilA (n : Nat) (slots : List CslotPtr) (mi : MessageInfo) (σ : State Unit) :
    (miAtA mi n, σ) ∈ (transferCapsLoop (Z := Unit) ep rb n [] slots mi σ).1 := by
  simp only [transferCapsLoop]
  exact Set.mem_singleton _

theorem tcl_unwrapA {n : Nat} {cap : Cap} {slot : CslotPtr} {more : List (Cap × CslotPtr)}
    {slots : List CslotPtr} {mi : MessageInfo} {σ σ1 : State Unit} {r : MessageInfo × State Unit}
    (hu : SUnwA ep cap) (hs : ((), σ1) ∈ (setExtraBadge (Z := Unit) rb (capEpBadge cap) n σ).1)
    (hr : r ∈ (transferCapsLoop (Z := Unit) ep rb (n + 1) more slots
      ⟨mi.miLength, mi.miExtraCaps, mi.miCapsUnwrapped ||| ((1 : Data) <<< n), mi.miLabel⟩ σ1).1) :
    r ∈ (transferCapsLoop (Z := Unit) ep rb n ((cap, slot) :: more) slots mi σ).1 := by
  rw [transferCapsLoop]
  unfold constOnFailure
  obtain ⟨r1, r2⟩ := r
  apply catch_okMemA
  refine run_bind_memA (a := transferCapsLoop ep rb (n + 1) more) (s1 := σ) (Set.mem_singleton _) ?_
  have hc : (isEpCap cap = true ∧ ep = some (objRefOf cap)) := hu
  rw [if_pos hc]
  exact run_bind_memA (liftE_memA' hs) (liftE_memA' hr)

theorem tcl_noSlotA {n : Nat} {cap : Cap} {slot : CslotPtr} {more : List (Cap × CslotPtr)}
    {mi : MessageInfo} {σ : State Unit} (hu : ¬ SUnwA ep cap) :
    (miAtA mi n, σ) ∈ (transferCapsLoop (Z := Unit) ep rb n ((cap, slot) :: more) [] mi σ).1 := by
  rw [transferCapsLoop]
  unfold constOnFailure
  apply catch_okMemA
  refine run_bind_memA (a := transferCapsLoop ep rb (n + 1) more) (s1 := σ) (Set.mem_singleton _) ?_
  have hc : ¬ (isEpCap cap = true ∧ ep = some (objRefOf cap)) := hu
  simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false]
  exact Set.mem_singleton _

theorem tcl_deriveErrA {n : Nat} {cap : Cap} {slot : CslotPtr} {more : List (Cap × CslotPtr)}
    {slots : List CslotPtr} {mi : MessageInfo} {σ : State Unit} (hu : ¬ SUnwA ep cap) (hsl : slots ≠ [])
    {e : SyscallError} (hd : (deriveCap (Z := Unit) slot cap).run σ = ({(.error e, σ)}, False)) :
    (miAtA mi n, σ) ∈ (transferCapsLoop (Z := Unit) ep rb n ((cap, slot) :: more) slots mi σ).1 := by
  rw [transferCapsLoop]
  unfold constOnFailure
  refine catch_errMemA (e := e) (s1 := σ) ?_ (Set.mem_singleton _)
  refine run_bind_memA (a := transferCapsLoop ep rb (n + 1) more) (s1 := σ) (Set.mem_singleton _) ?_
  have hc : ¬ (isEpCap cap = true ∧ ep = some (objRefOf cap)) := hu
  simp only [hc, ↓reduceIte, hsl, ne_eq, not_false_eq_true]
  exact run_bind_errMemA (by rw [hd]; exact Set.mem_singleton _)

theorem tcl_deriveNullA {n : Nat} {cap : Cap} {slot : CslotPtr} {more : List (Cap × CslotPtr)}
    {slots : List CslotPtr} {mi : MessageInfo} {σ : State Unit} (hu : ¬ SUnwA ep cap) (hsl : slots ≠ [])
    (hd : (deriveCap (Z := Unit) slot cap).run σ = ({(.ok .nullCap, σ)}, False)) :
    (miAtA mi n, σ) ∈ (transferCapsLoop (Z := Unit) ep rb n ((cap, slot) :: more) slots mi σ).1 := by
  rw [transferCapsLoop]
  unfold constOnFailure
  refine catch_errMemA (s1 := σ) (e := (Fl4SpecA64.undefined : SyscallError)) ?_ (Set.mem_singleton _)
  refine run_bind_memA (a := transferCapsLoop ep rb (n + 1) more) (s1 := σ) (Set.mem_singleton _) ?_
  have hc : ¬ (isEpCap cap = true ∧ ep = some (objRefOf cap)) := hu
  simp only [hc, ↓reduceIte, hsl, ne_eq, not_false_eq_true]
  refine run_bind_memA (by rw [hd]; exact Set.mem_singleton _) ?_
  simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte]
  exact run_bind_errMemA (Set.mem_singleton _)

theorem tcl_insertA {n : Nat} {cap cap' : Cap} {slot d : CslotPtr} {more : List (Cap × CslotPtr)}
    {mi : MessageInfo} {σ σ1 : State Unit} {r : MessageInfo × State Unit} (hu : ¬ SUnwA ep cap)
    (hd : (deriveCap (Z := Unit) slot cap).run σ = ({(.ok cap', σ)}, False)) (hn : cap' ≠ .nullCap)
    (hi : ((), σ1) ∈ (capInsert (Z := Unit) cap' slot d σ).1)
    (hr : r ∈ (transferCapsLoop (Z := Unit) ep rb (n + 1) more [] mi σ1).1) :
    r ∈ (transferCapsLoop (Z := Unit) ep rb n ((cap, slot) :: more) [d] mi σ).1 := by
  rw [transferCapsLoop]
  unfold constOnFailure
  obtain ⟨r1, r2⟩ := r
  apply catch_okMemA
  refine run_bind_memA (a := transferCapsLoop ep rb (n + 1) more) (s1 := σ) (Set.mem_singleton _) ?_
  have hc : ¬ (isEpCap cap = true ∧ ep = some (objRefOf cap)) := hu
  simp only [hc, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  refine run_bind_memA (by rw [hd]; exact Set.mem_singleton _) ?_
  simp only [Fl4Spec.NonDetE.whenE, hn, ↓reduceIte]
  refine run_bind_memA (Set.mem_singleton _) ?_
  refine run_bind_memA (liftE_memA' hi) ?_
  exact liftE_memA' hr

/-- `transfer_caps` with a receive buffer, from the receive-slot lookup's one outcome. -/
theorem transferCaps_memA {mi : MessageInfo} {caps : List (Cap × CslotPtr)} {t : ObjRef} {σ : State Unit}
    {sl : List CslotPtr} (hs : getReceiveSlots (Z := Unit) t (some rb) σ = ({(sl, σ)}, False))
    {r : MessageInfo × State Unit}
    (hr : r ∈ (transferCapsLoop (Z := Unit) ep rb 0 caps sl ⟨mi.miLength, 0, 0, mi.miLabel⟩ σ).1) :
    r ∈ (transferCaps (Z := Unit) mi caps ep t (some rb) σ).1 := by
  unfold transferCaps
  rw [nd_bind_one hs]
  exact ⟨(_, σ), Set.mem_singleton _, hr⟩

end
end Fl4ProofsA64.P3.Endp
