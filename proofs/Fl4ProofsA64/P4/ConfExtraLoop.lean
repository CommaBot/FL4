/-
P4 (DESIGN.md §9), confidentiality **C3x-A, the extra-cap loop: the unwrap branch** (l4v `transfer_caps_loop`, caps to the message's own
endpoint become badge words in the receive buffer).

`transferCapsLoop ep rb n caps slots mi` for caps that are **all unwrapped** (`isEpCap cap ∧ ep = some (objRefOf cap)`) is explicit: each cap
writes its badge into the buffer word `bufferCptrIndex + n` (`setExtraBadge`, one `storeWordOffs`) and the message info records
which caps were unwrapped (`miLoop`); no CDT, no CNode write, no receive slot used. `loop_unwrap_eq` gives the one outcome (memory `badgeMem`,
message info `miLoop`), by induction on the caps; `badgeMem_agree`: two memories agreeing on `R` stay in agreement.

Precondition: every badge word of the buffer is aligned and in a user frame. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfRRDet

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open scoped Fl4SpecA64.P3xLaws
open Classical

variable {Z : Type} [StateExt Z] [ExtView Z]

noncomputable section

/-- `catch` of a lifted state computation is that computation (any handler). -/
theorem catch_liftE_any {σ α ε : Type} (n : NonDet σ α) (h : ε → NonDet σ α) (s : σ) :
    NonDetE.catch (NonDetE.liftE n : NonDetE σ ε α) h s = n s := by
  unfold NonDetE.catch NonDetE.liftE
  show NonDet.bind (NonDet.bind n (fun a => NonDet.pure (Except.ok a))) _ s = n s
  unfold NonDet.bind NonDet.pure
  ext x
  · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      simpa using hy ▸ hz
    · intro hx
      exact ⟨(.ok x.1, x.2), ⟨x, hx, rfl⟩, by simp⟩
  · simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro (h1 | ⟨y, ⟨z, hz, rfl⟩, hy⟩)
      · rcases h1 with h1 | ⟨_, _, h1⟩
        · exact h1
        · exact h1.elim
      · exact hy.elim
    · intro h1; exact Or.inl (Or.inl h1)

/-- Two lifted state computations in sequence are the lift of the sequence. -/
theorem liftE_seq {σ ε β : Type} (a : NonDet σ Unit) (b : NonDet σ β) :
    ((NonDetE.liftE a : NonDetE σ ε Unit) >>= fun _ => (NonDetE.liftE b : NonDetE σ ε β)) = NonDetE.liftE (a >>= fun _ => b) :=
  (ExceptT.lift_bind a (fun _ => b)).symm

/-- The memory after storing the badges of `caps` at the buffer words `bufferCptrIndex + n ..`. -/
def badgeMem (um : Word → Word8) (rb : ObjRef) : Nat → List (Cap × CslotPtr) → (Word → Word8)
  | _, [] => um
  | n, c :: cs => badgeMem (storeMem um (bufAddr rb (bufferCptrIndex + n)) (capEpBadge c.1)) rb (n + 1) cs

/-- The message info the loop returns when all caps are unwrapped. -/
def miLoop : Nat → List (Cap × CslotPtr) → MessageInfo → MessageInfo
  | n, [], mi => ⟨mi.miLength, BitVec.ofNat 64 n, mi.miCapsUnwrapped, mi.miLabel⟩
  | n, _ :: cs, mi => miLoop (n + 1) cs ⟨mi.miLength, mi.miExtraCaps, mi.miCapsUnwrapped ||| ((1 : Data) <<< n), mi.miLabel⟩

theorem badgeMem_agree {R : Word → Prop} {m m' : Word → Word8} (h : AgreeOn R m m') (rb : ObjRef) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat), AgreeOn R (badgeMem m rb n caps) (badgeMem m' rb n caps)
  | [], _ => h
  | _ :: cs, n => badgeMem_agree (storeMem_agree h _ _) rb cs (n + 1)

theorem loop_unwrap_eq (ep : Option ObjRef) (rb : ObjRef) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo) (σ : State Z),
      (∀ c ∈ caps, isEpCap c.1 ∧ ep = some (objRefOf c.1)) →
      (∀ i, i < caps.length → (bufAddr rb (bufferCptrIndex + n + i)).toNat % 8 = 0 ∧
        inUserFrame (bufAddr rb (bufferCptrIndex + n + i)) σ) →
      transferCapsLoop (Z := Z) ep rb n caps slots mi σ =
        ({(miLoop n caps mi, setUmD σ (badgeMem σ.machineState.underlyingMemory rb n caps))}, False)
  | [], n, slots, mi, σ, _, _ => by
    unfold transferCapsLoop miLoop badgeMem
    rfl
  | (cap, slot) :: more, n, slots, mi, σ, hu, hb => by
    have hc : isEpCap cap ∧ ep = some (objRefOf cap) := hu (cap, slot) (by simp)
    obtain ⟨hal, hfr⟩ := hb 0 (by simp)
    have hal' : (bufAddr rb (bufferCptrIndex + n)).toNat % 8 = 0 := by simpa using hal
    have hfr' : inUserFrame (bufAddr rb (bufferCptrIndex + n)) σ := by simpa using hfr
    have hst := storeWordOffs_eqD σ rb (bufferCptrIndex + n) (capEpBadge cap) hal' hfr'
    have ih := loop_unwrap_eq ep rb more (n + 1) slots
      ⟨mi.miLength, mi.miExtraCaps, mi.miCapsUnwrapped ||| ((1 : Data) <<< n), mi.miLabel⟩
      (setUmD σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + n)) (capEpBadge cap)))
      (fun c hc' => hu c (by simp [hc']))
      (fun i hi => by
        obtain ⟨a1, a2⟩ := hb (i + 1) (by simpa using hi)
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 i] using a1, ?_⟩
        have e : bufferCptrIndex + (n + 1) + i = bufferCptrIndex + n + (i + 1) := by omega
        rw [e]
        exact a2)
    have hc' : isEpCap cap = true ∧ ep = some (objRefOf cap) := hc
    simp only [transferCapsLoop, constOnFailure, NonDetE.returnOk, pure_bind]
    rw [if_pos hc', liftE_seq, catch_liftE_any]
    unfold setExtraBadge
    rw [nd_bind_one hst, ih]
    rfl

end

end Fl4ProofsA64.P4
