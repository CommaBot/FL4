/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the reply argument of a receive** (`RecvReplyPinA`) as the data every receive
arm needs: the spec's reply argument (`ReplyArgA`), FL4's (`ReplyCapA`), the unlinked-reply fact for `take_reply`, and
the reply object's membership. Shared by the reply-case arms (`recvSendA`, `recvBlockRA`).

* **`RecvReplyPinA.data`**: from `RecvReplyPinA` and the register value `rv` (0, or the reply named by the cap).

[P] none. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPollA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {s : S} {t : U64} {Rp : Set U64}

/-- **The reply data of a receive** (module docstring). -/
theorem RecvReplyPinA.data {canReply : Bool} {rc : capability.Cap} {rv : U64}
    (hrp : RecvReplyPinA (st := st) s t Rp canReply rc)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g) :
    ReplyArgA Rp (L.mem s) rc (absCapA rc) rv ∧ ReplyCapA Rp rc (absCapA rc) rv ∧
      (∀ b, rc = .Reply rv b → L.mem s (Endp.rTcbA rv) = 0#u64 ∨ L.mem s (Endp.rTcbA rv) = t) ∧
      (∀ r g, rc = .Reply r g → r ∈ Rp ∧ L.mem s (Endp.rTcbA r) = 0#u64) := by
  rcases hrp with ⟨-, rfl⟩ | ⟨-, r0, g, rfl, hr, h0, -⟩
  · obtain ⟨-, rfl⟩ : (capability.Cap.Null = .Null ∧ rv = 0#u64) := by
      rcases hrv with h | ⟨g, h⟩
      · exact h
      · cases h
    refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro b h; cases h
    · intro r g h; cases h
  · have hrv' : rv = r0 := by
      rcases hrv with h | ⟨g', h⟩
      · cases h.1
      · exact (capability.Cap.Reply.inj h).1.symm
    subst hrv'
    exact ⟨Or.inr ⟨g, _, rfl, rfl, hr, h0⟩, Or.inr ⟨g, _, rfl, rfl, hr⟩, fun _ _ => Or.inl h0,
      fun r g' h => by
        obtain ⟨e, -⟩ := capability.Cap.Reply.inj h
        subst e
        exact ⟨hr, h0⟩⟩

end

end

end Fl4ProofsA64.P3
