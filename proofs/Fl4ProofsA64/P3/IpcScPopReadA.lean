/-
P3 (AArch64): the head-pop prefix changes the SC head and the two NEXT words.
The removed reply's PREV word is cleared after donation.
-/
import Fl4ProofsA64.P3.IpcScPopA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

theorem replyHeadMaskA {sc : U64} (he : sc.val % 2 = 0) :
    (sc ||| 1#u64) &&& ~~~1#u64 = sc := by
  calc
    (sc ||| 1#u64) &&& ~~~1#u64 =
        ((sc &&& ~~~1#u64) ||| 1#u64) &&& ~~~1#u64 :=
      congrArg (fun n : U64 => (n ||| 1#u64) &&& ~~~1#u64) (mask1_of_even he).symm
    _ = sc &&& ~~~1#u64 := Fl4ProofsA64.P1.nx_mask _ _ (Or.inr rfl)
    _ = sc := mask1_of_even he

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- Read the concrete NEXT and PREV fields of a live stack head. -/
theorem replyHeadWordsA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) :
    L.mem s (rNextA r) = sc ||| 1#u64 ∧
    L.mem s (rNextA r) &&& ~~~1#u64 = sc ∧
    L.mem s (rPrevA r) &&& ~~~1#u64 = rest.headD 0#u64 := by
  obtain ⟨y, n, _, hy⟩ := H.scr.sc sc hc
  have hscEven : sc.val % 2 = 0 := by
    have hb : 2 ∣ 2 ^ (n + minSchedContextBits) :=
      dvd_pow_self 2 (by unfold minSchedContextBits; omega)
    exact Nat.mod_eq_zero_of_dvd (hb.trans (Nat.dvd_of_mod_eq_zero hy.pl.align))
  obtain ⟨-, hm, -, hw⟩ := HS.stackRel sc hc
  rw [hl] at hm hw
  have hraw := hw 0 (by simp)
  simp only [List.getElem_cons_zero] at hraw
  have hprev : L.mem s (rPrevA r) = rest.headD 0#u64 := by
    cases rest <;> simpa [List.headD] using hraw.1
  have he : (rest.headD 0#u64).val % 2 = 0 := by
    cases re : rest with
    | nil => rfl
    | cons p ps =>
      have := (PE.rep p (hm p (by simp [re]))).1
      rw [List.headD_cons]
      omega
  exact ⟨hraw.2, by rw [hraw.2, replyHeadMaskA hscEven], by rw [hprev, mask1_of_even he]⟩

/-- The first stores of the extracted pop, down to the caller-SC read. -/
def replyPopPrepareA (s : S) (r : U64) : Result S := do
  let sc ← obj.Reply.next st r s
  let prev ← obj.Reply.prev st r s
  let raw ← obj.Reply.next_raw st r s
  let s1 ← obj.Sc.set_reply st sc s prev
  let s2 ← if prev != 0#u64 then obj.Reply.set_next_raw st prev s1 raw else ok s1
  obj.Reply.set_next st r s2 0#u64 false

end Store
end
end Fl4ProofsA64.P3.Endp
