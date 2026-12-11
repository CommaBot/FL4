import Fl4ProofsA64.P1.S1aActUtGrow
import Fl4ProofsA64.P1.S1aR2RetypeNew
import Fl4ProofsA64.P1.MdbInvOpsA

/-!
P1 (aarch64, Wave 33 slot 4, W34 first shot): **`SlotTy` and `SysPlace` over the grown heap, from a Retype's creation record.**

For a creation record `S1aRtIn` of a RAM Retype that drops nothing (`H1 = H`):

* **`S1aRtIn.slots_en`**: an Endpoint / Notification creation leaves the slot set as it was.
* **`S1aRtIn.slotTy_en`**: every slot is typed at the end state over `H'` (Endpoint or Notification). The cap types come from the record (a cap is a kept one, a new one, `Null` or `Untyped`), the `PREV` / `NEXT` words from the MDB lists of `SysL` at the end.
* **`S1aRtIn.sysPlace_ep`**: `SysPlace` over `H'` at the decode's `extra` / `slot`, for an **Endpoint**.

Notification is not covered by `sysPlace_ep`: its words join `Ω`, so `SysPlace.win` needs the Untyped's region to lie in the kernel window, which no premise here says.

Premises: `SysL` over `H'` at the end state (a field of the chain there), `SlotPlaced H OS` (a field of the chain at the start). No new premise kind. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section
variable
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
  (hnt : nt.val = 2 ∨ nt.val = 3) (h1 : H1 = H)
include E hnt h1

/-- **An Endpoint / Notification creation that drops nothing keeps the slot set.** -/
theorem S1aRtIn.slots_en (hsp : SlotPlaced H OS) : s1aRtSlots OS1 dev nt us aligned win = OS := by
  apply Set.Subset.antisymm
  · rintro x (h | h)
    · exact E.creation.os x h
    · exact (NewSl.en_false hnt h).elim
  · intro x hx
    obtain ⟨-, t, k, obj, low, high, -⟩ := hsp x hx
    have off := E.creation.hole t k (by rw [h1]; exact obj)
    refine Or.inl (E.creation.kin x hx ?_)
    generalize (2 : Nat) ^ k.bits = K at off high
    omega

omit hnt in
theorem S1aRtIn.grow_en {t : U64} {k : HKind} (h : H t = some k) : H' t = some k :=
  E.creation.grow t k (by rw [h1]; exact h)

/-- An object of the grown heap is an old one, or a new Endpoint / Notification. -/
theorem S1aRtIn.new_en {t : U64} {k : HKind} (h : H' t = some k) :
    H t = some k ∨ (nt.val = 2 ∧ k = .ep) ∨ (nt.val = 3 ∧ k = .ntfn) := by
  rcases E.creation.ex t k h with old | ⟨-, j, -, -, new⟩
  · exact Or.inl (by rw [← h1]; exact old)
  rcases hnt with two | three
  · rw [two] at new
    exact Or.inr (Or.inl ⟨two, (Option.some.inj new).symm⟩)
  · rw [three] at new
    exact Or.inr (Or.inr ⟨three, (Option.some.inj new).symm⟩)

theorem S1aRtIn.tcbs_en : H'.tcbs = H.tcbs := by
  ext t
  constructor
  · intro h
    rcases E.new_en hnt h1 h with old | ⟨-, e⟩ | ⟨-, e⟩
    · exact old
    · cases e
    · cases e
  · exact E.grow_en h1

theorem S1aRtIn.replies_en : H'.replies = H.replies := by
  ext t
  constructor
  · intro h
    rcases E.new_en hnt h1 h with old | ⟨-, e⟩ | ⟨-, e⟩
    · exact old
    · cases e
    · cases e
  · exact E.grow_en h1

omit hnt in
theorem S1aRtIn.omega_en {b : U64} (h : b ∈ H.omega) : b ∈ H'.omega := by
  obtain ⟨al, t, k, obj, kind, inside⟩ := h
  exact ⟨al, t, k, E.grow_en h1 obj, kind, inside⟩

omit hnt in
/-- No old `Ω` word becomes a frame word: new objects are disjoint from the old ones. -/
theorem S1aRtIn.frame_en {b : U64} (old : b ∈ H.omega) (new : b ∈ H'.frame) : b ∈ H.frame := by
  obtain ⟨-, t0, k0, obj0, -, in0⟩ := old
  obtain ⟨al, t, k, obj, kind, inside⟩ := new
  cases e : H t with
  | some k' =>
    have same : k' = k := Option.some.inj ((E.grow_en h1 e).symm.trans obj)
    subst same
    exact ⟨al, t, k', e, kind, inside⟩
  | none =>
    have ne : t0 ≠ t := fun h => by rw [h, e] at obj0; cases obj0
    have apart := E.heapOK.disj t0 k0 t k (E.grow_en h1 obj0) obj ne
    unfold InObj at in0 inside
    generalize (2 : Nat) ^ k0.bits = K0 at apart in0
    generalize (2 : Nat) ^ k.bits = K at apart inside
    omega

theorem S1aRtIn.slotW_en {x : U64} (h : W7.SlotW H.tcbs H.omega H.frame x) :
    W7.SlotW H'.tcbs H'.omega H'.frame x := by
  rw [E.tcbs_en hnt h1]
  exact ⟨h.1, fun o a b => (h.2 o a b).imp id fun g => ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩

/-- **Every slot is typed over the grown heap at the end state** (module docstring). -/
theorem S1aRtIn.slotTy_en (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SlotTy st H'.tcbs H'.omega H'.frame H' H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q := by
  have eOS := E.slots_en hnt h1 hsp
  intro x hx
  refine ⟨fun c hc => ?_, ?_⟩
  · have cap : capA st q x = c := okinj ((CapRt.decode_eq _ _).symm.trans hc)
    by_cases null : c = .Null
    · rw [null]; exact CapTy.null
    by_cases untyped : ∃ a b d e, c = .Untyped a b d e
    · obtain ⟨a, b, d, e, rfl⟩ := untyped
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction
    rcases E.capAt hx cap null (fun a b d e h => untyped ⟨a, b, d, e, h⟩) with ⟨old, -, kept⟩ | ⟨j, hj, -, new⟩
    · have typed := (E.place.ty x old).1 c (by rw [CapRt.decode_eq]; exact congrArg ok kept)
      obtain ⟨⟨ht, hirq, hio, hcn, hz, hth⟩, hin⟩ := typed  -- audit:anon-ok `A5.I.DelCapOK` is a `def` of conjunctions
      refine ⟨⟨⟨?_, ?_, ?_⟩, hirq, hio, ?_, ?_, ?_⟩, ?_⟩  -- audit:anon-ok `A5.I.DelCapOK` / `CapTyped` are `def`s of conjunctions
      · exact fun p b x y z w e => E.grow_en h1 (ht.1 p b x y z w e)
      · exact fun p b x y e => ⟨E.grow_en h1 (ht.2.1 p b x y e).2, E.grow_en h1 (ht.2.1 p b x y e).2⟩
      · intro p g e
        rw [E.replies_en hnt h1]
        exact ht.2.2 p g e
      · exact fun p r g b e => ⟨E.slotW_en hnt h1 (hcn p r g b e).1, fun i hi => E.slotW_en hnt h1 ((hcn p r g b e).2 i hi)⟩
      · exact fun p t n e => ⟨E.slotW_en hnt h1 (hz p t n e).1, fun i hi => E.slotW_en hnt h1 ((hz p t n e).2 i hi)⟩
      · intro p e
        rw [E.tcbs_en hnt h1]
        exact hth p e
      · rw [eOS]; exact hin
    · rcases hnt with two | three
      · have isEp : c = .Endpoint (bjA aligned (zA nt.val us) j) 0#u64 true true true true := by
          rw [new, two]; rfl
        have obj : H' (bjA aligned (zA nt.val us) j) = some .ep := E.creation.hn hd j hj .ep (by rw [two]; rfl)
        rw [isEp]
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> try contradiction
        rename_i h
        injection h with e
        rw [← e]; exact obj
      · have isNt : c = .Notification (bjA aligned (zA nt.val us) j) 0#u64 true true := by
          rw [new, three]; rfl
        have obj : H' (bjA aligned (zA nt.val us) j) = some .ntfn := E.creation.hn hd j hj .ntfn (by rw [three]; rfl)
        rw [isNt]
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> try contradiction
        rename_i h
        injection h with e
        rw [← e]; exact ⟨obj, obj⟩
  · obtain ⟨G, links, -, -, nulls, -⟩ := B.sys.stz.1.1.mdbS
    by_cases null : capA st q x = .Null
    · obtain ⟨prev, next⟩ := nulls x hx null
      refine ⟨Or.inl prev, fun n e => Or.inl ?_⟩
      exact (okinj ((sext48_eq _).symm.trans e)).symm.trans next
    have member : x ∈ G.flatten := (links.members x).2 ⟨hx, null⟩
    refine ⟨?_, fun n e => ?_⟩
    · by_cases zero : L.mem q (wa x 16#u64) = 0#u64
      · exact Or.inl zero
      exact Or.inr ((links.members _).1 (links.prev_linkA member zero).1).1
    · have en : n = NxA st q x := (okinj ((sext48_eq _).symm.trans e)).symm
      rw [en]
      by_cases zero : NxA st q x = 0#u64
      · exact Or.inl zero
      exact Or.inr ((links.members _).1 (links.next_linkA member zero).1).1

end

/-- **`SysPlace` over the grown heap after an Endpoint Retype that drops nothing** (module docstring). -/
theorem S1aRtIn.sysPlace_ep
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (two : nt.val = 2) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  have hnt : nt.val = 2 ∨ nt.val = 3 := Or.inl two
  have eOS := E.slots_en hnt h1 hsp
  have eT := E.tcbs_en hnt h1
  have sub : ∀ b ∈ H'.omega, b ∈ H.omega := by
    rintro b ⟨al, t, k, obj, kind, inside⟩
    rcases E.new_en hnt h1 obj with old | ⟨-, e⟩ | ⟨three, -⟩
    · exact ⟨al, t, k, old, kind, inside⟩  -- audit:anon-ok membership in `Heap.omega`, a set `def` (∧ / ∃)
    · subst e
      rcases kind with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    · omega
  have ty := E.slotTy_en hnt h1 hd hsp B
  rw [eOS] at ty ⊢
  exact
    { heap := E.heapOK
      os :=
        { slot := fun x hx => E.slotW_en hnt h1 (E.place.os.slot x hx)
          fit := E.place.os.fit
          disj := E.place.os.disj
          nz := E.place.os.nz }
      win := ⟨fun t ht => E.place.win.tcb t (by rw [eT] at ht; exact ht), fun b hb => E.place.win.omega b (sub b hb)⟩
      ty := ty
      core0 := E.place.core0
      ext := E.place.ext
      src := E.place.src
      slotw := by
        rw [eT]
        exact ⟨E.place.slotw.1, fun o a b => (E.place.slotw.2 o a b).imp id fun g =>
          ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩
      wu := by rw [E.ksb]; exact E.place.wu }

end Fl4ProofsA64.P1.W7.R.ST
