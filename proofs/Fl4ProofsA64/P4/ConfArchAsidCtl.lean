/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2a-2: `makePool`** (l4v `perform_asid_control_invocation_reads_respects`).

Reusable interface for E2b: `MemRw` (a machine operation that only rewrites the memory by a function that respects agreement on any set of
addresses), `freeMemory_memRw`, `doMachineOp_memRw_rr`; `detype_same` (both runs delete the same region whose objects the subject
reads), `deleteObjects_rr`. No premises beyond the readable region. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcUtMach
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- A machine operation that only rewrites the memory, by a function `F` that respects agreement on any set of addresses. -/
def MemRw (m : MachineMonad Unit) : Prop := ∃ F : (Word → Word8) → (Word → Word8),
  (∀ (P : Word → Prop) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) → ∀ a, P a → F m1 a = F m2 a) ∧
  ∀ (ms : MachineState) (x : Unit × MachineState), x ∈ (m ms).1 → x.2 = { ms with underlyingMemory := F ms.underlyingMemory }

theorem MemRw.bind {m n : MachineMonad Unit} (hm : MemRw m) (hn : MemRw n) : MemRw (m >>= fun _ => n) := by
  obtain ⟨F, cF, eF⟩ := hm
  obtain ⟨G, cG, eG⟩ := hn
  refine ⟨fun mem => G (F mem), fun P m1 m2 h a ha => cG P _ _ (fun b hb => cF P m1 m2 h b hb) a ha, fun ms x hx => ?_⟩
  obtain ⟨y, hy, h2⟩ := nbind_mem hx
  rw [eG y.2 x h2, eF ms y hy]

theorem MemRw.pure : MemRw (NonDet.pure () : MachineMonad Unit) :=
  ⟨id, fun _ _ _ h a ha => h a ha, fun ms x hx => by
    have e : x = ((), ms) := hx
    rw [e]; rfl⟩

theorem foldl_agree (P : Word → Prop) (g : Int → Word) (v : Int → Word8) :
    ∀ (l : List Int) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) →
      ∀ a, P a → l.foldl (fun m i => Function.update m (g i) (v i)) m1 a = l.foldl (fun m i => Function.update m (g i) (v i)) m2 a := by
  intro l
  induction l with
  | nil => intro m1 m2 h a ha; exact h a ha
  | cons i l ih =>
    intro m1 m2 h a ha
    refine ih _ _ (fun b hb => ?_) a ha
    by_cases e : b = g i
    · subst e; simp
    · simp [Function.update_of_ne e, h b hb]

theorem storeWord_memRw (p w : Word) : MemRw (storeWord p w) := by
  refine ⟨fun m => (intUpto 0 7).foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i) ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) m,
    fun P m1 m2 h a ha => foldl_agree P (fun i => p + BitVec.ofInt 64 i) (fun i => (wordRsplit w : List Word8).getD (7 - i.toNat) 0) _ m1 m2 h a ha,
    fun ms x hx => ?_⟩
  unfold storeWord at hx
  obtain ⟨y, hy, h2⟩ := nbind_mem hx
  have e1 : y = ((), ms) := hy.2
  subst e1
  have e : x = _ := h2
  rw [e]

theorem mapMx_memRw {ι : Type} (f : ι → MachineMonad Unit) (h : ∀ i, MemRw (f i)) : ∀ l : List ι, MemRw (NonDet.mapMx f l)
  | [] => by
    have e : (NonDet.mapMx f ([] : List ι) : MachineMonad Unit) = NonDet.pure () := rfl
    rw [e]; exact MemRw.pure
  | i :: l => by
    have e : (NonDet.mapMx f (i :: l) : MachineMonad Unit) = (f i >>= fun _ => NonDet.mapMx f l) := rfl
    rw [e]; exact MemRw.bind (h i) (mapMx_memRw f h l)

theorem freeMemory_memRw (ptr : Word) (bits : Nat) : MemRw (freeMemory ptr bits) :=
  mapMx_memRw _ (fun p => storeWord_memRw p 0) _
