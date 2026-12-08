/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2a-2: `makePool`** (l4v `perform_asid_control_invocation_reads_respects`).

Reusable interface for E2b: `MemRw` (a machine operation that only rewrites the memory by a function that respects agreement on any set of
addresses), `freeMemory_memRw`, `doMachineOp_memRw_rr`; `detype_same` (both runs delete the same set of objects), `deleteObjects_rr`. No premises. No [J]/[P]/[W].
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

/-- The state with its memory rewritten by `F`. -/
abbrev memSet (F : (Word → Word8) → (Word → Word8)) (s : State DetExt) : State DetExt :=
  { s with machineState := { s.machineState with underlyingMemory := F s.machineState.underlyingMemory } }

theorem StatesEquivFor.memRw {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) {F : (Word → Word8) → (Word → Word8)}
    (cF : ∀ (P : Word → Prop) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) → ∀ a, P a → F m1 a = F m2 a) :
    StatesEquivFor P Q R S (memSet F s) (memSet F t) :=
  { h with
    kheap := h.kheap
    machine := ⟨fun a ha => cF P _ _ h.machine.1 a ha, h.machine.2⟩
    asids := h.asids
    hyp := h.hyp
    fpu := h.fpu }

/-- A machine operation that only rewrites the memory respects the equivalences. -/
theorem doMachineOp_memRw_rr (aag : PASA L) (l : L) {m : MachineMonad Unit} (hm : MemRw m) :
    ReadsRespects aag l (fun _ : State DetExt => True) (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  obtain ⟨F, cF, eF⟩ := hm
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
  obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
  have e1 : ms = { s.machineState with underlyingMemory := F s.machineState.underlyingMemory } := eF _ _ hz
  have e2 : ms' = { t.machineState with underlyingMemory := F t.machineState.underlyingMemory } := eF _ _ hz'
  refine ⟨rfl, ?_⟩
  rw [hs, hs', e1, e2]
  exact ⟨{ hI with states := fun d hd => StatesEquivFor.memRw (hI.states d hd) cF },
    fun hc => StatesEquivFor.memRw (hA hc) cF⟩

/-- Both runs delete the same set of objects: every equivalence is kept, whatever the set. -/
theorem detype_same {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (D : Set ObjRef) : StatesEquivFor P Q R S (detype D s) (detype D t) :=
  { h with
    kheap := fun x hx => by
      show (if x ∈ D then none else s.kheap x) = (if x ∈ D then none else t.kheap x)
      by_cases e : x ∈ D
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]; exact h.kheap x hx
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q ∈ D
      · have hn : ∀ σ : State DetExt, asidPoolOf (detype D σ) q = none := fun σ => by simp [asidPoolOf, detype, e]
        rw [hn, hn]
        exact ⟨Iff.rfl, fun _ _ hx _ => by cases hx⟩
      · have hn : ∀ σ : State DetExt, asidPoolOf (detype D σ) q = asidPoolOf σ q := fun σ => by simp [asidPoolOf, detype, e]
        rw [hn, hn]; exact ⟨h3, h4⟩
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      by_cases e : x ∈ D
      · have hn : ∀ σ : State DetExt, vcpuAt (detype D σ) x = none := fun σ => by simp [vcpuAt, detype, e]
        unfold hwVcpuOf
        rw [hn, hn]
        rfl
      · have hn : ∀ σ : State DetExt, hwVcpuOf (detype D σ) x = hwVcpuOf σ x := fun σ => by simp [hwVcpuOf, vcpuAt, detype, e]
        rw [hn, hn]; exact c
    fpu := h.fpu }

/-- **`deleteObjects`** (l4v `delete_objects_reads_respects`): no premise on the region. -/
theorem deleteObjects_rr (aag : PASA L) (l : L) (ptr : Word) (bits : Nat) :
    ReadsRespects aag l (fun _ : State DetExt => True) (deleteObjects ptr bits : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  unfold deleteObjects at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, a, b⟩ := doMachineOp_memRw_rr aag l (freeMemory_memRw ptr bits) s t hI hA trivial trivial y1 hy1 z1 hz1
  have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y1.2) := h1
  have f : y = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} z1.2) := g1
  refine ⟨by rw [e, f], ?_⟩
  rw [e, f]
  exact ⟨{ a with states := fun d hd => detype_same (a.states d hd) _ }, fun hc => detype_same (b hc) _⟩
