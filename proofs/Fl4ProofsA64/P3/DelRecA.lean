/-
P3 (AArch64, delete hooks W0; Architect freeze E1/E2/E7, 2026-12-03 04:50Z): **the record the deletion loop carries**.

`P3/CnodeDelWA`'s `DelJWA` pins the ready / release queue ghosts and the hardware root (`JAtZAX` at `Z` but for `G`),
which the finalisers change. So the delete hooks are stated at:

* **`DelXA`** (E2; Option T, Architect 08:39Z): the per-step record `JStage3TA` (`P3/Stage3TA`: `JStage3A` without A64
  P1's `SysL`, which the deletion's twin top restores from P1's whole-function deletion tops) at the loop's MDB ghost `G`, with the queue ghosts `Q` / `R`, the
  hardware root `hw`, the active SCs `Ac`, the IPC buffers `Bf`, the reply `stack` and the view `m` existential, and
  `ParentAdjA` (revoke's [J]);
* **`DelJWQA`** (E1): `DelXA` at the entry state's kernel-state base and CPU;
* **`DelRdA`** (E2): what a final cap of a removable remainder leaves behind, for `DeadExtA` at the slot's emptying: a
  Reply is in no SC's reply stack and names no TCB; an AsidPool is in no ASID-table entry. `Rv` is S4's VCPU part;
* **`DelRzA`** (E2): the TCB of a Thread cap (about to become a zombie) has no VCPU.

`IpcHeapCovA` and `ZombieTcbNoVcpuA` are the record's D1 clauses (`P3/Stage3FieldsA`); `DelXA` still states the
latter as a conjunct, and A64 P1's `BufHold` (G3; at loop entry part of P1's `BufInv`), and P1's `CtOff` (at loop entry `SysL.ct`).

**[P] `DelArchA`** (E7): the arch facts the finalisers need beyond `ArchKeepsA` (TLB and cache maintenance) and
`ArchSwFA.execThread` (the store side of `set_vm_root`); and the IRQ cleanup's `mask_irq` / `irq_free` keeps; (record edit #6) the clock across `vcpu_flush` /
`vcpu_flush_state`.

No existing statement changed (the two clause definitions moved to `P3/Stage3FieldsA`, unchanged).
-/
import Fl4ProofsA64.P3.DelHookKindA
import Fl4ProofsA64.P3.CnodeDelWA
import Fl4ProofsA64.P3.CnodeRevokeA
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.VsMapJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

/-- **[P] The arch facts of the finalisers beyond `ArchKeepsA`** (module docstring): `fpu_release` keeps the arch
relation, and `set_vm_root` leaves it at some hardware root. -/
structure DelArchA {S A : Type} (st : machine.Store S) (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Clock : A → Fl4SpecA64.MachineState → Prop) : Prop where
  fpuRelease : ∀ a h (t : U64), AR a h → ar.fpu_release a t ⦃ a' => AR a' h ⦄
  vmRoot : ∀ s a h (t : U64), AR a h → vspace.set_vm_root st ar s a t ⦃ r => ∃ h', AR r.2 h' ⦄
  /-- (§36/§39) The clock relation of the preemption point (`DelPpTimeA`) is kept by the TLB / cache maintenance
  steps (`ArchKeepsA`'s), -/
  clockK : ∀ ms, ArchKeepsA ar (fun a _ => Clock a ms)
  /-- by `fpu_release`, -/
  clockFpu : ∀ a ms (t : U64), Clock a ms → ar.fpu_release a t ⦃ a' => Clock a' ms ⦄
  /-- by `set_vm_root`, -/
  clockVm : ∀ s a ms (t : U64), Clock a ms → vspace.set_vm_root st ar s a t ⦃ r => Clock r.2 ms ⦄
  /-- and reads only the machine's time fields (`MachPlatCA.frame`'s shape). -/
  clockFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
    Clock a ms'
  /-- [P] (Architect, 2026-12-04) The IRQ cleanup's `mask_irq` and `irq_free` keep the arch relation -/
  arIrqMask : ∀ a h (i : U64) (b : Bool), AR a h → ar.mask_irq a i b ⦃ a' => AR a' h ⦄
  arIrqFree : ∀ a h (i : U64), AR a h → ar.irq_free a i ⦃ a' => AR a' h ⦄
  /-- [P] and the clock relation. -/
  clockIrqMask : ∀ a ms (i : U64) (b : Bool), Clock a ms → ar.mask_irq a i b ⦃ a' => Clock a' ms ⦄
  clockIrqFree : ∀ a ms (i : U64), Clock a ms → ar.irq_free a i ⦃ a' => Clock a' ms ⦄
  /-- [P] (Architect, 2026-12-04) The VCPU flush operations keep the clock relation. -/
  clockVcpuFlush : ∀ a ms (vc : U64), Clock a ms → ar.vcpu_flush a vc ⦃ a' => Clock a' ms ⦄
  clockVcpuFlushState : ∀ a ms (vc om : U64), Clock a ms → ar.vcpu_flush_state a vc om ⦃ a' => Clock a' ms ⦄

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- `BufHold` across a step that keeps every slot's cap. -/
theorem bufHold_sameA {H : Heap} {OS : Set U64} {s r : S} (h : Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS s)
    (k : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.capA st r y = Fl4ProofsA64.P1.W7.R.ST.capA st s y) :
    Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS r := fun y hy hb => by rw [k y hy]; exact h y hy hb

/-- **The record's slot-cap fields across the loop** (record edit #5, `fhOK` and `ptCapIn`): every TCB's fault-handler
slot holds `Null` or an endpoint cap, and every mapped page-table cap names a page table of the ghost. `fhSlot` is
static. -/
structure DelCapFxA (Z : XSetsA) (H : Heap) (s : S) : Prop where
  fhSlot : ∀ t ∈ Z.T, IsSlotA Z.th (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)
  tmoSlot : ∀ t ∈ Z.T, IsSlotA Z.th (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)
  fhOK : ∀ t ∈ Z.T, NullOrEp H (Fl4ProofsA64.P1.W7.R.ST.capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))
  /-- (VfhA) both handler slots hold `Null` or a valid fault-handler endpoint cap. -/
  vfh : VfhA st Z.T s
  ptCapIn : PtCapInA Z (L.mem s)

/-- A slot whose cap is neither `Null` nor an endpoint is no fault-handler slot. -/
theorem DelCapFxA.ne_fhA {Z : XSetsA} {H : Heap} {s : S} (h : DelCapFxA st Z H s) {y : U64}
    (c : ¬ NullOrEp H (Fl4ProofsA64.P1.W7.R.ST.capA st s y)) :
    ∀ t ∈ Z.T, y ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER :=
  fun t ht e => c (e ▸ h.fhOK t ht)

/-- **A slot whose cap is no `Null` / endpoint cap is no handler slot** (fault-handler or timeout-handler; `VfhA`). -/
theorem DelCapFxA.ne_hA {Z : XSetsA} {H : Heap} {s : S} (h : DelCapFxA st Z H s) {y : U64}
    (c : ¬ VfhC (Fl4ProofsA64.P1.W7.R.ST.capA st s y)) :
    ∀ t ∈ Z.T, y ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧ y ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
  h.vfh.ne_slot c

/-- The base of an object of `th` is no TCB's fault-handler slot. -/
theorem base_ne_fhA {th : TypedHeapA} {kb p t : U64} {k : ObjKindA} (P : PlaceA th kb) (ht : th t = some .tcb)
    (hp : th p = some k) : p ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER := by
  intro e
  have hf := P.fit t _ ht
  have hsz : ObjKindA.tcb.size = 4096 := by first | rfl | decide | simp [ObjKindA.size]
  rw [hsz] at hf
  have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have hv : (slotIdx t layout.tcb.SLOT_FAULT_HANDLER).val = t.val + 96 := by
    rw [slotIdx_valm t _ (by rw [e3]; omega), e3]
    exact Nat.mod_eq_of_lt (by omega)
  have hpv : p.val = t.val + 96 := by rw [e]; exact hv
  have ne : p ≠ t := fun q => by rw [q] at hpv; omega
  rcases P.apart p t _ _ hp ht ne with a | a
  · omega
  · rw [hsz] at a; omega

/-- The base of an object of `th` is no TCB's timeout-handler slot. -/
theorem base_ne_tmoA {th : TypedHeapA} {kb p t : U64} {k : ObjKindA} (P : PlaceA th kb) (ht : th t = some .tcb)
    (hp : th p = some k) : p ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER := by
  intro e
  have hf := P.fit t _ ht
  have hsz : ObjKindA.tcb.size = 4096 := by first | rfl | decide | simp [ObjKindA.size]
  rw [hsz] at hf
  have e3 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have hv : (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER).val = t.val + 128 := by
    rw [slotIdx_valm t _ (by rw [e3]; omega), e3]
    exact Nat.mod_eq_of_lt (by omega)
  have hpv : p.val = t.val + 128 := by rw [e]; exact hv
  have ne : p ≠ t := fun q => by rw [q] at hpv; omega
  rcases P.apart p t _ _ hp ht ne with a | a
  · omega
  · rw [hsz] at a; omega

theorem base_ne_hA {th : TypedHeapA} {kb p t : U64} {k : ObjKindA} (P : PlaceA th kb) (ht : th t = some .tcb)
    (hp : th p = some k) :
    p ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧ p ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
  ⟨base_ne_fhA P ht hp, base_ne_tmoA P ht hp⟩

/-- `DelCapFxA` across a step in which a typed slot's cap is kept, nulled, or (off the fault-handler slots) replaced by
a cap some typed slot held or by no mapped page-table cap. -/
theorem DelCapFxA.stepA {Z : XSetsA} {H : Heap} {s r : S} (h : DelCapFxA st Z H s)
    (e : ∀ y, IsSlotA Z.th y →
      Fl4ProofsA64.P1.W7.R.ST.capA st r y = Fl4ProofsA64.P1.W7.R.ST.capA st s y ∨
      Fl4ProofsA64.P1.W7.R.ST.capA st r y = .Null ∨
      ((∀ t ∈ Z.T, y ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧ y ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) ∧
        ((∃ z, IsSlotA Z.th z ∧
            Fl4ProofsA64.P1.W7.R.ST.capA st r y = Fl4ProofsA64.P1.W7.R.ST.capA st s z) ∨
          ∀ ptr asid va, Fl4ProofsA64.P1.W7.R.ST.capA st r y ≠ .PageTable ptr true asid va))) :
    DelCapFxA st Z H r where
  fhSlot := h.fhSlot
  tmoSlot := h.tmoSlot
  fhOK := fun t ht => by
    rcases e _ (h.fhSlot t ht) with k | k | ⟨k, -⟩
    · rw [k]; exact h.fhOK t ht
    · rw [k]; exact Or.inl rfl
    · exact absurd rfl (k t ht).1
  vfh := fun t ht => by
    refine ⟨?_, ?_⟩
    · rcases e _ (h.fhSlot t ht) with k | k | ⟨k, -⟩
      · rw [k]; exact (h.vfh t ht).1
      · rw [k]; exact VfhC.null
      · exact absurd rfl (k t ht).1
    · rcases e _ (h.tmoSlot t ht) with k | k | ⟨k, -⟩
      · rw [k]; exact (h.vfh t ht).2
      · rw [k]; exact VfhC.null
      · exact absurd rfl (k t ht).2
  ptCapIn := fun y hy ptr asid va c => by
    rw [capAtA_eq] at c
    rcases e y hy with k | k | ⟨-, ⟨z, hz, k⟩ | k⟩
    · exact h.ptCapIn y hy ptr asid va (by rw [capAtA_eq, ← k]; exact c)
    · rw [k] at c; cases c
    · exact h.ptCapIn z hz ptr asid va (by rw [capAtA_eq, ← k]; exact c)
    · exact absurd c (k ptr asid va)

/-- `DelCapFxA` across a step that keeps every `OS` slot's cap. -/
theorem DelCapFxA.keepA {Z : XSetsA} {H : Heap} {OS : Set U64} {s r : S} (h : DelCapFxA st Z H s)
    (sub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (k : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.capA st r y = Fl4ProofsA64.P1.W7.R.ST.capA st s y) :
    DelCapFxA st Z H r :=
  h.stepA st fun y hy => Or.inl (k y (sub y hy))

/-- **The deletion loop's record** (module docstring). -/
def DelXA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) : DelWA S A :=
    fun s a σ G =>
  (∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64),
    JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7
      s a σ m) ∧
  ParentAdjA st G.chains G.par s ∧ ZombieTcbNoVcpuA st OS s ∧
  Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS s ∧ Fl4ProofsA64.P1.W7.R.ST.CtOff st (L.ksb s) OS s ∧
  DelCapFxA st Z H s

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
