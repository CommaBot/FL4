/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, memory writes: `clearMemory` and `freeMemory`** (l4v `clear_memory_reads_respects`,
`free_memory`; port of the AArch64 `ConfMem` and the `Ovw` part of `ConfInvUntypedReset`).

`memUpd s W v` writes the bytes `v a` at the addresses `W` of `underlyingMemory`. `_same`: both runs write the same bytes, every
equivalence is kept. `_unobs`: the runs write different bytes at addresses the equivalence does not observe. `clearMemory_rr` and
`freeMemory_rr`: both runs zero the same addresses (`mapMx (storeWord p 0)` over a list that does not depend on the state).
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P4.AcUtMem

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The state with the bytes `v a` written at the addresses `W`. -/
def memUpd (s : State DetExt) (W : Word → Prop) (v : Word → Word8) : State DetExt :=
  { s with machineState := { s.machineState with
      underlyingMemory := fun a => if W a then v a else s.machineState.underlyingMemory a } }

namespace StatesEquivForX

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop} {s t : State DetExt}

/-- Both runs write the same bytes at the same addresses. -/
theorem memUpd_same (h : StatesEquivForX P Q R S T s t) (W : Word → Prop) (v : Word → Word8) :
    StatesEquivForX P Q R S T (memUpd s W v) (memUpd t W v) :=
  { h with
    machine := ⟨fun a ha => by by_cases hw : W a <;> simp [memUpd, hw, h.machine.1 a ha], h.machine.2⟩ }

/-- The runs write different bytes, at addresses the equivalence does not observe. -/
theorem memUpd_unobs (h : StatesEquivForX P Q R S T s t) {W : Word → Prop} (hW : ∀ a, W a → ¬ P a)
    (v v' : Word → Word8) : StatesEquivForX P Q R S T (memUpd s W v) (memUpd t W v') :=
  { h with
    machine := ⟨fun a ha => by simp [memUpd, show ¬ W a from fun hw => hW a hw ha, h.machine.1 a ha], h.machine.2⟩ }

end StatesEquivForX

theorem ReadsEquivX.memUpd_same {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (W : Word → Prop)
    (v : Word → Word8) : ReadsEquivX aag (memUpd s W v) (memUpd t W v) :=
  { h with states := fun d hd => StatesEquivForX.memUpd_same (h.states d hd) W v }

theorem ReadsEquivX.memUpd_unobs {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {W : Word → Prop}
    (hW : ∀ a, W a → ¬ aag.canRead a) (v v' : Word → Word8) : ReadsEquivX aag (memUpd s W v) (memUpd t W v') :=
  { h with states := fun d hd => StatesEquivForX.memUpd_unobs (h.states d hd) (fun a ha e => hW a ha (by
      show SubjectReads aag.policy aag.subject (aag.objAbs a)
      have e' : aag.objAbs a = d := e
      rw [e']; exact hd)) v v' }

theorem AffectsEquivX.memUpd_same {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t)
    (W : Word → Prop) (v : Word → Word8) : AffectsEquivX aag l (memUpd s W v) (memUpd t W v) :=
  fun hc => StatesEquivForX.memUpd_same (h hc) W v

theorem AffectsEquivX.memUpd_unobs {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t)
    {W : Word → Prop} (hW : ∀ a, W a → ¬ aag.canAffect l a) (v v' : Word → Word8) :
    AffectsEquivX aag l (memUpd s W v) (memUpd t W v') :=
  fun hc => StatesEquivForX.memUpd_unobs (h hc) (fun a ha e => hW a ha ⟨hc, e⟩) v v'

/-- A memory transformer that writes fixed bytes at fixed addresses. -/
def Ovw (F : (Word → Word8) → (Word → Word8)) : Prop :=
  ∃ (W : Word → Prop) (v : Word → Word8), ∀ m a, F m a = if W a then v a else m a

theorem Ovw.foldl {ι : Type} (g : (Word → Word8) → ι → (Word → Word8)) (hg : ∀ i, Ovw (fun m => g m i)) :
    ∀ l : List ι, Ovw (fun m => l.foldl g m)
  | [] => ⟨fun _ => False, fun _ => 0, fun m a => by simp⟩
  | i :: l => by
    obtain ⟨W1, v1, h1⟩ := hg i
    obtain ⟨W2, v2, h2⟩ := Ovw.foldl g hg l
    refine ⟨fun a => W1 a ∨ W2 a, fun a => if W2 a then v2 a else v1 a, fun m a => ?_⟩
    show l.foldl g (g m i) a = _
    have e2 : l.foldl g (g m i) a = if W2 a then v2 a else g m i a := h2 (g m i) a
    have e1 : g m i a = if W1 a then v1 a else m a := h1 m a
    rw [e2, e1]
    by_cases c2 : W2 a <;> by_cases c1 : W1 a <;> simp [c1, c2]

/-- The bytes `storeWord p w` writes. -/
def storeB (p w : Word) (m : Word → Word8) : Word → Word8 :=
  (intUpto 0 7).foldl
    (fun m i => Function.update m (p + BitVec.ofInt 64 i) ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) m

theorem Ovw.storeB (p w : Word) : Ovw (storeB p w) :=
  Ovw.foldl _ (fun i => ⟨fun a => a = p + BitVec.ofInt 64 i, fun _ => (wordRsplit w : List Word8).getD (7 - i.toNat) 0,
    fun m a => by by_cases h : a = p + BitVec.ofInt 64 i <;> simp [Function.update_apply, h]⟩) _

theorem mapMx_storeWord_eq : ∀ (l : List Word) {ms ms' : MachineState} {a : Unit},
    (a, ms') ∈ ((NonDet.mapMx (fun p => storeWord p 0) l : NonDet MachineState Unit) ms).1 →
    ms' = { ms with underlyingMemory := l.foldl (fun m p => storeB p 0 m) ms.underlyingMemory }
  | [], ms, ms', a, h => (Prod.mk.inj (show (a, ms') = ((), ms) from h)).2
  | p :: l, ms, ms', a, h => by
    obtain ⟨⟨u1, ms1⟩, hy1, h1⟩ := nbind_mem (m := storeWord p 0) (f := fun _ => NonDet.mapMx (fun p => storeWord p 0) l) h
    unfold storeWord at hy1
    obtain ⟨y1, hy2, h2⟩ := nbind_mem hy1
    have e1 : y1 = ((), ms) := hy2.2
    subst e1
    have e2 : ms1 = { ms with underlyingMemory := storeB p 0 ms.underlyingMemory } :=
      (Prod.mk.inj (show (u1, ms1) = _ from h2)).2
    rw [mapMx_storeWord_eq l h1, e2]
    rfl

/-- Zeroing the addresses of a list: both runs write the same bytes. -/
theorem zeroList_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (lst : List Word) {x y : Unit × State DetExt}
    (hx : x ∈ ((doMachineOp (NonDet.mapMx (fun p => storeWord p 0) lst : MachineMonad Unit) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (NonDet.mapMx (fun p => storeWord p 0) lst : MachineMonad Unit) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨ms, hs, hz⟩ := xcb_mop_mem hx
  obtain ⟨ms', hs', hz'⟩ := xcb_mop_mem hy
  obtain ⟨W, v, hF⟩ := Ovw.foldl (fun m p => storeB p 0 m) (fun p => Ovw.storeB p 0) lst
  have key : ∀ (σ : State DetExt) (m : MachineState),
      m = { σ.machineState with underlyingMemory := lst.foldl (fun m p => storeB p 0 m) σ.machineState.underlyingMemory } →
      { σ with machineState := m } = memUpd σ W v := fun σ m e => by
    have h' : lst.foldl (fun m p => storeB p 0 m) σ.machineState.underlyingMemory =
        fun a => if W a then v a else σ.machineState.underlyingMemory a := funext (hF σ.machineState.underlyingMemory)
    rw [e, h']
    rfl
  rw [hz, hz', key s ms (mapMx_storeWord_eq _ hs), key t ms' (mapMx_storeWord_eq _ hs')]
  exact ⟨hI.memUpd_same W v, hA.memUpd_same W v⟩

/-- **`clearMemory`** in two runs: the same bytes at the same addresses. -/
theorem clearMemory_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (ptr : Word) (n : Nat) {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (clearMemory ptr n) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (clearMemory ptr n) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  zeroList_rr hI hA _ hx hy

/-- **`freeMemory`** in two runs: the same bytes at the same addresses. -/
theorem freeMemory_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (ptr : Word) (n : Nat) {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (freeMemory ptr n) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (freeMemory ptr n) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 :=
  zeroList_rr hI hA _ hx hy

end

end Fl4Proofs.P4
