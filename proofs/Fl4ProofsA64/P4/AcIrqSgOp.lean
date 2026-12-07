/-
P4 (DESIGN.md §9), S1/S2f, AArch64: **`SgKeep`, the relation the IPC steps of the budget-exhausted branch keep `SigInv` by.**
Between `σ` and `σ'`: every notification object is the same (`ntfn`), every `capsOfState` is the same (`caps`), the IRQ
nodes are the same, a TCB keeps its bound notification (`tcbB`, `tcbF`) and keeps its state except at
the two threads `a` (the current thread) and `b` (the receiver the fault is delivered to). Those two are the threads
the fault IPC may move; at the start neither is blocked on a notification (`SgFree`), so neither is queued on one.
`SgOp a b m`: every outcome of `m` is an `SgKeep a b` step (closed under `bind`, `when`, `ite`, the frame steps).
No [J]/[P]/[W]/[S] premises.
-/
import Fl4ProofsA64.P4.AcIrqTop
import Fl4ProofsA64.P4.AcIpcTmoKeep

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef} {σ σ' σ'' : State Z}

/-- A TCB keeps its bound notification. -/
def SgSame (x x' : Tcb) : Prop := x'.tcbBoundNotification = x.tcbBoundNotification

/-- The step of the fault IPC from the current thread `a` to the receiver `b`. -/
structure SgKeep (a b : ObjRef) (σ σ' : State Z) : Prop where
  ntfn : ∀ p y, σ'.kheap p = some (.notification y) ↔ σ.kheap p = some (.notification y)
  caps : capsOfState σ' = capsOfState σ
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  tcbF : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧ SgSame x x' ∧
    (t ≠ a → t ≠ b → x'.tcbState = x.tcbState)
  tcbB : ∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧
    x'.tcbBoundNotification = x.tcbBoundNotification

theorem SgKeep.refl (a b : ObjRef) (σ : State Z) : SgKeep a b σ σ :=
  ⟨fun _ _ => Iff.rfl, rfl, rfl, fun _ x h => ⟨x, h, rfl, fun _ _ => rfl⟩, fun _ x h => ⟨x, h, rfl⟩⟩

theorem SgKeep.trans {a b : ObjRef} (h1 : SgKeep a b σ σ') (h2 : SgKeep a b σ' σ'') : SgKeep a b σ σ'' where
  ntfn p y := (h2.ntfn p y).trans (h1.ntfn p y)
  caps := h2.caps.trans h1.caps
  irqNode := h2.irqNode.trans h1.irqNode
  tcbF t x hx := by
    obtain ⟨x1, k1, b1, s1⟩ := h1.tcbF t x hx
    obtain ⟨x2, k2, b2, s2⟩ := h2.tcbF t x1 k1
    exact ⟨x2, k2, b2.trans b1, fun ha hb => (s2 ha hb).trans (s1 ha hb)⟩
  tcbB t x hx := by
    obtain ⟨x1, k1, b1⟩ := h2.tcbB t x hx
    obtain ⟨x0, k0, b0⟩ := h1.tcbB t x1 k1
    exact ⟨x0, k0, b1.trans b0⟩

/-- Neither thread is blocked on a notification (so neither is queued on one). -/
def SgFree (a b : ObjRef) (σ : State Z) : Prop :=
  ∀ t tc n, (t = a ∨ t = b) → σ.kheap t = some (.tcb tc) → tc.tcbState ≠ .blockedOnNotification n

/-- **`SigInv` and the IRQ node facts cross an `SgKeep` step** (`PasRefined` is the caller's). -/
theorem SigInv.of_sgKeep {a b : ObjRef} (hI : SigInv aag S σ) (hf : SgFree a b σ) (k : SgKeep a b σ σ')
    (hp : PasRefined aag σ') : SigInv aag S σ' where
  pas := hp
  qb n x q hn hk ho t ht := by
    obtain ⟨tc, htc, hs⟩ := hI.qb n x q hn ((k.ntfn _ _).1 hk) ho t ht
    obtain ⟨tc', htc', -, hst⟩ := k.tcbF t tc htc
    refine ⟨tc', htc', ?_⟩
    by_cases ha : t = a
    · exact absurd hs (hf t tc n (Or.inl ha) htc)
    by_cases hb' : t = b
    · exact absurd hs (hf t tc n (Or.inr hb') htc)
    exact (hst ha hb').trans hs
  bs n hS x t tc' hk hb ht := by
    obtain ⟨tc, h0, e⟩ := k.tcbB t tc' ht
    exact e ▸ hI.bs n hS x t tc ((k.ntfn _ _).1 hk) hb h0
  bnd t tc' n hk hb := by
    obtain ⟨tc, h0, e⟩ := k.tcbB t tc' hk
    exact hI.bnd t tc n h0 (e ▸ hb)

theorem NodesIn.of_sgKeep {a b : ObjRef} (h : NodesIn S σ) (k : SgKeep a b σ σ') : NodesIn S σ' := by
  intro irq hi
  have := h irq hi
  unfold IrqNtfnIn at this ⊢
  rw [k.caps, k.irqNode]
  exact this

/-- Every outcome of `m` is an `SgKeep a b` step. -/
def SgOp (a b : ObjRef) {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, SgKeep a b σ x.2

variable {α β : Type} {a b : ObjRef}

theorem SgOp.pure (x : α) : SgOp a b (Pure.pure x : SMonad Z α) := fun σ y hy => by
  rw [(Prod.mk.inj (pure_mem hy)).2]
  exact SgKeep.refl _ _ _

theorem SgOp.bind {m : SMonad Z α} {f : α → SMonad Z β} (hm : SgOp a b m) (hf : ∀ x, SgOp a b (f x)) :
    SgOp a b (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (hm σ y hy).trans (hf y.1 y.2 x hx')

theorem SgOp.of_ro {m : SMonad Z α} [h : IsRO m] : SgOp a b m := fun σ x hx => by
  rw [h.ro σ x hx]
  exact SgKeep.refl _ _ _

theorem SgKeep.of_frameC (f : FrameC σ σ') : SgKeep a b σ σ' where
  ntfn p y := by
    constructor
    · intro h
      rcases f.kheap p with e | ⟨sc, n, sc', a1, b1, c1⟩
      · rwa [e] at h
      · rw [b1] at h; cases h
    · intro h; exact f.keep_obj h (fun _ _ e => by cases e)
  caps := by
    funext ptr
    unfold capsOfState
    rcases f.kheap ptr.1 with e | ⟨sc, n, sc', a1, b1, c1⟩
    · rw [e]
    · rw [a1, b1]; rfl
  irqNode := f.irqNode
  tcbF t x hx := ⟨x, f.keep_obj hx (fun _ _ e => by cases e), rfl, fun _ _ => rfl⟩
  tcbB t x' hx := by
    rcases f.kheap t with e | ⟨sc, n, sc', a1, b1, c1⟩
    · exact ⟨x', by rwa [e] at hx, rfl⟩
    · rw [b1] at hx; cases hx

theorem SgOp.of_fc {m : SMonad Z α} [h : IsFC m] : SgOp a b m := fun σ x hx => SgKeep.of_frameC (h.fc σ x hx)

theorem SgOp.when {c : Prop} {d : Decidable c} {m : SMonad Z Unit} (h : SgOp a b m) :
    SgOp a b (@NonDet.when _ c d m) := fun σ x hx => by
  rcases when_memS hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · exact h σ x hx
  · rw [(Prod.mk.inj hx).2]
    exact SgKeep.refl _ _ _

theorem SgOp.ite {c : Prop} {d : Decidable c} {m1 m2 : SMonad Z α} (h1 : SgOp a b m1) (h2 : SgOp a b m2) :
    SgOp a b (@ite _ c d m1 m2) := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

end

end Fl4ProofsA64.P4
