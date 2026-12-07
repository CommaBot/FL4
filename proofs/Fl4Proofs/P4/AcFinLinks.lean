/-
P4 (DESIGN.md §9), S2f, x86: **the SC ↔ notification link `Links`**, the part of the finalisation loop invariant
that the final notification and SC arms read (`P4/AcFinBlk` `BRL`): an SC's notification names the SC back, and a
cap-named notification's SC (when it is an SC object) names the notification back. `FinK'' := FinK' ∧ Links`.
`Links.ofEntry` derives both from `JStage3EntryA` (`ScExtra0.nsc` for the second), 0 premises. `Links.of_BRL`: every
`BRL` step keeps it; the unbind steps that move both sides are proved in pairs (`P4/AcFinNtfnSc`).
-/
import Fl4Proofs.P4.AcFinBlkFin
import Fl4Proofs.P4.AcInvBridgeXQ

namespace Fl4Proofs.P4

open Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Spec
open Classical

noncomputable section

/-- **The yield fields kept**: every context's `scYieldFrom` and every thread's `tcbYieldTo` are kept, no such object
appears or vanishes (the yield part of `BRL`, `LK`). -/
structure YK (σ σ' : State Unit) : Prop where
  scY : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scYieldFrom = y.scYieldFrom
  scYF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scYieldFrom = y.scYieldFrom
  tcY : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbYieldTo = x.tcbYieldTo
  tcYF : ∀ p x, σ.kheap p = some (.tcb x) → ∃ x', σ'.kheap p = some (.tcb x') ∧ x'.tcbYieldTo = x.tcbYieldTo

theorem YK.trans {σ σ' σ'' : State Unit} (a : YK σ σ') (b : YK σ' σ'') : YK σ σ'' where
  scY p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := b.scY p y k h
    obtain ⟨y0, k0, h0, e0⟩ := a.scY p y1 k1 h1
    exact ⟨y0, k0, h0, e1.trans e0⟩
  scYF p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := a.scYF p y k h
    obtain ⟨y2, k2, h2, e2⟩ := b.scYF p y1 k1 h1
    exact ⟨y2, k2, h2, e2.trans e1⟩
  tcY p x h := by
    obtain ⟨x1, h1, e1⟩ := b.tcY p x h
    obtain ⟨x0, h0, e0⟩ := a.tcY p x1 h1
    exact ⟨x0, h0, e1.trans e0⟩
  tcYF p x h := by
    obtain ⟨x1, h1, e1⟩ := a.tcYF p x h
    obtain ⟨x2, h2, e2⟩ := b.tcYF p x1 h1
    exact ⟨x2, h2, e2.trans e1⟩

theorem YK.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : YK σ σ' where
  scY p y k h := ⟨y, k, by rw [← e]; exact h, rfl⟩
  scYF p y k h := ⟨y, k, by rw [e]; exact h, rfl⟩
  tcY p x h := ⟨x, by rw [← e]; exact h, rfl⟩
  tcYF p x h := ⟨x, by rw [e]; exact h, rfl⟩

/-- A write of one object that keeps the yield fields. -/
theorem YK.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (htY : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (htYF : ∀ x, old = .tcb x → ∃ x', new = .tcb x' ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (hscY : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scYieldFrom = y.scYieldFrom)
    (hscYF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scYieldFrom = y.scYieldFrom) :
    YK σ (updHeap σ p new) where
  scY q y' k' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨y, k, ho, es⟩ := hscY y' k' (Option.some.inj h)
      exact ⟨y, k, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨y', k', h, rfl⟩
  scYF q y k h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', k', hn', es⟩ := hscYF y k (Option.some.inj h)
      exact ⟨y', k', by rw [upd_eq, hn'], es⟩
    · exact ⟨y, k, by rw [upd_ne e]; exact h, rfl⟩
  tcY q x' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨x, ho, es⟩ := htY x' (Option.some.inj h)
      exact ⟨x, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨x', h, rfl⟩
  tcYF q x h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨x', hn', es⟩ := htYF x (Option.some.inj h)
      exact ⟨x', by rw [upd_eq, hn'], es⟩
    · exact ⟨x, by rw [upd_ne e]; exact h, rfl⟩

theorem BRL.yk {σ σ' : State Unit} (r : BRL σ σ') : YK σ σ' := ⟨r.scY, r.scYF, r.tcY, r.tcYF⟩

/-- **The yield link**: a context's yielder yields to it, and a thread's yield target names it as its yielder. -/
structure YL (σ : State Unit) : Prop where
  yFwd : ∀ sc y k t, σ.kheap sc = some (.schedContext y k) → y.scYieldFrom = some t →
    ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbYieldTo = some sc
  yBwd : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbYieldTo = some sc →
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scYieldFrom = some t

theorem YL.keep {σ σ' : State Unit} (h : YL σ) (r : YK σ σ') : YL σ' where
  yFwd sc y' k' t h1 h2 := by
    obtain ⟨y, k, h0, e⟩ := r.scY sc y' k' h1
    obtain ⟨x, hx, hs⟩ := h.yFwd sc y k t h0 (e.symm.trans h2)
    obtain ⟨x', hx', e'⟩ := r.tcYF t x hx
    exact ⟨x', hx', e'.trans hs⟩
  yBwd t x' sc h1 h2 := by
    obtain ⟨x, hx, e⟩ := r.tcY t x' h1
    obtain ⟨y, k, hy, hs⟩ := h.yBwd t x sc hx (e.symm.trans h2)
    obtain ⟨y', k', hy', e'⟩ := r.scYF sc y k hy
    exact ⟨y', k', hy', e'.trans hs⟩

/-- **`Links`**. -/
structure Links (σ : State Unit) : Prop where
  /-- An SC's notification (off `idle_sc_ptr`) names the SC back. -/
  scNtfn : ∀ sc y k n, σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some n →
    ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc
  /-- A cap-named notification's SC (an SC object off `idle_sc_ptr`) names the notification back. -/
  ntfnSc : ∀ p, NamedNtfn σ p → ∀ z sc y k, σ.kheap p = some (.notification z) → z.ntfnSc = some sc →
    σ.kheap sc = some (.schedContext y k) → y.scNtfn = some p
  /-- No available cap names `idle_sc_ptr` (`SIdleA.f6`). -/
  noIdleSc : ∀ sc n, Avail σ (.schedContextCap sc n) → sc ≠ idleScPtr
  /-- The yield link (S0 delta 5; `yieldRel` at entry). -/
  yl : YL σ

theorem Links.of_BRL {σ σ' : State Unit} (h : Links σ) (r : BRL σ σ') : Links σ' where
  yl := h.yl.keep r.yk
  scNtfn sc y' k' n h1 hne h2 := by
    obtain ⟨y, k, h0, e⟩ := r.sc sc y' k' h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc y k n h0 hne (e.symm.trans h2)
    obtain ⟨z', hz', e'⟩ := r.ntF n z hz
    exact ⟨z', hz', e'.trans hs⟩
  ntfnSc p nm z' sc y' k' h1 h2 h3 := by
    obtain ⟨b, rr, av⟩ := nm
    have nm0 : NamedNtfn σ p := ⟨b, rr, r.cap _ (Or.inl (Or.inr (Or.inl ⟨p, b, rr, rfl⟩))) av⟩
    obtain ⟨z, hz, e⟩ := r.nt p z' h1
    obtain ⟨y, k, hy, e2⟩ := r.sc sc y' k' h3
    exact e2.trans (h.ntfnSc p nm0 z sc y k hz (e.symm.trans h2) hy)
  noIdleSc sc n av := h.noIdleSc sc n (r.cap _ (Or.inr ⟨sc, n, rfl⟩) av)

/-! **[J-x86-bridge]** The A64 `Links.ofEntry` (with `ntfnScCap_of`, `yFwd_of`, `yBwd_of`) derived the three fields from the entry record
(`JStage3EntryA`); on x86 they come from L2's `AcInvBridgeX*` (`AcInvQcapA.scNtfn`, the yield and `ScExtra0.nsc` facts) once those
exist: until then top-level theorems take `Links σ` as a hypothesis. -/

end

end Fl4Proofs.P4
