/-
P4 (DESIGN.md §9), S4f (`hCR`), AArch64: **the end of a run keeps what the budget check reads** (`BudP`).

`hCR` of `AcVcpuBudget.fl4HandleVcpuRunExit_ok` read `PasRefined s3 → … → BudP s5`, which cannot hold: `BudP` has heap facts
(`TmoCur`: the valid timeout handler and the aligned receivers waiting at it) that `PasRefined` does not give. The statement
that holds is *preservation*: `BudP s3`, and the current thread not blocked on a queue (`FreeSt`), imply `BudP s5`.

* `EK ct σ σ'`: the step keeps the current thread, the endpoints, every TCB other than `ct`, and `ct`'s timeout handler.
* `BudP.ofEK`: `BudP` is kept by an `EK` step that keeps `PasRefined` from a state whose current thread is `FreeSt`.
No premises.
-/
import Fl4ProofsA64.P4.AcVcpuBudget
import Fl4ProofsA64.P4.AcVcpuFlush

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

structure EK (ct : ObjRef) (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  ep : ∀ p y, σ'.kheap p = some (.endpoint y) ↔ σ.kheap p = some (.endpoint y)
  tcb : ∀ q, q ≠ ct → ∀ t, σ.kheap q = some (.tcb t) → σ'.kheap q = some (.tcb t)
  self : ∀ t, σ.kheap ct = some (.tcb t) → ∃ t', σ'.kheap ct = some (.tcb t') ∧ t'.tcbTimeoutHandler = t.tcbTimeoutHandler

theorem EK.refl (ct : ObjRef) (σ : State Unit) : EK ct σ σ where
  cur := rfl
  ep _ _ := Iff.rfl
  tcb _ _ _ h := h
  self t h := ⟨t, h, rfl⟩

theorem EK.trans {ct : ObjRef} {σ σ' σ'' : State Unit} (h1 : EK ct σ σ') (h2 : EK ct σ' σ'') : EK ct σ σ'' where
  cur := h2.cur.trans h1.cur
  ep p y := (h2.ep p y).trans (h1.ep p y)
  tcb q hq t h := h2.tcb q hq t (h1.tcb q hq t h)
  self t h := by
    obtain ⟨t1, h1', e1⟩ := h1.self t h
    obtain ⟨t2, h2', e2⟩ := h2.self t1 h1'
    exact ⟨t2, h2', e2.trans e1⟩

/-- No object changes, the current thread is kept. -/
theorem EK.of_ck {ct : ObjRef} {σ σ' : State Unit} (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap = σ.kheap) :
    EK ct σ σ' where
  cur := hc
  ep p y := by rw [hk]
  tcb q _ t h := by rw [hk]; exact h
  self t h := ⟨t, by rw [hk]; exact h, rfl⟩

/-- A write of `ct`'s own TCB that keeps its timeout handler. -/
theorem EK.of_ctSet {ct : ObjRef} {σ σ' : State Unit} {tc tc' : Tcb} (hc : σ'.curThread = σ.curThread)
    (hk : σ.kheap ct = some (.tcb tc)) (e : σ'.kheap = Function.update σ.kheap ct (some (.tcb tc')))
    (hh : tc'.tcbTimeoutHandler = tc.tcbTimeoutHandler) : EK ct σ σ' where
  cur := hc
  ep p y := by
    by_cases hp : p = ct
    · subst hp; rw [e, Function.update_self, hk]; simp
    · rw [e, Function.update_of_ne hp]
  tcb q hq t h := by rw [e, Function.update_of_ne hq]; exact h
  self t h := by
    rw [hk] at h
    cases Option.some.inj h
    exact ⟨tc', by rw [e, Function.update_self], hh⟩

/-- Only VCPU objects change (`OnlyVcpus`), TCBs and endpoints stay what they are (`ObjKeep`). -/
theorem EK.of_vcpus {ct : ObjRef} {σ σ' : State Unit} (hc : σ'.curThread = σ.curThread) (hO : OnlyVcpus σ σ')
    (hK : ObjKeep σ σ') : EK ct σ σ' where
  cur := hc
  ep := hK.ep
  tcb q _ t h := by
    obtain ⟨x', hx', -⟩ := hK.tcb q t h
    rcases hO q with e | ⟨v, e⟩
    · rw [e]; exact h
    · rw [hx'] at e; cases e
  self t h := by
    obtain ⟨x', hx', -⟩ := hK.tcb ct t h
    refine ⟨x', hx', ?_⟩
    rcases hO ct with e | ⟨v, e⟩
    · rw [hx', h] at e; cases Option.some.inj e; rfl
    · rw [hx'] at e; cases e

/-- **`BudP` survives an `EK` step** from a state whose current thread is not blocked on a queue. -/
theorem BudP.ofEK {σ σ' : State Unit} (h : BudP aag σ) (E : EK σ.curThread σ σ') (hp : PasRefined aag σ')
    (hf : ∀ tc, σ.kheap σ.curThread = some (.tcb tc) → FreeSt tc.tcbState) : BudP aag σ' := by
  obtain ⟨-, ho, ⟨tc0, hk0⟩, hT⟩ := h
  obtain ⟨t', h', hh'⟩ := E.self tc0 hk0
  refine ⟨hp, by rw [E.cur]; exact ho, ⟨t', by rw [E.cur]; exact h'⟩, ?_⟩
  intro tc htc
  rw [E.cur] at htc
  have et : tc = t' := KernelObject.tcb.inj (Option.some.inj (htc.symm.trans h'))
  subst et
  obtain ⟨hv, hw⟩ := hT tc0 hk0
  refine ⟨by rw [hh']; exact hv, fun ref badge rights hh dest q hep => ?_⟩
  rw [hh'] at hh
  obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := hw ref badge rights hh dest q ((E.ep ref _).1 hep)
  have hne : dest ≠ σ.curThread := by
    rintro rfl
    rw [hk0] at hd
    cases Option.some.inj hd
    exact (hf tc0 hk0).2.1 ref reply pl hst
  exact ⟨reply, td, pl, E.tcb dest hne td hd, hst, hal, hnw⟩

end

end Fl4ProofsA64.P4
