/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **`SIKXA` algebra** for composing a Reply with the nested timeout send.

* `TcbIpcNA.trans`, `TcbIpcNA.mono`, `ScIpcA.mono`, `ObjIpcA.mono`, **`SIKXA.mono`** (the mover sets `M`, `N` and the
  donation flag widened), **`SIKXA.transX`** (two `SIKXA` steps), **`SIKXA.narrowN`** (a pending-queue set `N` whose
  members end neither queued nor switch targets is dropped), **`SIKXA.updFault`** (a TCB's fault rewritten),
  `SIKXA.ofClr` (`SIKA` from `σ` or from `σ` with a fault cleared).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntrySendKeepA
import Fl4ProofsA64.P3.Stage3ReplyFaultGlueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4SpecA64

noncomputable section

section
variable {i : ObjRef} {M N M' N' : ObjRef → Prop} {don don' : Bool}

theorem TcbIpcNA.trans {p : ObjRef} {x y z : Tcb} (h : TcbIpcNA i M don p x y) (h' : TcbIpcNA i M don p y z) :
    TcbIpcNA i M don p x z := by
  refine ⟨h'.frame.trans h.frame, h'.buf.trans h.buf, h'.mcp.trans h.mcp, h'.yt.trans h.yt, h'.caps.trans h.caps,
    ?_, ?_, h'.vcpu.trans h.vcpu⟩
  · rcases h'.st with e | e
    · rw [e]; exact h.st
    · exact Or.inr e
  · rcases h'.sc with e | e
    · rw [e]; exact h.sc
    · exact Or.inr e

theorem TcbIpcNA.mono {p : ObjRef} {x y : Tcb} (h : TcbIpcNA i M don p x y) (hM : ∀ q, M q → M' q)
    (hd : don = true → don' = true) : TcbIpcNA i M' don' p x y :=
  ⟨h.frame, h.buf, h.mcp, h.yt, h.caps, h.st.imp id fun e => ⟨hM _ e.1, e.2⟩,
    h.sc.imp id fun e => ⟨hd e.1, e.2⟩, h.vcpu⟩

theorem TcbIpcA.mono {p : ObjRef} {x y : Tcb} (h : TcbIpcA i M don p x y) (hM : ∀ q, M q → M' q)
    (hd : don = true → don' = true) : TcbIpcA i M' don' p x y :=
  ⟨h.fault, h.frame, h.buf, h.mcp, h.yt, h.caps, h.st.imp id fun e => ⟨hM _ e.1, e.2⟩,
    h.sc.imp id fun e => ⟨hd e.1, e.2⟩, h.vcpu⟩

theorem ScIpcA.mono {p : ObjRef} {x y : SchedContext} (h : ScIpcA i don p x y) (hd : don = true → don' = true) :
    ScIpcA i don' p x y :=
  ⟨h.yf, h.rm, h.ne, h.idle, h.th.imp id fun e => ⟨hd e.1, e.2⟩, fun e => h.reps (by
    cases don
    · rfl
    · rw [hd rfl] at e; cases e)⟩

theorem ObjIpcA.mono {p : ObjRef} {a b : Option KernelObject} (h : ObjIpcA i M don p a b) (hM : ∀ q, M q → M' q)
    (hd : don = true → don' = true) : ObjIpcA i M' don' p a b := by
  cases h with
  | same => exact .same _
  | tcb x y h => exact .tcb _ _ (h.mono hM hd)
  | sc x y k h => exact .sc _ _ _ (h.mono hd)
  | ep a b h => exact .ep _ _ fun u hu n => h u hu fun m => n (hM u m)
  | reply a b h => exact .reply _ _ fun e => h (by
      cases don
      · rfl
      · rw [hd rfl] at e; cases e)

theorem SIKXA.mono {σ σ' : State Unit} (h : SIKXA i M N don σ σ') (hM : ∀ q, M q → M' q) (hN : ∀ q, N q → N' q)
    (hd : don = true → don' = true) : SIKXA i M' N' don' σ σ' := by
  refine ⟨h.frame, fun p => ?_, fun d p y hy => ?_, h.rls, ?_, h.rdy⟩
  · rcases h.obj p with o | ⟨x, y, e1, e2, g⟩
    · exact Or.inl (o.mono hM hd)
    · exact Or.inr ⟨x, y, e1, e2, g.mono hM hd⟩
  · rcases h.rq d p y hy with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl (hN _ a))
    · exact Or.inr (Or.inr a)
  · rcases h.act with a | a | ⟨y, ny, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨y, hN _ ny, a⟩)

/-- Two `SIKXA` steps. -/
theorem SIKXA.transX {σ1 σ2 σ3 : State Unit} (h1 : SIKXA i M N don σ1 σ2) (h2 : SIKXA i M N don σ2 σ3) :
    SIKXA i M N don σ1 σ3 := by
  refine ⟨?_, fun p => ?_, fun d p y hy => ?_, fun y hy => h1.rls y (h2.rls y hy), ?_, fun g => h2.rdy (h1.rdy g)⟩
  · have a := h1.frame
    have b := h2.frame
    rw [a] at b
    exact b
  · rcases h2.obj p with o | ⟨y, z, e2, e3, g2⟩
    · rcases h1.obj p with o1 | ⟨x, y, e1, e2, g⟩
      · exact Or.inl (o1.trans o)
      · rw [e2] at o
        generalize eb : σ3.kheap p = b at o
        cases o with
        | same => exact Or.inr ⟨x, y, e1, rfl, g⟩
        | tcb _ z h' => exact Or.inr ⟨x, z, e1, rfl, g.trans h'.toN⟩
    · obtain ⟨x, e1, g1⟩ := h1.tcbB e2
      exact Or.inr ⟨x, z, e1, e3, g1.trans g2⟩
  · rcases h2.rq d p y hy with h | h | h
    · exact h1.rq d p y h
    · exact Or.inr (Or.inl h)
    · rcases h1.act with e | e | ⟨z, hz, e⟩
      · exact Or.inr (Or.inr (e ▸ h))
      · rw [e] at h; cases h
      · rw [e] at h; cases h; exact Or.inr (Or.inl hz)
  · rcases h2.act with e | e | e
    · rw [e]; exact h1.act
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

/-- Dropping `N` when no member of it ends queued or a switch target. -/
theorem SIKXA.narrowN {σ σ' : State Unit} (h : SIKXA i M N don σ σ')
    (hq : ∀ y, N y → ∀ d p, y ∉ σ'.readyQueues d p) (hs : ∀ y, N y → σ'.schedulerAction ≠ .switchThread y) :
    SIKXA i M N' don σ σ' := by
  refine ⟨h.frame, h.obj, fun d p y hy => ?_, h.rls, ?_, h.rdy⟩
  · rcases h.rq d p y hy with a | a | a
    · exact Or.inl a
    · exact absurd hy (hq y a d p)
    · exact Or.inr (Or.inr a)
  · rcases h.act with a | a | ⟨y, ny, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact absurd a (hs y ny)

/-- A TCB's fault rewritten. -/
theorem SIKXA.updFault {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (f : Option Fault) :
    SIKXA i M N don σ (updK σ t (.tcb { x with tcbFault := f })) := by
  have rdy : IdleRdyA σ → IdleRdyA (updK σ t (.tcb { x with tcbFault := f })) := fun g z k hz => by
    have e1 : idleScPtr ≠ t := fun e => by
      rw [← e] at hz; simp [updK] at hz
    exact g z k (by simpa [updK, e1] using hz)
  refine ⟨rfl, fun p => ?_, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl, rdy⟩
  by_cases e1 : p = t
  · subst e1
    exact Or.inr ⟨x, { x with tcbFault := f }, hk, by simp [updK], rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
      Or.inl rfl, rfl⟩
  · refine Or.inl ?_
    have e : (updK σ t (.tcb { x with tcbFault := f })).kheap p = σ.kheap p := by simp [updK, e1]
    rw [e]
    exact .same _

/-- `SIKA` from `σ` or from `σ` with `t`'s fault cleared, as `SIKXA` from `σ`. -/
theorem SIKXA.ofClr {σ σ0 σ' : State Unit} {t : ObjRef} (h : SIKA i M N don σ0 σ')
    (hc : σ0 = σ ∨ ∃ y, σ.kheap t = some (.tcb y) ∧ σ0 = faultClrA σ t y) : SIKXA i M N don σ σ' := by
  rcases hc with e | ⟨y, hy, e⟩
  · subst e; exact h.toX
  · subst e; exact h.clrX hy

end

end

end Fl4ProofsA64.P3.Sched
