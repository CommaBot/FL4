/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`, part 1), AArch64: **the tail of `fl4CompleteRun` is one net write of the thread's TCB.**

`setRunVcpu ct none`, the register writes through `asUser` (`setRegister` / `getRegister` only touch `userRegs`),
`setMessageInfo` and `setThreadState ct .running` (its `setThreadStateAct` only moves the scheduler action) change the
state to `σ` with `ct`'s TCB replaced by `{t with tcbArch := setRegs t.tcbArch regs, tcbState := s, tcbExt := … r}` and the
scheduler action changed (`TailForm`). Closed under the six primitives; `tail_net` is the whole tail. This is what makes the
write of a thread outside the subjects one `tcbVcpuComplete` atom (S0 delta 6). No premises.
-/
import Fl4ProofsA64.P4.AcVcpuCRRun

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- A user-level computation that only changes the register file. -/
def UserRegsOnly {α : Type} (f : UserMonad α) : Prop :=
  ∀ uc a uc', (a, uc') ∈ (f uc).1 → ∃ regs, uc' = ⟨uc.userFpuState, regs⟩

theorem UserRegsOnly.bind {α β : Type} {f : UserMonad α} {g : α → UserMonad β} (h1 : UserRegsOnly f)
    (h2 : ∀ a, UserRegsOnly (g a)) : UserRegsOnly (f >>= g) := by
  intro uc b uc' h
  obtain ⟨⟨a, uc1⟩, hy, hg⟩ := (h : ∃ y ∈ (f uc).1, (b, uc') ∈ (g y.1 y.2).1)
  obtain ⟨r1, e1⟩ := h1 uc a uc1 hy
  obtain ⟨r2, e2⟩ := h2 a uc1 b uc' hg
  subst e1
  exact ⟨r2, e2⟩

theorem UserRegsOnly.setRegister (r : Register) (v : Word) : UserRegsOnly (setRegister r v) := by
  intro uc a uc' h
  have e : (a, uc') = ((), (⟨uc.userFpuState, Function.update uc.userRegs r v⟩ : UserContext)) := h
  exact ⟨_, (Prod.mk.inj e).2⟩

theorem UserRegsOnly.getRegister (r : Register) : UserRegsOnly (getRegister r) := by
  intro uc a uc' h
  have e : (a, uc') = (uc.userRegs r, uc) := h
  exact ⟨uc.userRegs, by rw [(Prod.mk.inj e).2]⟩

/-- `σ` is `σ0` with `ct`'s TCB replaced by a net completion of `t` and the scheduler action moved. -/
def TailForm (σ0 : State Unit) (ct : ObjRef) (t : Tcb) (σ : State Unit) : Prop :=
  ∃ regs s r A, σ = { σ0 with schedulerAction := A, kheap := Function.update σ0.kheap ct (some (.tcb
    { t with tcbArch := setRegs t.tcbArch regs, tcbState := s, tcbExt := { t.tcbExt with tcbRunVcpu := r } })) }

theorem TailForm.asUser {σ0 : State Unit} {ct : ObjRef} {t : Tcb} {σ : State Unit} (h : TailForm σ0 ct t σ)
    {α : Type} {f : UserMonad α} (hf : UserRegsOnly f) {x : α × State Unit}
    (hx : x ∈ ((Fl4SpecA64.asUser ct f : SMonad Unit α) σ).1) : TailForm σ0 ct t x.2 := by
  obtain ⟨regs, s, r, A, rfl⟩ := h
  unfold Fl4SpecA64.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getsTheTcb_mem h1
  dsimp only at hk es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = _ := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  have e6 := pure_mem g5
  rw [e6, e5]
  simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk
  subst hk
  obtain ⟨r', hr'⟩ := hf _ _ _ h3.1
  refine ⟨r', s, r, A, ?_⟩
  simp only [updHeap, Function.update_idem, archTcbContextSet, archTcbContextGet, setRegs] at hr' ⊢
  rw [hr']

end

end Fl4ProofsA64.P4
