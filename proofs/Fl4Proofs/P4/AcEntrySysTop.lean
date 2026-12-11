/-
P4 (DESIGN.md §9), X2 W4, x86: **the entries that first write `FAULT_IP`** (`kernelEntrySys_integrity`, `kernelEntryUnk_integrity`, `kernelEntryTrap_integrity`):
`EntryIntegrityX aag (.sys n c) s σ`, `(.unk n)` and `(.trap v)` (`P4/AcBridge`). Their `S3Ev.Out` is `FaultIpOutVF`: an outcome `w` of the
`FAULT_IP` write of the current thread (`fl4SyscallFaultIP`), then `fl4CallKernelVF … true ev w.2`. The write is the subject's own thread's register
write (`asUser_owned`); on `NR w.2` under `virtKind = .none` `fl4CallKernelVF_eqNR8` turns the rest into the plain `fl4CallKernel true ev w.2`, whose integrity
is the event's own (`hIV`: `callKernel_syscall_integrity`, `callKernel_unknown_integrity` …) at `w.2`.
`unk`/`trap` events are `unknownSyscall m` or `userLevelFault w1 w2` (`KEvSpec`). Premises: [S] `virtKind = .none`, `NR` after the write, `ScopeE8` (syscalls);
the event IV statements at the post-write state.
-/
import Fl4Proofs.P4.AcEntryFaultTops
import Fl4Proofs.P4.AcEntrySys

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.VirtScope8 Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7eK Fl4AcBase

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {Lb : Type} [HasIoAbs Lb] {aag : PASX Lb}

/-- The `FAULT_IP` write of the subject's current thread is an integrity step. -/
theorem faultIP_step [FpuBankP] {σ : Fl4Spec.State Unit} (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    {x : Unit × Fl4Spec.State Unit} (h : x ∈ ((Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1)) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold Fl4Spec.fl4SyscallFaultIP at h
  exact asUser_owned hp hown h

/-- **An event after the `FAULT_IP` write** (module docstring). -/
theorem fipOut_integrity [X86HwP] [FpuBankP] (hvk : Fl4Spec.virtKind = .none) (on rc : Fl4Spec.ObjRef → Bool) (ev : Fl4Spec.Event)
    {σ σ' : Fl4Spec.State Unit} (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hnr : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, NR w.2)
    (hoff : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, ∀ c, ev = .syscallEvent c →
      ∀ t, EntryPt w.2 t → OffRouteS8 c t)
    (P : Fl4Spec.State Unit → Prop)
    (hP : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, P w.2)
    (hIV : IV aag P (Fl4Spec.fl4CallKernel true ev : Fl4Spec.SMonad Unit Unit) (fun _ s => PasRefined aag s))
    (h : FaultIpOutVF on rc ev σ σ') : Integrity aag σ σ' := by
  obtain ⟨w, hw, h2⟩ := h
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk on rc true ev (hnr w hw) (fun c he t ht => hoff w hw c he t ht)] at h2
  have A1 := faultIP_step hp hown hw
  have B1 := hIV w.2 (hP w hw) ((), σ') h2
  exact Integrity.trans A1.1 B1.1

/-- **The syscall entry's integrity.** -/
theorem kernelEntrySys_integrity [X86HwP] [FpuBankP] (hvk : Fl4Spec.virtKind = .none) (n : I64) (c : Fl4Spec.Syscall) (s : S)
    (σ : Fl4Spec.State Unit) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hnr : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, NR w.2)
    (hScope : ScopeE8 c σ) (P : Fl4Spec.State Unit → Prop)
    (hP : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, P w.2)
    (hIV : IV aag P (Fl4Spec.fl4CallKernel true (.syscallEvent c) : Fl4Spec.SMonad Unit Unit)
      (fun _ s => PasRefined aag s)) :
    EntryIntegrityX (st := st) (A := A) aag (S3Ev.sys n c) s σ := by
  intro σ' hout
  have hout' : ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true c σ).1 := hout
  unfold Fl4Spec.fl4KernelEntrySyscallVF at hout'
  obtain ⟨⟨t, s1⟩, h1, h2⟩ := bind_mem hout'
  have e1 : (t, s1) = (σ.curThread, σ) := h1
  obtain ⟨et, es⟩ := Prod.mk.inj e1
  rw [et, es] at h2
  obtain ⟨⟨u, w2⟩, h3, h4⟩ := bind_mem h2
  exact fipOut_integrity hvk (v3OnCore st s) (v3RemCur st s) (.syscallEvent c) hp hown hnr
    (fun w hw c' he t ht => by cases he; exact hScope w hw t ht) P hP hIV ⟨(u, w2), h3, h4⟩

/-- **The unknown-syscall / trap entries' integrity**: the event is an `unknownSyscall m` or a `userLevelFault w1 w2`. -/
theorem kernelEntryFipEv_integrity [X86HwP] [FpuBankP] (hvk : Fl4Spec.virtKind = .none) (e : S3Ev A) (s : S)
    (σ : Fl4Spec.State Unit) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hnr : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, NR w.2)
    (P : Fl4Spec.State Unit → Prop)
    (hP : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, P w.2)
    (hIV : ∀ ev, (∃ n, KEvSpec n true ev) → IV aag P (Fl4Spec.fl4CallKernel true ev : Fl4Spec.SMonad Unit Unit)
      (fun _ s => PasRefined aag s))
    (hE : ∀ σ', S3Ev.Out st e s σ σ' → ∃ ev, (∃ n, KEvSpec n true ev) ∧ FaultIpOutVF (v3OnCore st s) (v3RemCur st s) ev σ σ') :
    EntryIntegrityX (st := st) (A := A) aag e s σ := by
  intro σ' hout
  obtain ⟨ev, hev, hf⟩ := hE σ' hout
  obtain ⟨n, hk⟩ := hev
  exact fipOut_integrity hvk (v3OnCore st s) (v3RemCur st s) ev hp hown hnr
    (fun w hw c he => absurd he (hk.not_sys c)) P hP (hIV ev ⟨n, hk⟩) hf

end

end Fl4Proofs.P4
