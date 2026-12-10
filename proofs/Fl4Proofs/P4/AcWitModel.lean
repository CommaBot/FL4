/-
P4 (DESIGN.md §9), X2 W9 gate closure (b), x86: **the named platform premises of the witnesses are satisfiable.** Each is a fact about an `opaque`
constant of the spec, which no Lean term can prove or refute, so the consistency statement is "some model of the constant's type satisfies it":
* `WClockX` (clock): `WClockX_of_oracle` turns it into one numeric inequality on the opaque `timeOracle` (`getCurrentTime` is `min buffer (last + oracle)`),
  and `clock_model` shows an oracle (the zero function) satisfies that inequality at `σw`.
* `WitAgree` (virtualization agreement): `hvk_iff_agree_w` (P3) makes it `virtKind = .none`; `virt_model` exhibits a `VirtPlatform` of kind `.none`.
* `ResetChunkBitsP` (`resetChunkBits = 16`): `reset_model` exhibits a `KernelConfig` with that field.
* `FpuBankP`: not a premise of its own: `instance [X86HwP] : FpuBankP` (`AcX86Hw`), and `X86HwP_consistent` proves the hardware laws on a mock carrier.
-/
import Fl4Proofs.P4.AcWitSys

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ

noncomputable section

theorem mbind_mem {α β : Type} {s : MachineState} {m : NonDet MachineState α} {f : α → NonDet MachineState β} {x : β × MachineState}
    (h : x ∈ ((m >>= f) s).1) : ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1 := h

theorem mpure_mem {α : Type} {s : MachineState} {a : α} {y : α × MachineState} (h : y ∈ ((Pure.pure a : NonDet MachineState α) s).1) :
    y = (a, s) := h

theorem WClockX_of_oracle
    (h : min (unat (-(getCurrentTimeBuffer + 1))) (unat σw.machineState.lastMachineTime + timeOracle (σw.machineState.timeState + 1)) ≤
      unat (MAX_PERIOD - MIN_BUDGET)) : WClockX := by
  intro cur ms' hm
  unfold getCurrentTime at hm
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := mbind_mem hm
  have e1 : (u1, s1) = ((), { σw.machineState with timeState := σw.machineState.timeState + 1 }) := h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  obtain ⟨⟨pa, s2⟩, h3, h4⟩ := mbind_mem h2
  have e2 : (pa, s2) = (timeOracle (σw.machineState.timeState + 1),
      { σw.machineState with timeState := σw.machineState.timeState + 1 }) := h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨⟨la, s3⟩, h5, h6⟩ := mbind_mem h4
  have e3 : (la, s3) = (σw.machineState.lastMachineTime,
      { σw.machineState with timeState := σw.machineState.timeState + 1 }) := h5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  obtain ⟨⟨l2, s4⟩, h7, h8⟩ := mbind_mem h6
  have e4 : (l2, s4) = (unat σw.machineState.lastMachineTime,
      { σw.machineState with timeState := σw.machineState.timeState + 1 }) := h7
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨c, s5⟩, h9, h10⟩ := mbind_mem h8
  have e5 : (c, s5) = (min (unat (-(getCurrentTimeBuffer + 1))) (unat σw.machineState.lastMachineTime +
      timeOracle (σw.machineState.timeState + 1)), { σw.machineState with timeState := σw.machineState.timeState + 1 }) := h9
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e5
  obtain ⟨⟨u6, s6⟩, h11, h12⟩ := mbind_mem h10
  have e7 : cur = BitVec.ofNat 64 (min (unat (-(getCurrentTimeBuffer + 1))) (unat σw.machineState.lastMachineTime +
      timeOracle (σw.machineState.timeState + 1))) := (Prod.mk.inj (mpure_mem h12)).1
  rw [e7]
  have hb : unat (MAX_PERIOD - MIN_BUDGET) < 2 ^ 64 := BitVec.isLt _
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt h hb)]
  exact h

theorem clock_model : ∃ o : Nat → Nat,
    min (unat (-(getCurrentTimeBuffer + 1))) (unat σw.machineState.lastMachineTime + o (σw.machineState.timeState + 1)) ≤
      unat (MAX_PERIOD - MIN_BUDGET) := by
  refine ⟨fun _ => 0, le_trans (min_le_right _ _) ?_⟩
  have : unat σw.machineState.lastMachineTime = 0 := rfl
  show unat σw.machineState.lastMachineTime + 0 ≤ _
  rw [this]; exact Nat.zero_le _

theorem virt_model : ∃ p : VirtPlatform, p.kind = .none := ⟨⟨.none, fun _ => 0, by decide⟩, rfl⟩

theorem reset_model : ∃ k : KernelConfig, k.resetChunkBits = 16 := ⟨⟨1, by decide, by decide, 16, 256⟩, rfl⟩

end

end Fl4Proofs.P4
