/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **A64 P1's `SysL` / `SymL` / `BXI` after a budget
charge and after Yield, at the record** (the former named premise `hP1` of `P3/Stage3KEntryChargeA`).

* `JStage3A.irqPlaceA`: a `SysPlace` that needs no decode: no extra slots, the slot of IRQ 0 (an `OS` slot whose words
  are state-block words, so cap-slot words). `charge_budget`'s timeout send takes a `SysPlace` and there is no invoked
  slot at a budget check.
* `JStage3A.chargeP1A`: `sched.charge_budget.rpwC` (`P1/S1aCBudget`) from the record and the entry facts
  `ChargeEntryA` (`P3/Stage3KEntryBudgetRecA`): `hna` from the `resume` action, `hcsc` / `CanBlock` (G3's
  `JStage3A.canBlock`) for a runnable current thread only, `hcA` from the entry facts; everything else is the record's.
* `JStage3A.yieldP1A`: `syscall.handle_yield.rpw` (`P1/S1aCYield`) the same way, for the runnable current thread.
* `JSyscallA.chargeEntryA`: the entry facts from the syscall-entry record (`act`, `running`, `curSc`, `cur`).

Named premises: [P] `P0.ArchTotal`. New module.
-/
import Fl4ProofsA64.P1.S1aCYield
import Fl4ProofsA64.P3.Stage3KEntryBudgetRecA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SyscallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The IRQ 0 slot's placement** (module docstring). -/
theorem JStage3A.irqPlaceA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s (Array.repeat 3#usize 0#u64) (irqSlotA (L.ksb s) 0#u64) := by
  have hsrc : irqSlotA (L.ksb s) 0#u64 ∈ OS := J.irqOK.1 0#u64 (by simp)
  refine ⟨J.sys.ent.heap, J.sys.ent.os, J.winOK, J.slotTy, J.core0, fun x hx h0 => ?_, hsrc,
    ⟨(J.sys.ent.os.slot _ hsrc).1, fun o ho h8 => ?_⟩, J.wuApart⟩
  · simp [Array.repeat] at hx
    exact absurd hx h0
  have hSg : SgOK st H.omega H.frame s := by
    obtain ⟨-, -, -, h, -⟩ := J.sys.ent.bxi
    exact h
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have ho' : (wa 43232#u64 o).val = 43232 + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    omega
  have hv : (wa (L.ksb s) (wa 43232#u64 o)).val = (L.ksb s).val + 43232 + o.val := by
    rw [core.num.U64.wrapping_add_val_eq, ho']
    simp [U64.size_def, U64.numBits]
    omega
  have e : wa (irqSlotA (L.ksb s) 0#u64) o = wa (L.ksb s) (wa 43232#u64 o) := by
    apply UScalar.eq_of_val_eq
    rw [hv]
    unfold irqSlotA
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hΩ := hSg.ksΩ (wa 43232#u64 o) (by rw [ho']; omega) (by rw [ho']; omega)
  rw [e]
  refine Or.inr ⟨hΩ, fun hf => ?_⟩
  rcases hSg.ks _ hf with h | h <;> rw [hv] at h <;> omega

/-- **A64 P1's invariants after `charge_budget` at the record** (module docstring). -/
theorem JStage3A.chargeP1A (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (En : ChargeEntryA st Ac s) (used : U64) (cto : Bool) :
    sched.charge_budget st ar s a used cto ⦃ r => SysL st H Z.Cs OS ia ie r.1 ∧ SymL st H Z.Cs r.1 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, W⟩ := J.j7.unp
  have BKh : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, hB, hX, hSg, hS⟩ := J.sys.ent.bxi
    exact ⟨q, hB, hX, hS, hSg⟩
  have hna : L.actionW s ≠ L.curW s := by rw [En.act]; exact fun e => J.tcb_ne0 J.sq.curT e.symm
  have hRV : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  refine WP.spec_mono (sched.charge_budget.rpwC (Vc := Z.V) hA a used cto J.sys.sysl J.symL BKh J.irqPlaceA J.ap.sca
    W.col.case.ts J.ko J.vsOk (fun r => (En.run r).1) hna En.cA
    (fun r => J.canBlock En.act r (En.run r).2.1) hRV) ?_
  rintro ⟨s', a'⟩ P
  simp only [WP.uncurry'_pair] at P ⊢
  obtain ⟨sysl, symL, ⟨q, hB, hX, hS, hSg⟩, -⟩ := P
  exact ⟨sysl, symL, q, hB, hX, hSg, hS⟩

/-- **A64 P1's invariants after Yield at the record** (module docstring). -/
theorem JStage3A.yieldP1A (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (En : ChargeEntryA st Ac s) (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s)))) :
    syscall.handle_yield st ar s a ⦃ r => SysL st H Z.Cs OS ia ie r.1 ∧ SymL st H Z.Cs r.1 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, W⟩ := J.j7.unp
  have BKh : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, hB, hX, hSg, hS⟩ := J.sys.ent.bxi
    exact ⟨q, hB, hX, hS, hSg⟩
  have hna : L.actionW s ≠ L.curW s := by rw [En.act]; exact fun e => J.tcb_ne0 J.sq.curT e.symm
  have hRV : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  refine WP.spec_mono (syscall.handle_yield.rpw (Vc := Z.V) hA a J.sys.sysl J.symL BKh J.irqPlaceA J.ap.sca
    W.col.case.ts J.ko J.vsOk (En.run hrun).1 hna En.cA (J.canBlock En.act hrun (En.run hrun).2.1) hRV) ?_
  rintro ⟨s', a'⟩ P
  simp only [WP.uncurry'_pair] at P ⊢
  obtain ⟨sysl, symL, ⟨q, hB, hX, hS, hSg⟩, -⟩ := P
  exact ⟨sysl, symL, q, hB, hX, hSg, hS⟩

/-- **The entry facts from the syscall-entry record** (module docstring). -/
theorem JSyscallA.chargeEntryA {J5 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ChargeEntryA st Ac s where
  act := J.actW
  nvm := J.toJStage3EntryA.curNotVmA
  cA := by rw [J.curSc J.cur.2]; exact J.toJStage3A.curSc_act J.actW J.cur.2
  run := fun _ => ⟨J.curSc, J.cur.1, J.cur.2⟩

end rows

end

end Fl4ProofsA64.P3
