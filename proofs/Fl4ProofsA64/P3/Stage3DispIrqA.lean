/-
P3 (aarch64, A64-P3 Lift 1a/1b, T3 dispatch): **the IRQ dispatch group** (`Stage3DispBaseA`): `IRQAckIRQ` on an IRQ
handler cap (`P3/Stage3LiftMachA`'s `irqAckA`), `IRQClearIRQHandler` (`irqClearA`) and `IRQSetIRQHandler` (`irqSetA`).
IRQ control is not in scope here.

Named premises: [P] `VcpuArchKeepsA` (`mask_irq` keeps `AR`); those of `irqClearA` / `irqSetA`.
-/
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.Stage3LiftIrqClearA
import Fl4ProofsA64.P3.Stage3LiftIrqSetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The IRQ arms in scope** (module docstring). -/
inductive IrqScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (ar : machine.Arch A) (s : S) (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | ack
      (hv : VcpuArchKeepsA ar AR) (slot irq : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .IrqHandler irq) (len buf : U64) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s σ fl4_abi.label.IRQAckIRQ len slot blk call don
        fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.aCKIrq (BitVec.ofNat 13 irq.val)) σ1).1)
  | clear
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (slot irq : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqHandler irq)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s σ fl4_abi.label.IRQClearIRQHandler len slot blk
        call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.clearIRQHandler (BitVec.ofNat 13 irq.val)) σ1).1)
  | set
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (slot irq : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqHandler irq)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains)
      (x0 pn bg : U64) (recv : Bool) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
      (hnc : capA st s x0 = .Notification pn bg true recv) (ss : Fl4SpecA64.CslotPtr) (ps : U64)
      (hCsS : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length)) (hss : cslotAddrA ss = x0)
      (hpn : ¬ IrqNodeA (L.ksb s) ps) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s σ fl4_abi.label.IRQSetIRQHandler len slot blk
        call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.setIRQHandler (BitVec.ofNat 13 irq.val)
            (absCapA (.Notification pn bg true recv)) ss) σ1).1)

variable {st}

/-- FL4's Ack (`Ext/IrqSignal`, the unmask on every GIC version) has the ported Ack's outcomes. -/
theorem fl4InvokeIrqHandler_ackA (irq : Fl4SpecA64.Irq) :
    Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.aCKIrq irq) = Fl4SpecA64.invokeIrqHandler (.aCKIrq irq) :=
  (archInvokeIrqHandler_ackA irq).symm

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The IRQ group is sound.** -/
theorem IrqScopeA.sound [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : IrqScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s σ lbl len slot blk call don fp buf extra
      Out) :
    DispPostA st AR ar hPl.ipa s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | ack hv _ irq hsl hcov hcap _ _ _ _ _ _ _ hext =>
    obtain ⟨⟨r, s', a'⟩, e, -, σ1, σ2, h1, h2, J2⟩ := spec_existsA (J.irqAckA hv hsl hcov irq extra hext)
    refine ⟨r, s', a', σ2, ?_, ⟨σ1, h1, (congrArg (fun f => ((), σ2) ∈ (f σ1).1) (fl4InvokeIrqHandler_ackA (BitVec.ofNat 13 irq.val))).mpr h2⟩, A64RelS3.ofJ J2⟩
    rw [hcap, decodeIrqHandler_programA]
    exact e
  | clear hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site =>
    obtain ⟨s2, a2, σ1, σ2, hdec, hset, hstep, hR⟩ := J.irqClearA hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap hext hSC
      hvs hvc site
    exact ⟨.Ok (), s2, a2, σ2, hdec, ⟨σ1, hset, hstep⟩, hR⟩
  | set hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site x0 pn bg recv hx0 hx hnc ss ps hCsS
      hss hpn =>
    obtain ⟨s3, a3, σ1, σ3, hdec, hset, hstep, hR⟩ := J.irqSetA hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap hext hSC
      hvs hvc site hx0 hx hnc ss hCsS hss hpn
    exact ⟨.Ok (), s3, a3, σ3, hdec, ⟨σ1, hset, hstep⟩, hR⟩

end

end

end Fl4ProofsA64.P3
