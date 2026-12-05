/-
P3 (aarch64, A64-P3 Lift 1a/1b, T3 dispatch): **the IRQ dispatch group** (`Stage3DispBaseA`): `IRQAckIRQ` on an IRQ
handler cap (`P3/Stage3LiftMachA`'s `irqAckA`), `IRQClearIRQHandler` (`irqClearA`), `IRQSetIRQHandler` (`irqSetA`)
and the four `IRQControl` issue labels (plain, trigger, trigger-core, MSI; `Stage3LiftIrqIssueA`). The spec slots are
pinned by `AbsSlotA` and their FL4 address; the CNode, destination, null and IRQ-node facts come from the record and the
decode run (`Stage3LiftIrqDecA`).

Named premises: [P] `VcpuArchKeepsA` (`mask_irq` keeps `AR`), `IrqCfgKeepA` (`configure_irq`), `MsiKeepA` (`msi_map`);
those of `irqClearA` / `irqSetA`; [J] `hvs`, `hvc`, `DelSiteA` (issue arms too).
-/
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.IrqInvokePerformA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.Stage3LiftIrqClearA
import Fl4ProofsA64.P3.Stage3LiftIrqSetA
import Fl4ProofsA64.P3.Stage3LiftIrqDecA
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
    (n : Nat) (ar : machine.Arch A) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | ack
      (hv : VcpuArchKeepsA ar AR) (slot irq : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
      (hcap : capA st s slot = .IrqHandler irq) (len buf : U64) (blk call don fp : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.IRQAckIRQ len slot blk call don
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
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.IRQClearIRQHandler len slot blk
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
      (hnc : capA st s x0 = .Notification pn bg true recv) (ss : Fl4SpecA64.CslotPtr)
      (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = x0) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.IRQSetIRQHandler len slot blk
        call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.setIRQHandler (BitVec.ofNat 13 irq.val)
            (absCapA (.Notification pn bg true recv)) ss) σ1).1)

  | issuePlain
      (hv : VcpuArchKeepsA ar AR)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains)
      (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (root : capability.Cap) (id index depth max irq dest : U64)
      (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 3#u64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
      (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok index)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok depth)
      (hm : ar.max_spi a = ok max) (hi : ¬ id > max) (hnum : layout.irq.of id 0#u64 = ok irq)
      (hactive : interrupt.is_irq_active st s irq = ok false)
      (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
      (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
      (ss sd : Fl4SpecA64.CslotPtr) (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = slot)
      (hAd : AbsSlotA Z.th sd) (hsd : cslotAddrA sd = dest) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.IRQIssueIRQHandler len slot blk
        call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
            (.spec (.irqControl (BitVec.ofNat 13 irq.val) sd ss))).run σ1).1)
  | issueTrigger
      (hv : VcpuArchKeepsA ar AR) (hK : IrqCfgKeepA ar AR)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains)
      (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (root : capability.Cap) (id trigger index depth max irq dest : U64)
      (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 4#u64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
      (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok trigger)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok index)
      (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok depth)
      (hm : ar.max_spi a = ok max) (hi : ¬ id > max) (hspi : ¬ id < layout.irq.SPI_MIN)
      (hnum : layout.irq.of id 0#u64 = ok irq)
      (hactive : interrupt.is_irq_active st s irq = ok false)
      (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
      (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
      (ss sd : Fl4SpecA64.CslotPtr) (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = slot)
      (hAd : AbsSlotA Z.th sd) (hsd : cslotAddrA sd = dest) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.ARMIRQIssueIRQHandlerTrigger len
        slot blk call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
            (.triggerCore (BitVec.ofNat 13 irq.val) sd ss (trigger != 0#u64) (0#u64 : U64).bv)).run σ1).1)
  | issueTriggerCore
      (hv : VcpuArchKeepsA ar AR) (hK : IrqCfgKeepA ar AR)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains)
      (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (root : capability.Cap) (id trigger index depth cpu max nodes irq dest : U64)
      (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 5#u64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok id)
      (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok trigger)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok index)
      (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok depth)
      (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok cpu)
      (hm : ar.max_spi a = ok max) (hi : ¬ id > max)
      (hnodes : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) (hcpu : ¬ cpu ≥ nodes)
      (hnum : layout.irq.of id cpu = ok irq)
      (hactive : interrupt.is_irq_active st s irq = ok false)
      (hslot : cspace.lookup_target_slot st s root index (depth &&& 255#u64) = ok (.Ok dest))
      (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
      (ss sd : Fl4SpecA64.CslotPtr) (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = slot)
      (hAd : AbsSlotA Z.th sd) (hsd : cslotAddrA sd = dest) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore
        len slot blk call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
            (.triggerCore (BitVec.ofNat 13 irq.val) sd ss (trigger != 0#u64) cpu.bv)).run σ1).1)
  | issueMsi
      (hv : VcpuArchKeepsA ar AR) (hK : MsiKeepA ar AR)
      (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
      (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
      (site : DelSiteA st Z.th OS s σ Z.G.chains)
      (slot : U64) (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqControl)
      (len buf : U64) (blk call don fp : Bool) (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (root : capability.Cap) (nid device event index d cpu nodes base irq dest : U64) (a1 : A)
      (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 6#u64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok nid)
      (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok device)
      (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok event)
      (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok index)
      (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok d)
      (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok cpu)
      (hn : ¬ nid >= layout.irq.NUM_LPIS)
      (hnodes : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) (hcpu : ¬ cpu >= nodes)
      (hbase : layout.irq.LPI_BASE = ok base) (hirq : base + nid = ok irq)
      (hactive : interrupt.is_irq_active st s irq = ok false)
      (hslot : cspace.lookup_target_slot st s root index (d &&& 255#u64) = ok (.Ok dest))
      (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
      (hmsi : ar.msi_map a irq device event cpu = ok (0#u64, a1))
      (ss sd : Fl4SpecA64.CslotPtr) (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = slot)
      (hAd : AbsSlotA Z.th sd) (hsd : cslotAddrA sd = dest) :
      IrqScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ fl4_abi.label.ARMIRQIssueIRQHandlerMSI len slot
        blk call don fp buf extra
        (fun σ' => ∃ σ1,
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit)
            (.msi (BitVec.ofNat 13 irq.val) sd ss device.bv event.bv cpu.bv)).run σ1).1)

variable {st}

/-- FL4's Ack (`Ext/IrqSignal`, the unmask on every GIC version) has the ported Ack's outcomes. -/
theorem fl4InvokeIrqHandler_ackA (irq : Fl4SpecA64.Irq) :
    Fl4SpecA64.fl4InvokeIrqHandler (Z := Unit) (.aCKIrq irq) = Fl4SpecA64.invokeIrqHandler (.aCKIrq irq) :=
  (archInvokeIrqHandler_ackA irq).symm

/-- The slot an in-bounds index of the extra array reads is one of its entries. -/
theorem extra_memA {extra : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (h : Aeneas.Std.Array.index_usize extra 0#usize = ok x) : x ∈ extra.val := by
  have hlen : extra.val.length = 3 := by simp
  obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra 0#usize (by simp [hlen]))
  have ev : v = x := okinj (hv.symm.trans h)
  rw [← ev, e]
  exact List.getElem_mem _

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The IRQ group is sound.** -/
theorem IrqScopeA.sound [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : IrqScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ lbl len slot blk call don fp buf extra
      Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | ack hv _ irq hsl hcov hcap _ _ _ _ _ _ _ hext =>
    obtain ⟨⟨r, s', a'⟩, e, hrO, σ1, σ2, h1, h2, ⟨xa, hxa, BK⟩, J2⟩ := spec_existsA (J.irqAckA hv hsl hcov irq extra hext)
    refine ⟨r, s', a', σ2, ?_, ⟨σ1, h1, (congrArg (fun f => ((), σ2) ∈ (f σ1).1) (fl4InvokeIrqHandler_ackA (BitVec.ofNat 13 irq.val))).mpr h2⟩, Sched.curW_keptA J.toJStage3A J2 BK.cur, A64RelS3.ofJ J2 (Sched.BodyOKA.ofKeep J hxa BK), fun h => absurd (hrO.symm.trans h) (by intro e; cases e)⟩
    rw [hcap, decodeIrqHandler_programA]
    exact e
  | clear hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site =>
    obtain ⟨s2, a2, σ1, σ2, hdec, hset, hstep, hcur, hR⟩ := J.irqClearA (hCnt := hCnt) hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap hext hSC
      hvs hvc site
    exact ⟨.Ok (), s2, a2, σ2, hdec, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩
  | set hCs h1 hmb hmax htu _ irq hsl hcov hcap _ _ _ _ _ _ _ hext hSC hvs hvc site x0 pn bg recv hx0 hx hnc ss hAs
      hss =>
    obtain ⟨ps, hCsS, hpn⟩ := J.toJStage3A.cnAbs_ofA (hSC x0 (extra_memA hx0) hx) hAs hss
    obtain ⟨s3, a3, σ1, σ3, hdec, hset, hstep, hcur, hR⟩ := J.irqSetA (hCnt := hCnt) hA hM hPl hfm hCs h1 hmb hmax htu hsl hcov hcap hext hSC
      hvs hvc site hx0 hx hnc ss hCsS hss hpn
    exact ⟨.Ok (), s3, a3, σ3, hdec, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩
  | issuePlain hv hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id index depth max irq dest he hlen h0 h1
      h2 hm hi hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨s3, a3, σ1, σ3, hd, hset, hstep, hcur, hR⟩ := J.irqIssuePlainA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn hpdn
      (irqIssuePlain_acceptA he hlen h0 h1 h2 hm hi hnum hactive hslot hempty)
    exact ⟨.Ok (), s3, a3, σ3, hd, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩
  | issueTrigger hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id trigger index depth max irq dest he
      hlen h0 h1 h2 h3 hm hi hspi hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨a1, hcfg, -⟩ := spec_existsA (hA.configure_irq a irq (trigger != 0#u64) 0#u64)
    obtain ⟨s3, a3, σ1, σ3, hd, hset, hstep, hcur, hR⟩ := J.irqIssueRoutedA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn hpdn hK hcfg
      (irqTrigger_acceptA he hlen h0 h1 h2 h3 hm hi hspi hnum hactive hslot hempty)
    exact ⟨.Ok (), s3, a3, σ3, hd, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩
  | issueTriggerCore hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id trigger index depth cpu max nodes
      irq dest he hlen h0 h1 h2 h3 h4 hm hi hnodes hcpu hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨a1, hcfg, -⟩ := spec_existsA (hA.configure_irq a irq (trigger != 0#u64) cpu)
    obtain ⟨s3, a3, σ1, σ3, hd, hset, hstep, hcur, hR⟩ := J.irqIssueRoutedA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn hpdn hK hcfg
      (irqTriggerCore_acceptA he hlen h0 h1 h2 h3 h4 hm hi hnodes hcpu hnum hactive hslot hempty)
    exact ⟨.Ok (), s3, a3, σ3, hd, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩
  | issueMsi hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root nid device event index d cpu nodes base irq
      dest a1 he hlen h0 h1 h2 h3 h4 h5 hn hnodes hcpu hbase hirq hactive hslot hempty hmsi ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨s3, a3, σ1, σ3, hd, hset, hstep, hcur, hR⟩ := J.irqIssueMsiA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOfLpi_ltA hn hbase hirq)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn hpdn hK hmsi
      (irqMsi_acceptA he hlen h0 h1 h2 h3 h4 h5 hn hnodes hcpu hbase hirq hactive hslot hempty hmsi)
    exact ⟨.Ok (), s3, a3, σ3, hd, ⟨σ1, hset, hstep⟩, hR.curW_eq J.toJStage3A hcur, hR, (by intro e; cases e)⟩

end

end

end Fl4ProofsA64.P3
