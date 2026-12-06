/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the VSpace dispatch group** (`Stage3DispBaseA`). One constructor per
lifted arm; its premises are the arm's (`JSyscallA.<arm>`): the cap of the invoked slot, the arm's conditions and
FL4's decode-site results (`hK` / `hT` come from the record: `ksbAligned`, `offAsE`). Generated (WS/handoff/tools/gen_t3disp.py).

Pending lift (not in scope): page / VSpace flush, GetAddress, TestAndClearAccessed, the `Err` returns.
Deferred (backlog): PT map into a high window or Stage-2, the T2 unmap shrink, `derive_subframe` (the Stage-2 frame map is `frameMapS2`, vsx-A).
-/
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P3.Stage3T3ArmsA
import Fl4ProofsA64.P3.Stage3T3ArmHiA
import Fl4ProofsA64.P3.Stage3T3ArmS2A
import Fl4ProofsA64.P3.Stage3T3ArmPtHiA
import Fl4ProofsA64.P3.Stage3T3ArmPtS2A
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.VsArmA
import Fl4ProofsA64.P3.Stage3T3DecEqA
import Fl4ProofsA64.P3.Stage3T3ArmT2A
import Fl4ProofsA64.P3.Stage3T3PoolA
import Fl4ProofsA64.P3.Stage3UtArmA
import Fl4ProofsA64.P3.Stage3T3ArmStaleA
import Fl4ProofsA64.P3.Stage3T3ArmSubA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **The Vs arms in scope** (module docstring), indexed by the invocation (label, length, slot, flags, buffer, extra
slots) and the spec outcome. -/
inductive VsScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (ar : machine.Arch A) (nA : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | frameMapS1
      {s3 : S}
      {a3 : A}
      {fp asid0 va0 rt : U64}
      {sz : capability.FrameSize}
      {dev mp : Bool}
      {bB bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid0 va0)
      (FP : FrPlA sz fp mp asid0)
      (slbl : Fl4SpecA64.Data)
      (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageMap)
      (length buf : U64)
      (args : List U64)
      (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (call : Bool)
      (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (x0 : U64)
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
      (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
      (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
      (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
      (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
      (.Frame fp sz rt dev mp false asid0 va0) call buf extra = ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : ∀ ivp, (Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ = ({(.ok (.invokePage ivp), σ)}, False) →
        DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePage ivp)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageMap length (cslotAddrA cte) bB call bD bF buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (ivp : _),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (Fl4SpecA64.decodeFrameInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) exs).run σ =
        ({(.ok (.invokePage ivp), σ)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit) ivp
        (stUpdA σ σ.curThread x .restart)).1)
  | frameUnmapS1
      {bB bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt asid va : U64)
      (sz : capability.FrameSize)
      (dev : Bool)
      (h0 : asid ≠ 0#u64)
      (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false asid va)
      (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) cte))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | frameUnmapX
      {bB bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (hIpa : S2IpaE ar a)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt asid va : U64)
      (sz : capability.FrameSize)
      (dev isEpt : Bool)
      (h0 : asid ≠ 0#u64)
      (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt asid va)
      (k : Fl4SpecA64.ExtRootKind)
      (hkA : isEpt = false → Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace (.pageUnmap k (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv))) cte)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k
        (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | frameUnmapZ
      {bB bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt va : U64)
      (sz : capability.FrameSize)
      (dev : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false 0#u64 va)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | frameUnmapS2Z
      {bB bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt va : U64)
      (sz : capability.FrameSize)
      (dev : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true true 0#u64 va)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | frameUnmapU
      {bB bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt asid va : U64)
      (sz : capability.FrameSize)
      (dev isEpt : Bool)
      (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false isEpt asid va)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte)))))
      (hcs : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
        Fl4SpecA64.getCap (Z := Unit) cte (stUpdA σ σ.curThread x .restart) =
          ({(.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none),
            stUpdA σ σ.curThread x .restart)}, False)) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageUnmap length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          ((), σ') ∈ (setCap (Z := Unit) (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt)
        (frameSizeOfA sz) dev none)) cte (stUpdA σ σ.curThread x .restart)).1)
  | ptMapS1
      {s3 : S}
      {a3 : A}
      {ptr asid0 va0 : U64}
      {bB bC bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
      (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
      (hS2 : ptr ∉ S2PgE Z.X Z.T2)
      (hY : ptr ∉ Z.Y)
      (slbl : Fl4SpecA64.Data)
      (hl : Fl4SpecA64.invocationType slbl = .archInvocationLabel .armPageTableMap)
      (length buf : U64)
      (args : List U64)
      (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (x0 : U64)
      (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
      (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
      (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
      (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid)
      (hdec : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr false asid0 va0) buf extra = ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : ∀ ivp, (Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) exs).run σ = ({(.ok (.invokePageTable ivp), σ)}, False) →
        DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePageTable ivp)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableMap length (cslotAddrA cte) bB bC bD bF buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (ivp : Fl4SpecA64.PageTableInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (Fl4SpecA64.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) cte
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) exs).run σ =
        ({(.ok (.invokePageTable ivp), σ)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) ivp (stUpdA σ σ.curThread x .restart)).1)
  | ptUnmapS1
      {bB bC bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (length buf : U64)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (ptr asid va : U64)
      (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
      (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
      (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
      (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
      (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) bB bC bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | ptUnmapX
      {bB bC bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (hIpa : S2IpaE ar a)
      (length buf : U64)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (ptr asid va : U64)
      (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
      (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
      (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
      (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
      (k : Fl4SpecA64.ExtRootKind)
      (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
      (hkR1 : k ≠ .stage1)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace (.tableUnmap k (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) bB bC bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
  | ptUnmapU
      {bB bC bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (length buf : U64)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (ptr asid va : U64)
      (hcap : capA st s (cslotAddrA cte) = .PageTable ptr false asid va)
      (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) bB bC bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
        (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) cte) (stUpdA σ σ.curThread x .restart)).1)
  | asidAssign
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (p base : U64)
      (hpool : capA st s (cslotAddrA cte) = .AsidPool p base)
      (length buf : U64)
      (block call cd fp : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (dst : Fl4SpecA64.CslotPtr)
      (hd0 : AbsSlotA Z.th dst)
      (hex : vspace.extra ex 0#usize = ok (some (cslotAddrA dst)))
      (k : Fl4SpecA64.ExtRootKind)
      (root oldAsid oldVa : U64)
      (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
      (htab : ∀ hi : U64, hi.val = base.val / 512 → L.mem s (atAF (L.ksb s) hi) = p)
      (hp0 : p ≠ 0#u64)
      (i : U64)
      (hsearch : vspace.decode_loop1 st s base p 0#u64 = ok i)
      (hfull : i ≠ 512#u64)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (assignInvA k (specPtr p) dst (asidOfA (wa base i))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte) block call cd fp buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (∀ (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef) (c0 : Fl4SpecA64.CslotPtr)
          (rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)),
        (.ok (assignInvA k (specPtr p) dst (asidOfA (wa base i))), σ) ∈ ((fl4ArchDecodeInvocation (Z := Unit)
          calling (archL .armASIDPoolAssign) args xSlot c0 (.asidPoolCap (specPtr p) (asidOfA base))
          ((.archObjectCap (assignRootCapA k (specPtr root) none), dst) :: rest)).run σ).1) ∧
          (.ok ([] : List Fl4SpecA64.Data), σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run (stUpdA σ σ.curThread x .restart)).1)
  | asidMakePool
      (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
      (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
      (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
      (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
      (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
      (hn : nA.val = fl4A64Platform.s2IpaBits)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcteC : capA st s (cslotAddrA cte) = .AsidControl)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (parent dest : Fl4SpecA64.CslotPtr) (frame fi i base : U64)
      (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
      (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
      (hCp : ∃ pp, parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
      (hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length)) (hdr : dest.2.length ≠ 0)
      (length buf : U64) (block call cd fp : Bool)
      (hx0 : exAtA ex 0 ≠ 0#u64) (hx1 : exAtA ex 1 ≠ 0#u64) (hlen2 : length ≥ 2#u64) (a0 a1 : U64)
      (ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0)
      (ha1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1)
      (hpa : cslotAddrA parent = exAtA ex 0) (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
      (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
      (hiOk : vspace.decode_loop0 st s 0#u64 = ok i) (hi : i.val < 128)
      (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
      (hbaseOk : (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base) (hbase : base.val = i.val * 512)
      (hlt : cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 =
        ok (core.result.Result.Ok (cslotAddrA dest)))
      (hcd : capA st s (cslotAddrA dest) = .Null)
      (hpin : DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokeASIDControl
        (.makePool (specPtr frame) dest parent (asidOfA base)))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMASIDControlMakePool length
        (cslotAddrA cte) block call cd fp buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok ([] : List Fl4SpecA64.Data), σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
            (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run
              (stUpdA σ σ.curThread x .restart)).1)
  | frameMapHi
      {x0 : U64}
      {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
      {dc : capability.Cap}
      {ex : Aeneas.Std.Array obj.Slot 3#usize}
      {s3 : S}
      {a3 : A}
      {callD : Bool}
      {lenD bufD : U64}
      {rr : capability.Rights}
      {bB bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (fp rt asid va : U64)
      (sz : capability.FrameSize)
      (dev mp : Bool)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid va)
      (FP : FrPlA sz fp mp asid)
      (p1 asid1 : U64)
      (mp1 : Bool)
      (h16 : asid1.val < 2 ^ 16)
      (hx0 : x0 ∈ OS)
      (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
      (vaddr rightsMask vm attr : U64)
      (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
      (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageMap (Z := Unit) cte (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
        vaddr.bv rightsMask.bv attr.bv)).run σ)
      (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc ex)
      (hres : vspace.decode_high_page_map st ar s a (cslotAddrA cte)
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
      (.HighVSpace p1 mp1 asid1) vaddr vm attr = ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hx : vspace.extra ex 0#usize = ok (some x0))
      (hlen : lenD ≥ 3#u64)
      (h0 : msg.syscall_arg st s (L.curW s) bufD 0#u64 = ok vaddr)
      (h1 : msg.syscall_arg st s (L.curW s) bufD 1#u64 = ok rightsMask)
      (h2 : msg.syscall_arg st s (L.curW s) bufD 2#u64 = ok attr)
      (hr : capability.Rights.from_word rightsMask = ok rr)
      (hvm : capability.mask_vm_rights rt rr = ok vm)
      (hpin : ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA callD Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace iv))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageMap lenD (cslotAddrA cte) bB callD bD bF bufD ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok (.extVSpace iv), σ) ∈ D.1 ∧
          (([] : List Fl4SpecA64.Data), σ') ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1)
  | frameMapS2
      {x0 : U64}
      {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
      {dc : capability.Cap}
      {ex : Aeneas.Std.Array obj.Slot 3#usize}
      {s3 : S}
      {a3 : A}
      {callD : Bool}
      {lenD bufD : U64}
      {rr : capability.Rights}
      {bB bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hIpa : S2IpaE ar a)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hCn : ∃ pc, cte.1 = specPtr pc ∧ Z.th pc = some (.cnode cte.2.length))
      (fp rt asid va : U64)
      (sz : capability.FrameSize)
      (dev mp e : Bool)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
      (FP : FrPlA sz fp mp asid)
      (hemp : e = mp)
      (p1 asid1 va1 : U64)
      (mp1 : Bool)
      (h16 : asid1.val < 2 ^ 16)
      (hx0 : x0 ∈ OS)
      (hx0c : capA st s x0 = .Ept p1 0#u64 mp1 asid1 va1)
      (hrt : ept.root st s (.Ept p1 0#u64 mp1 asid1 va1) 1#u64 = ok (core.result.Result.Ok (p1, asid1)))
      (vaddr rightsMask vm attr : U64)
      (hvmRange : vm = capability.VM_KERNEL_ONLY ∨ vm = capability.VM_READ_ONLY ∨ vm = capability.VM_READ_WRITE)
      (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
      (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageMapAt (Z := Unit) cte (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va) (specPtr p1) (asidOfA asid1) vaddr.bv rightsMask.bv attr.bv)).run σ)
      (d : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s dc ex)
      (hres : ept.map_frame st ar s a p1 asid1 vaddr vm attr fp sz rt dev asid va (cslotAddrA cte) =
        ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hx : vspace.extra ex 0#usize = ok (some x0))
      (hlen : lenD ≥ 3#u64)
      (h0 : msg.syscall_arg st s (L.curW s) bufD 0#u64 = ok vaddr)
      (h1 : msg.syscall_arg st s (L.curW s) bufD 1#u64 = ok rightsMask)
      (h2 : msg.syscall_arg st s (L.curW s) bufD 2#u64 = ok attr)
      (hr : capability.Rights.from_word rightsMask = ok rr)
      (hvm : capability.mask_vm_rights rt rr = ok vm)
      (hpin : ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA callD Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace iv))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageMap lenD (cslotAddrA cte) bB callD bD bF bufD ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok (.extVSpace iv), σ) ∈ D.1 ∧
          (([] : List Fl4SpecA64.Data), σ') ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1)

  | frameDeriveSub
      {s3 : S}
      {a3 : A}
      {fp rt asid va : U64}
      {mp e : Bool}
      {bB bD bF : Bool}
      {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp .Large rt false mp e asid va)
      (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
      (length buf : U64)
      (call : Bool)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (args : List U64)
      (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (x0 : U64)
      (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
      (xSlot : Fl4SpecA64.CapRef)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
      (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
      (hD : D = (fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageDeriveSubframe) (args.map UScalar.bv) xSlot cte
        (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) exs).run σ)
      (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageDeriveSubframe length (cslotAddrA cte)
        (.Frame fp .Large rt false mp e asid va) call buf ex = ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hpin : ∀ iv, (.ok (.deriveSubframe iv), σ) ∈ D.1 →
        DecPinA call Z.th σ (cslotAddrA cte) (.invokeArchObject (.deriveSubframe iv))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageDeriveSubframe length (cslotAddrA cte) bB call bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (iv : Fl4SubframeInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok (.deriveSubframe iv), σ) ∈ D.1 ∧
          ((), σ') ∈ (Fl4SpecA64.performDeriveSubframe (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1)
  | ptMapHi
      {x0 : U64}
      {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
      {s3 : S}
      {ptr asid0 va0 : U64}
      {bB bC bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
      (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
      (hS2 : ptr ∉ S2PgE Z.X Z.T2)
      (hY : ptr ∉ Z.Y)
      (length buf : U64)
      (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hx : vspace.extra extra 0#usize = ok (some x0))
      (hlen : length ≥ 2#u64)
      (p1 asid1 : U64)
      (mp1 : Bool)
      (h16 : asid1.val < 2 ^ 16)
      (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
      (vaddr : U64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
      (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) vaddr.bv)).run σ)
      (hres : vspace.map_high_page_table st s (cslotAddrA cte) ptr (.HighVSpace p1 mp1 asid1) vaddr =
        ok (core.result.Result.Ok (), s3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace iv))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableMap length (cslotAddrA cte) bB bC bD bF buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok (.extVSpace iv), σ) ∈ D.1 ∧
          (([] : List Fl4SpecA64.Data), σ') ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1)


  | ptMapS2
      {x0 : U64}
      {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
      {s3 : S}
      {a3 : A}
      {ptr asid0 va0 : U64}
      {bB bC bD bF : Bool}
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (hIpa : S2IpaE ar a)
      (hIpa47 : s2IpaLimit.toNat < 2 ^ 47)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
      (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
      (hS2 : ptr ∉ S2PgE Z.X Z.T2)
      (hY : ptr ∉ Z.Y)
      (length buf : U64)
      (extra : Aeneas.Std.Array obj.Slot 3#usize)
      (hx : vspace.extra extra 0#usize = ok (some x0))
      (hlen : length ≥ 2#u64)
      (vp vasid vva : U64)
      (ha16 : vasid.val < 65536)
      (hx0c : capA st s x0 = .Ept vp 0#u64 true vasid vva)
      (vaddr : U64)
      (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
      (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) vaddr.bv)).run σ)
      (hrt : ept.root st s (.Ept vp 0#u64 true vasid vva) 1#u64 = ok (core.result.Result.Ok (vp, vasid)))
      (hres : ept.map_table st ar s a vp vasid vaddr ptr (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3))
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace iv))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableMap length (cslotAddrA cte) bB bC bD bF buf extra
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (.ok (.extVSpace iv), σ) ∈ D.1 ∧
          (([] : List Fl4SpecA64.Data), σ') ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1)


  | ptUnmapT2
      {bB bC bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (hIpa : S2IpaE ar a)
      (length buf : U64)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (ptr asid va : U64)
      (hpT : ptr ∈ Z.T2)
      (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
      (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
      (k : Fl4SpecA64.ExtRootKind)
      (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
      (hkR1 : k ≠ .stage1)
      (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
      -- [J] the unmapped table is named by no reachable valid descriptor that the unmap does not clear
      (hUniq : ∀ (s2 : S) (a2 : A),
        vspace.unmap_page_table st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a asid va ptr = ok (s2, a2) →
        ∀ w, S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ w →
          dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 0 = true →
          dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 1 = true →
          dTabA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) = ptr → L.mem s2 w = 0#u64)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.extVSpace (.tableUnmap k (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) bB bC bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)


  | ptUnmapT2Stale
      {bB bC bD bF : Bool}
      (K : ArchKeepsA ar AR)
      (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
      (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
      (hEO : ExtTabOffA (L := L) Z m s)
      (length buf : U64)
      (ex : Aeneas.Std.Array obj.Slot 3#usize)
      (cte : Fl4SpecA64.CslotPtr)
      (hab : AbsSlotA Z.th cte)
      (ptr asid va : U64)
      (hpT : ptr ∈ Z.T2)
      (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
      (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
      (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
      (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
      (hcov : SlotCov st OS s (cslotAddrA cte))
      (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
      (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hpin : DecPinA bC Z.th σ (cslotAddrA cte) (.invokeArchObject (.spec (.invokePageTable (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte))))) :
      VsScopeA AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte) bB bC bD bF buf ex
        (fun σ' => ∃ (x : Fl4SpecA64.Tcb),
          σ.kheap σ.curThread = some (.tcb x) ∧
          Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
          ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)

variable {st}

set_option maxHeartbeats 8000000 in
/-- **Every Vs arm in scope runs (its decode succeeds) and keeps the record.** -/
theorem VsScopeA.soundOk {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : VsScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa s a σ m lbl len slot blk call don fp buf
      extra Out) :
    DispPostOkA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  induction h with
  | @frameMapS1 s3 a3 fp asid0 va0 rt sz dev mp bB bD bF K hnvm cte hab hcap FP slbl hl length buf args hlen hargs call extra x0 hx0 exs hex hS1 hHi hdec hcov hext hSC hpin =>
    obtain ⟨x, ivp, σ3, Ac', hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.frameMapS1A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (K := K) (hnvm := hnvm) (cte := cte) (hab := hab) (hcap := hcap) (FP := FP) (slbl := slbl) (hl := hl) (length := length) (buf := buf) (args := args) (hlen := hlen) (hargs := hargs) (call := call) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := exs) (hex := hex) (hS1 := hS1) (hHi := hHi) (hdec := hdec) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a3, σ3, ?_, ⟨x, ivp, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev mp false asid0 va0) from (capAtA_eq (st := st) _ _).symm.trans hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev mp false asid0 va0 bB call bD bF buf extra).trans hdec
  | @frameUnmapS1 bB bD bF K hnvm hTO length buf call ex cte hab fp rt asid va sz dev h0 hcap hS1 hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.frameUnmapS1A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (h0 := h0) (hcap := hcap) (hS1 := hS1) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev true false asid va) from hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev true false asid va bB call bD bF buf ex).trans hdec1
  | @frameUnmapX bB bD bF K hnvm hTO hEO hIpa length buf call ex cte hab fp rt asid va sz dev isEpt h0 hcap k hkA hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.frameUnmapXA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (h0 := h0) (hcap := hcap) (k := k) (hkA := hkA) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev true isEpt asid va) from hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev true isEpt asid va bB call bD bF buf ex).trans hdec1
  | @frameUnmapZ bB bD bF hnvm length buf call ex cte hab fp rt va sz dev hcap hcov hext hSC hpin =>
    obtain ⟨x, s3, σ3, hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.frameUnmapZA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a, σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev true false 0#u64 va) from hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev true false 0#u64 va bB call bD bF buf ex).trans hdec1
  | @frameUnmapS2Z bB bD bF hnvm length buf call ex cte hab fp rt va sz dev hcap hcov hext hSC hpin =>
    obtain ⟨x, s3, σ3, hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.frameUnmapS2ZA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (va := va) (sz := sz) (dev := dev) (hcap := hcap) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a, σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev true true 0#u64 va) from hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev true true 0#u64 va bB call bD bF buf ex).trans hdec1
  | @frameUnmapU bB bD bF hnvm length buf call ex cte hab fp rt asid va sz dev isEpt hcap hcov hext hSC hpin hcs =>
    obtain ⟨x, s2, σ2, hc0, hdec1, hc2, J3, K3⟩ := JSyscallA.frameUnmapUA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (length := length) (buf := buf) (call := call) (ex := ex) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (isEpt := isEpt) (hcap := hcap) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s2, a, σ2, ?_, ⟨x, hc0, hc2⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev false isEpt asid va) from hcap]
    exact (decInv_frameA ar s a _ length _ fp sz rt dev false isEpt asid va bB call bD bF buf ex).trans hdec1
  | @ptMapS1 s3 a3 ptr asid0 va0 bB bC bD bF hnvm cte hab hcap UP hS2 hY slbl hl length buf args hlen hargs extra x0 hx0 exs hex hS1 hHi hdec hcov hext hSC hpin =>
    obtain ⟨x, ivp, σ3, Ac', Tb', Lv', nL, hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.ptMapS1A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (cte := cte) (hab := hab) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (slbl := slbl) (hl := hl) (length := length) (buf := buf) (args := args) (hlen := hlen) (hargs := hargs) (extra := extra) (x0 := x0) (hx0 := hx0) (exs := exs) (hex := hex) (hS1 := hS1) (hHi := hHi) (hdec := hdec) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a3, σ3, ?_, ⟨x, ivp, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr false asid0 va0) from (capAtA_eq (st := st) _ _).symm.trans hcap]
    exact (decInv_ptA ar s a _ length _ ptr false asid0 va0 bB bC bD bF buf extra).trans hdec
  | @ptUnmapS1 bB bC bD bF K hnvm hTO hEO length buf ex cte hab ptr asid va hpS hcap hf hno hS1 hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.ptUnmapS1A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (hno := hno) (hS1 := hS1) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr true asid va) from hcap]
    exact (decInv_ptA ar s a _ length _ ptr true asid va bB bC bD bF buf ex).trans hdec1
  | @ptUnmapX bB bC bD bF K hnvm hTO hEO hIpa length buf ex cte hab ptr asid va hpS hcap hf hno k hkR hkR1 hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.ptUnmapXA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpS := hpS) (hcap := hcap) (hf := hf) (hno := hno) (k := k) (hkR := hkR) (hkR1 := hkR1) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr true asid va) from hcap]
    exact (decInv_ptA ar s a _ length _ ptr true asid va bB bC bD bF buf ex).trans hdec1
  | @ptUnmapU bB bC bD bF hnvm length buf ex cte hab ptr asid va hcap hf hcov hext hSC hpin =>
    obtain ⟨x, s2, σ2, hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.ptUnmapUA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hcap := hcap) (hf := hf) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s2, a, σ2, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr false asid va) from hcap]
    exact (decInv_ptA ar s a _ length _ ptr false asid va bB bC bD bF buf ex).trans hdec1
  | @asidAssign hnvm cte hab p base hpool length buf block call cd fp ex dst hd0 hex k root oldAsid oldVa hcap htab hp0 i hsearch hfull hcov hext hSC hpin =>
    obtain ⟨x, s3, σ3, Ac', Tb', Lv', hc0, hc1, hdec1, hc3, hc4, J3, K3⟩ := JSyscallA.asidAssignA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (cte := cte) (hab := hab) (p := p) (base := base) (hpool := hpool) (length := length) (buf := buf) (block := block) (call := call) (cd := cd) (fp := fp) (ex := ex) (dst := dst) (hd := hd0) (hex := hex) (k := k) (root := root) (oldAsid := oldAsid) (oldVa := oldVa) (hcap := hcap) (htab := htab) (hp0 := hp0) (i := i) (hsearch := hsearch) (hfull := hfull) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a, σ3, ?_, ⟨x, hc0, hc1, hc3, hc4⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = .AsidPool p base from hpool]
    exact hdec1
  | @asidMakePool hnN hT hYAs hcO h1 hCs hn hnvm cte hab hcteC hcov ex hext hSC parent dest frame fi i base hAp hAd hdc hCp hCd hdr length buf block call cd fp hx0 hx1 hlen2 a0 a1 ha0 ha1 hpa hcp hnc hiOk hi hfree hbaseOk hbase hlt hcd hpin =>
    haveI : Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes) := ⟨hnN⟩
    obtain ⟨x, s3, σ3, Zn, Ac', hc0, hc1, hdec1, hc3, hBK, hZn, J3⟩ := JSyscallA.asidMakePoolA hPl J hT hYAs hcO h1 hCs hn
      hnvm cte hab hcteC hcov hext hSC hAp hAd hdc hCp hCd hdr length buf block call cd fp hx0 hx1 hlen2 ha0 ha1 hpa hcp hnc
      hiOk hi hfree hbaseOk hbase hlt hcd
    refine ⟨s3, a, σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 hBK.cur,
      A64RelS3.ofJg (dropMA_growA _ m) J3 (BodyOKA.ofGrow (dropMA_growA _ m) (Sched.BodyOKA.ofKeep J hc0 hBK))
        (by rw [hZn]; rfl)⟩
    rw [hcteC]
    exact hdec1
  | @frameMapHi x0 D dc ex s3 a3 callD lenD bufD rr bB bD bF K hnvm hTO hEO cte hab fp rt asid va sz dev mp hcap FP p1 asid1 mp1 h16 hx0 hx0c vaddr rightsMask vm attr hvmEq hD d hres hcov hext hSC hx hlen h0 h1 h2 hr hvm hpin =>
    obtain ⟨x, iv, σ3, Ac', hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.frameMapHiA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (callD := callD) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (cte := cte) (hab := hab) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (mp := mp) (hcap := hcap) (FP := FP) (p1 := p1) (asid1 := asid1) (mp1 := mp1) (h16 := h16) (hx0 := hx0) (hx0c := hx0c) (vaddr := vaddr) (rightsMask := rightsMask) (vm := vm) (attr := attr) (hvmEq := hvmEq) (hD := hD) (d := d) (hres := hres) (hcov := hcov) (hext := hext) (hSC := hSC) (hx := hx) (hlen := hlen) (h0 := h0) (h1 := h1) (h2 := h2) (hr := hr) (hvm := hvm)
    refine ⟨s3, a3, σ3, ?_, ⟨x, iv, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev mp false asid va) from (capAtA_eq (st := st) _ _).symm.trans hcap,
      decInv_frameA ar s a _ lenD _ fp sz rt dev mp false asid va bB callD bD bF bufD ex,
      decFrame_hiA hx hlen h0 h1 h2 hr hvm (by rw [capA_eq, hx0c])]
    exact hres
  | @frameDeriveSub s3 a3 fp rt asid va mp e bB bD bF D hnvm cte hab hcap hcO length buf call ex args hlen hargs x0 hx0 xSlot exs hex hD hdec hcov hext hpin =>
    obtain ⟨x, iv, σ3, G2, ha3, hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.frameDeriveSubA (J := J) hA hPl hnvm cte hab fp rt asid va mp e hcap hcov hcO length buf call ex hext args hlen hargs x0 hx0 xSlot exs hex hdec
    subst ha3
    refine ⟨s3, _, σ3, ?_, ⟨x, iv, hc0, hc1, by rw [hD, hc2]; exact Set.mem_singleton _, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp .Large rt false mp e asid va) from (capAtA_eq (st := st) _ _).symm.trans hcap,
      decInv_frameA ar s a _ length _ fp .Large rt false mp e asid va bB call bD bF buf ex]
    exact hdec
  | @ptMapHi x0 D s3 ptr asid0 va0 bB bC bD bF hnvm hTO hEO cte hab hcap UP hS2 hY length buf extra hx hlen p1 asid1 mp1 h16 hx0c vaddr h0 hD hres hcov hext hSC hpin =>
    obtain ⟨x, iv, σ3, Ac', Tb', Lv', nL, hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.ptMapHiA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (cte := cte) (hab := hab) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (length := length) (buf := buf) (extra := extra) (x0 := x0) (hx := hx) (hlen := hlen) (p1 := p1) (asid1 := asid1) (mp1 := mp1) (h16 := h16) (hx0c := hx0c) (vaddr := vaddr) (h0 := h0) (hD := hD) (hres := hres) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a, σ3, ?_, ⟨x, iv, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr false asid0 va0) from (capAtA_eq (st := st) _ _).symm.trans hcap]
    refine (decInv_ptA ar s a _ length _ ptr false asid0 va0 bB bC bD bF buf extra).trans ?_
    rw [decPt_hiA hx hlen h0 (by rw [capA_eq, hx0c]), hres]
    first | (simp only [bind_ok]; done) | (simp only [bind_ok]; rfl) | simp [bind_ok]

  | @ptMapS2 x0 D s3 a3 ptr asid0 va0 bB bC bD bF hnvm hTO hEO hIpa hIpa47 cte hab hcap UP hS2 hY length buf extra hx hlen vp vasid vva ha16 hx0c vaddr h0 hD hrt hres hcov hext hSC hpin =>
    obtain ⟨x, iv, σ3, Ac', Tb', Lv', nS, hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.ptMapS2A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (hIpa47 := hIpa47) (cte := cte) (hab := hab) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (length := length) (buf := buf) (extra := extra) (x0 := x0) (hx := hx) (hlen := hlen) (vp := vp) (vasid := vasid) (vva := vva) (ha16 := ha16) (hx0c := hx0c) (vaddr := vaddr) (h0 := h0) (hD := hD) (hrt := hrt) (hres := hres) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a3, σ3, ?_, ⟨x, iv, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr false asid0 va0) from (capAtA_eq (st := st) _ _).symm.trans hcap]
    refine (decInv_ptA ar s a _ length _ ptr false asid0 va0 bB bC bD bF buf extra).trans ?_
    rw [decPt_s2A hx hlen h0 (by rw [capA_eq, hx0c]) hrt, hres]

  | @frameMapS2 x0 D dc ex s3 a3 callD lenD bufD rr bB bD bF K hIpa hnvm hTO hEO cte hab hCn fp rt asid va sz dev mp e hcap FP hemp p1 asid1 va1 mp1 h16 hx0 hx0c hrt vaddr rightsMask vm attr hvmRange hvmEq hD d hres hcov hext hSC hx hlen h0 h1 h2 hr hvm hpin =>
    obtain ⟨x, iv, σ3, Ac', hc0, hc1, hc2, hc3, J3, K3⟩ := JSyscallA.frameMapS2A (J := J) (callD := callD) (hA := hA) (hM := hM) (hPl := hPl) (hIpa := hIpa) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (cte := cte) (hab := hab) (hCn := hCn) (fp := fp) (rt := rt) (asid := asid) (va := va) (sz := sz) (dev := dev) (mp := mp) (e := e) (hcap := hcap) (FP := FP) (hemp := hemp) (p1 := p1) (asid1 := asid1) (va1 := va1) (mp1 := mp1) (h16 := h16) (hx0 := hx0) (hx0c := hx0c) (hrt := hrt) (vaddr := vaddr) (rightsMask := rightsMask) (vm := vm) (attr := attr) (hvmRange := hvmRange) (hvmEq := hvmEq) (hD := hD) (d := d) (hres := hres) (hcov := hcov) (hext := hext) (hSC := hSC) (hx := hx) (hlen := hlen) (h0 := h0) (h1 := h1) (h2 := h2) (hr := hr) (hvm := hvm)
    refine ⟨s3, a3, σ3, ?_, ⟨x, iv, hc0, hc1, hc2, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.Frame fp sz rt dev mp e asid va) from (capAtA_eq (st := st) _ _).symm.trans hcap,
      decInv_frameA ar s a _ lenD _ fp sz rt dev mp e asid va bB callD bD bF bufD ex,
      decFrame_s2A hx hlen h0 h1 h2 hr hvm (by rw [capA_eq, hx0c]) hrt (fun hz => hemp.trans (FP.mz.2 hz))]
    exact hres

  | @ptUnmapT2 bB bC bD bF K hnvm hTO hEO hIpa length buf ex cte hab ptr asid va hpT hcap hf k hkR hkR1 hno hUniq hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.ptUnmapT2A (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hIpa := hIpa) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpT := hpT) (hcap := hcap) (hf := hf) (k := k) (hkR := hkR) (hkR1 := hkR1) (hno := hno) (hUniq := hUniq) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr true asid va) from hcap]
    exact (decInv_ptA ar s a _ length _ ptr true asid va bB bC bD bF buf ex).trans hdec1
  | @ptUnmapT2Stale bB bC bD bF K hnvm hTO hEO length buf ex cte hab ptr asid va hpT hcap hf hno hS1 hcov hext hSC hpin =>
    obtain ⟨x, s3, a', σ3, Ac', hc0, hc1, hdec1, hc3, J3, K3⟩ := JSyscallA.ptUnmapT2StaleA (J := J) (hA := hA) (hM := hM) (hPl := hPl) (hfm := hfm) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpT := hpT) (hcap := hcap) (hf := hf) (hno := hno) (hS1 := hS1) (hcov := hcov) (hext := hext) (hSC := hSC)
    refine ⟨s3, a', σ3, ?_, ⟨x, hc0, hc1, hc3⟩, curW_keptA J.toJStage3A J3 K3.cur, A64RelS3.ofJ J3 (Sched.BodyOKA.ofKeep J hc0 K3)⟩
    rw [show capA st s (cslotAddrA cte) = (.PageTable ptr true asid va) from hcap]
    exact (decInv_ptA ar s a _ length _ ptr true asid va bB bC bD bF buf ex).trans hdec1

/-- **Every Vs arm in scope runs and keeps the record.** -/
theorem VsScopeA.sound {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : VsScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa s a σ m lbl len slot blk call don fp buf
      extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out :=
  (VsScopeA.soundOk hA hM hPl J hfm h).post

end

end

end Fl4ProofsA64.P3
