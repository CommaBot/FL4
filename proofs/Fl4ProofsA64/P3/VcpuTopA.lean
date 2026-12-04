/-
P3 (aarch64, A64-P3 S4 W4): **Unified VCPU invocation dispatcher (`vcpu.decode`) refinement**
across all 8 VCPU labels on `VcpuTopPostA`:
- Label 60 (`ARMVCPUSetTCB`) → `vcpu_set_tcb_jA` (`VcpuSetTcbJA`)
- Label 61 (`ARMVCPUInjectIRQ`) → `vcpu_inject_irq_jA` (`VcpuRegJA`)
- Label 62 (`ARMVCPUReadReg`) → `vcpu_read_reg_jA` (`VcpuRegJA`)
- Label 63 (`ARMVCPUWriteReg`) → `vcpu_write_reg_jA` (`VcpuRegJA`)
- Label 64 (`ARMVCPUAckVPPI`) → `vcpu_ack_vppi_jA` (`VcpuRegJA`)
- Label 67 (`ARMVCPUReadState`) → `vcpu_read_state_jA` (`VcpuXferJA`)
- Label 68 (`ARMVCPUWriteState`) → `vcpu_write_state_jA` (`VcpuXferJA`)
- Label 69 (`ARMVCPURun`) → `vcpu_run_jA` (`VcpuRunJA`)
- Any other label → `IllegalOperation`

No new named premise (unions the W2a/W2b/W3/W4 premises).
-/
import Fl4ProofsA64.P3.VcpuSetTcbJA
import Fl4ProofsA64.P3.VcpuRunJA
import Fl4ProofsA64.P3.VcpuExitJA
import Fl4ProofsA64.P3.VcpuXferJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section vcpu_top
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem fl4LabelOf_vcpu_eqA :
    fl4LabelOf fl4_abi.label.ARMVCPUSetTCB.bv = .spec (.archInvocationLabel .armVCPUSetTCB) ∧
    fl4LabelOf fl4_abi.label.ARMVCPUInjectIRQ.bv = .spec (.archInvocationLabel .armVCPUInjectIRQ) ∧
    fl4LabelOf fl4_abi.label.ARMVCPUReadReg.bv = .spec (.archInvocationLabel .armVCPUReadReg) ∧
    fl4LabelOf fl4_abi.label.ARMVCPUWriteReg.bv = .spec (.archInvocationLabel .armVCPUWriteReg) ∧
    fl4LabelOf fl4_abi.label.ARMVCPUAckVPPI.bv = .spec (.archInvocationLabel .armVCPUAckVPPI) ∧
    fl4LabelOf fl4_abi.label.ARMVCPUReadState.bv = .ext .armVCPUReadState ∧
    fl4LabelOf fl4_abi.label.ARMVCPUWriteState.bv = .ext .armVCPUWriteState ∧
    fl4LabelOf fl4_abi.label.ARMVCPURun.bv = .ext .armVCPURun := by
  refine ⟨by unfold fl4_abi.label.ARMVCPUSetTCB; decide,
          by unfold fl4_abi.label.ARMVCPUInjectIRQ; decide,
          by unfold fl4_abi.label.ARMVCPUReadReg; decide,
          by unfold fl4_abi.label.ARMVCPUWriteReg; decide,
          by unfold fl4_abi.label.ARMVCPUAckVPPI; decide,
          by unfold fl4_abi.label.ARMVCPUReadState; decide,
          by unfold fl4_abi.label.ARMVCPUWriteState; decide,
          by unfold fl4_abi.label.ARMVCPURun; decide⟩

private theorem invocationType_specLabelWordA (l : Fl4Label) :
    invocationType (specLabelWord l) = match l with
    | .spec il => il
    | .ext _ => .genInvocationLabel .invalidInvocation := by
  cases l with
  | ext _ =>
    unfold specLabelWord invocationType dataToNat; dsimp only; unfold unat
    rw [if_pos ⟨.genInvocationLabel .invalidInvocation, by decide⟩]; rfl
  | spec il =>
    unfold specLabelWord invocationType dataToNat; dsimp only; unfold unat
    have hlt : il.fromEnum < 2 ^ 64 := by
      cases il with
      | genInvocationLabel g => cases g <;> decide
      | archInvocationLabel a => cases a <;> decide
    have hnat : (BitVec.ofNat 64 il.fromEnum).toNat = il.fromEnum := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hnat, if_pos ⟨il, rfl⟩]
    cases il with
    | genInvocationLabel g => cases g <;> rfl
    | archInvocationLabel a => cases a <;> rfl

private theorem liftME_throw_errA {α β E : Type} (f : α → β) (e : E) (σ : State Unit) :
    (NonDetE.liftME f (NonDetE.throwError e : NonDetE (State Unit) E α)).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.liftME NonDetE.throwError ExceptT.run
  change ((NonDet.pure (Except.error e) >>= _) σ) = _
  rw [nd_bind_oneSc (m := NonDet.pure (Except.error e)) rfl]; rfl

private theorem fl4LabelOf_other_vcpu_illegalA (lbl : U64)
    (h60 : lbl ≠ fl4_abi.label.ARMVCPUSetTCB)
    (h61 : lbl ≠ fl4_abi.label.ARMVCPUInjectIRQ)
    (h62 : lbl ≠ fl4_abi.label.ARMVCPUReadReg)
    (h63 : lbl ≠ fl4_abi.label.ARMVCPUWriteReg)
    (h64 : lbl ≠ fl4_abi.label.ARMVCPUAckVPPI)
    (h67 : lbl ≠ fl4_abi.label.ARMVCPUReadState)
    (h68 : lbl ≠ fl4_abi.label.ARMVCPUWriteState)
    (h69 : lbl ≠ fl4_abi.label.ARMVCPURun)
    (call : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr) (vc : ObjRef)
    (extras : List (Cap × CslotPtr)) (σ : State Unit) :
    (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) args xSlot cte (.vcpuCap vc) extras).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  have hval_ne : lbl.val ≠ 60 ∧ lbl.val ≠ 61 ∧ lbl.val ≠ 62 ∧ lbl.val ≠ 63 ∧
      lbl.val ≠ 64 ∧ lbl.val ≠ 67 ∧ lbl.val ≠ 68 ∧ lbl.val ≠ 69 := by
    refine ⟨fun h => h60 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUSetTCB; exact h)),
            fun h => h61 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUInjectIRQ; exact h)),
            fun h => h62 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUReadReg; exact h)),
            fun h => h63 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUWriteReg; exact h)),
            fun h => h64 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUAckVPPI; exact h)),
            fun h => h67 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUReadState; exact h)),
            fun h => h68 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPUWriteState; exact h)),
            fun h => h69 (UScalar.eq_of_val_eq (by unfold fl4_abi.label.ARMVCPURun; exact h))⟩
  have hlbl_lt64 : lbl.val < 2 ^ 64 := lbl.hBounds
  have hlbl_bv : lbl.bv = BitVec.ofNat 64 lbl.val := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlbl_lt64]; rfl
  have hcheck :
      let l := fl4LabelOf lbl.bv
      l ≠ .ext .armVCPUReadState ∧ l ≠ .ext .armVCPUWriteState ∧ l ≠ .ext .armVCPURun ∧
      l ≠ .spec (.archInvocationLabel .armVCPUReadReg) ∧ l ≠ .spec (.archInvocationLabel .armVCPUWriteReg) ∧
      l ≠ .spec (.archInvocationLabel .armVCPUInjectIRQ) ∧ l ≠ .spec (.archInvocationLabel .armVCPUAckVPPI) ∧
      l ≠ .spec (.archInvocationLabel .armVCPUSetTCB) := by
    rw [hlbl_bv]
    by_cases hlt : lbl.val < 74
    · have : lbl.val = 0 ∨ lbl.val = 1 ∨ lbl.val = 2 ∨ lbl.val = 3 ∨ lbl.val = 4 ∨ lbl.val = 5 ∨ lbl.val = 6 ∨ lbl.val = 7 ∨ lbl.val = 8 ∨ lbl.val = 9 ∨
             lbl.val = 10 ∨ lbl.val = 11 ∨ lbl.val = 12 ∨ lbl.val = 13 ∨ lbl.val = 14 ∨ lbl.val = 15 ∨ lbl.val = 16 ∨ lbl.val = 17 ∨ lbl.val = 18 ∨ lbl.val = 19 ∨
             lbl.val = 20 ∨ lbl.val = 21 ∨ lbl.val = 22 ∨ lbl.val = 23 ∨ lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 ∨ lbl.val = 28 ∨ lbl.val = 29 ∨
             lbl.val = 30 ∨ lbl.val = 31 ∨ lbl.val = 32 ∨ lbl.val = 33 ∨ lbl.val = 34 ∨ lbl.val = 35 ∨ lbl.val = 36 ∨ lbl.val = 37 ∨ lbl.val = 38 ∨ lbl.val = 39 ∨
             lbl.val = 40 ∨ lbl.val = 41 ∨ lbl.val = 42 ∨ lbl.val = 43 ∨ lbl.val = 44 ∨ lbl.val = 45 ∨ lbl.val = 46 ∨ lbl.val = 47 ∨ lbl.val = 48 ∨ lbl.val = 49 ∨
             lbl.val = 50 ∨ lbl.val = 51 ∨ lbl.val = 52 ∨ lbl.val = 53 ∨ lbl.val = 54 ∨ lbl.val = 55 ∨ lbl.val = 56 ∨ lbl.val = 57 ∨ lbl.val = 58 ∨ lbl.val = 59 ∨
             lbl.val = 65 ∨ lbl.val = 66 ∨ lbl.val = 70 ∨ lbl.val = 71 ∨ lbl.val = 72 ∨ lbl.val = 73 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h <;> (rw [h]; decide)
    · have hinv : fl4LabelOf (BitVec.ofNat 64 lbl.val) = .spec (.genInvocationLabel .invalidInvocation) := by
        unfold fl4LabelOf
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlbl_lt64]
        have hget : fl4Numbering[lbl.val]? = none := List.getElem?_eq_none (by
          have : fl4Numbering.length = 74 := by decide
          omega)
        rw [hget]; rfl
      rw [hinv]; decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcheck
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8]
  unfold archDecodeInvocation decodeVcpuInvocation
  dsimp only
  rw [invocationType_specLabelWordA]
  cases hl : fl4LabelOf lbl.bv with
  | ext _ => dsimp only; exact liftME_throw_errA _ _ _
  | spec il =>
    cases il with
    | genInvocationLabel _ => dsimp only; exact liftME_throw_errA _ _ _
    | archInvocationLabel al =>
      cases al with
      | armVCPUSetTCB => exact absurd hl h8
      | armVCPUReadReg => exact absurd hl h4
      | armVCPUWriteReg => exact absurd hl h5
      | armVCPUInjectIRQ => exact absurd hl h6
      | armVCPUAckVPPI => exact absurd hl h7
      | _ => dsimp only; exact liftME_throw_errA _ _ _

set_option maxHeartbeats 800000 in
/-- **Unified VCPU invocation dispatcher (`vcpu.decode`) refinement on `VcpuTopPostA`**:
covers all 8 VCPU labels (`ARMVCPUSetTCB` 60, `ARMVCPUInjectIRQ` 61, `ARMVCPUReadReg` 62,
`ARMVCPUWriteReg` 63, `ARMVCPUAckVPPI` 64, `ARMVCPUReadState` 67, `ARMVCPUWriteState` 68,
`ARMVCPURun` 69) plus any illegal label against `fl4ArchDecodeInvocation`. -/
theorem decInv_vcpu_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb Ub : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : Fl4SpecA64.McState} {vc : U64}
    (C : VcpuDecCtxA (L := L) (ar := ar) AR Z H OS U Ac Pp Tb Ub Lv ia ie s a σ m vc)
    (hCar : CarryA Z (L.mem s) σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hVR : VcpuVmRootA st ar AR) (hS2R : VcpuStage2RootA st ar AR) (hAR : AR a Z.hw)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    (hR : TcbRegsRelA (L.mem s) σ Z.T)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hStall : ∀ t ∈ Z.T, ∀ s' a', smp.remote_tcb_stall st ar s' a' t = ok (s', a'))
    (hBufNotS2 : ∀ t ∈ Z.T, ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA t) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) ≠ 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr t ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA t))) ∧ stA t ≠ maxA (L.mem s (scA t)))
    (hCurNoRun : L.mem s (runVcpuA (L.curW s)) = 0#u64)
    (hCurNotIdle : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ L.curW s)
    (hCurSched : L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA (L.curW s))) ≠ 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr (L.curW s) ∉ σ.releaseQueue)
    (hSlotSt : ∀ t ∈ Z.T, ∀ y, SlotWA Z.th y → stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hOS_st : ∀ t ∈ Z.T, ∀ y ∈ OS, stA t ≠ y ∧ stA t ≠ wa y 8#u64 ∧ stA t ≠ wa y 16#u64 ∧ stA t ≠ wa y 24#u64)
    (hKs_st : ∀ t ∈ Z.T, ∀ o : U64, o.val < ksSizeA → stA t ≠ wa (L.ksb s) o)
    (hSc_st : ∀ t ∈ Z.T, ∀ c ∈ Z.C, stA t ≠ wa c 24#u64 ∧ stA t ≠ wa c 72#u64 ∧ stA t ≠ maxA c ∧ Aligned (maxA c))
    (hSc_reg : ∀ c ∈ Z.C, Endp.regA (L.curW s) layout.reg.FAULT_IP ≠ maxA c)
    (hVs_st : ∀ t ∈ Z.T, ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA t))
    (hExt_st : ∀ t ∈ Z.T, ¬ ExtFootE Z.X Z.Y Z.T2 (stA t))
    (hNtfn : ∀ xct, σ.kheap (specPtr (L.curW s)) = some (.tcb xct) →
      FinishNotificationA (st := st) s σ (L.curW s) xct ∧
      (∀ n, L.mem s (boundA (L.curW s)) = n → n ≠ 0#u64 →
        NtfnStateWordDisjA Z OS Ub (L.ksb s) n ∧ Aligned (ntfnBdA n) ∧
        (∀ b, (∃ i, i < 64 ∧ b = vcpuRegWA vc i) → b ≠ epTSA n ∧ b ≠ ntfnBdA n) ∧
        (∀ v_tcb ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa v_tcb K ≠ epTSA n ∧ wa v_tcb K ≠ ntfnBdA n) ∧
        (∀ b, VcPage Z.V b → b ≠ epTSA n ∧ b ≠ ntfnBdA n) ∧
        (∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → wa t K ≠ epTSA n ∧ wa t K ≠ ntfnBdA n)))
    (hvc_cap : ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu vc)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pl : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    {lbl length buf : U64} {args : List U64} {ex : Array obj.Slot 3#usize}
    {extras : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {xSlot : CapRef} {cte : CslotPtr}
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) (w : U64), args[i.val]? = some w → msg.syscall_arg st s (L.curW s) buf i = ok w)
    (hEx : ExtraOKA Z.th (L.mem s) ex extras)
    (hExSlot : extras ≠ [] → exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 0 ∈ OS)
    (hExNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (exAtA ex 0) ≠ .Frame p sz r d mp true asid va)
    (hExTcb : ∀ ptr, capAtA (L.mem s) (exAtA ex 0) = .Thread ptr →
      ptr ∈ Z.T ∧ ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ≠ ptr)
    (call : Bool) :
    vcpu.decode st ar s a lbl length vc call buf ex ⦃ res =>
      VcpuTopPostA (L := L) AR Z OS m call σ
        ((fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args.map UScalar.bv)
          xSlot cte (.vcpuCap (specPtr vc)) extras).run σ) s res ⦄ := by
  obtain ⟨hL60, hL61, hL62, hL63, hL64, hL67, hL68, hL69⟩ := fl4LabelOf_vcpu_eqA
  have hcurT : L.curW s ∈ Z.T := C.E.j.1.curT (L.cpu s) C.E.j.1.sch.cpuCs
  unfold vcpu.decode
  by_cases h60 : lbl = fl4_abi.label.ARMVCPUSetTCB
  · subst h60; rw [if_pos rfl]
    have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUSetTCB.bv)
        (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
        (decodeFl4VcpuSetTcb (specPtr vc) extras).run σ := by
      unfold fl4ArchDecodeInvocation decodeFl4VcpuSetTcb; rw [hL60]; dsimp only [archL]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
      rfl
    rw [hdec]
    exact vcpu_set_tcb_jA C hCar hP hAK hVR hAR hF hR hU hLD hUbUser hksTcb hSlotTcb hOS_tcb
      hStall hBufNotS2 hRunSched hSlotSt hOS_st hKs_st (fun t ht c hc => ⟨(hSc_st t ht c hc).1, (hSc_st t ht c hc).2.1⟩)
      hVs_st hExt_st hvc_cap Pl Y hrun hcur hvs hEx hExSlot hExTcb call
  · rw [if_neg h60]
    by_cases h61 : lbl = fl4_abi.label.ARMVCPUInjectIRQ
    · subst h61; rw [if_pos rfl]
      have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUInjectIRQ.bv)
          (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
          (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ := by
        unfold fl4ArchDecodeInvocation; rw [hL61]; simp [archL]
      rw [hdec]
      exact vcpu_inject_irq_jA hP hAK C Pl Y hrun hcur hvs length buf call args hlen hargs
    · rw [if_neg h61]
      by_cases h62 : lbl = fl4_abi.label.ARMVCPUReadReg
      · subst h62; rw [if_pos rfl]
        have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUReadReg.bv)
            (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
            (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ := by
          unfold fl4ArchDecodeInvocation; rw [hL62]; simp [archL]
        rw [hdec]
        exact vcpu_read_reg_jA hP hAK C RS hvcR Pl Y hrun hcur hvs length buf call args hlen hargs
      · rw [if_neg h62]
        by_cases h63 : lbl = fl4_abi.label.ARMVCPUWriteReg
        · subst h63; rw [if_pos rfl]
          have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUWriteReg.bv)
              (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
              (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ := by
            unfold fl4ArchDecodeInvocation; rw [hL63]; simp [archL]
          rw [hdec]
          exact vcpu_write_reg_jA hP hAK C Pl Y hrun hcur hvs length buf call args hlen hargs
        · rw [if_neg h63]
          by_cases h64 : lbl = fl4_abi.label.ARMVCPUAckVPPI
          · subst h64; rw [if_pos rfl]
            have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUAckVPPI.bv)
                (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
                (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuAckVppi (Z := Unit) (specPtr vc) (args.map UScalar.bv)).run σ := by
              unfold fl4ArchDecodeInvocation; rw [hL64]; simp [archL]
            rw [hdec]
            exact vcpu_ack_vppi_jA hAK C Pl Y hrun hcur hvs length buf call args hlen hargs
          · rw [if_neg h64]
            by_cases h67 : lbl = fl4_abi.label.ARMVCPUReadState
            · subst h67; rw [if_pos rfl]
              have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUReadState.bv)
                  (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
                  (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras true).run σ := by
                unfold fl4ArchDecodeInvocation; rw [hL67]; simp [archL]
              rw [hdec]
              exact vcpu_read_state_jA C hCar hP hAK hAR hF hR hU hUbUser hksTcb hSlotTcb
                Pl Y hrun hcur hvs hlen hargs hEx hExSlot hExNotS2 call
            · rw [if_neg h67]
              by_cases h68 : lbl = fl4_abi.label.ARMVCPUWriteState
              · subst h68; rw [if_pos rfl]
                have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPUWriteState.bv)
                    (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
                    (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuStateTransfer (Z := Unit) (specPtr vc) (args.map UScalar.bv) extras false).run σ := by
                  unfold fl4ArchDecodeInvocation; rw [hL68]; simp [archL]
                rw [hdec]
                exact vcpu_write_state_jA C hCar hP hAK hAR hF hR hU hUbUser hksTcb hSlotTcb
                  Pl Y hrun hcur hvs hlen hargs hEx hExSlot hExNotS2 call
              · rw [if_neg h68]
                by_cases h69 : lbl = fl4_abi.label.ARMVCPURun
                · subst h69; rw [if_pos rfl]
                  have hdec : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf fl4_abi.label.ARMVCPURun.bv)
                      (args.map UScalar.bv) xSlot cte (.vcpuCap (specPtr vc)) extras).run σ =
                      (NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuRun (Z := Unit) (specPtr vc) (args.map UScalar.bv) call).run σ := by
                    unfold fl4ArchDecodeInvocation; rw [hL69]; simp [archL]
                  rw [hdec]
                  exact vcpu_run_jA C hCar hP hAK hVR hS2R hAR hF hR hU hLD hUbUser hksTcb hSlotTcb hOS_tcb
                    hStall (hBufNotS2 _ hcurT) hCurNoRun hCurNotIdle hCurSched
                    (hSlotSt _ hcurT) (hOS_st _ hcurT) (hKs_st _ hcurT) (hSc_st _ hcurT) hSc_reg
                    (hVs_st _ hcurT) (hExt_st _ hcurT) hNtfn Pl Y hrun hcur hvs hlen hargs call
                · rw [if_neg h69]
                  unfold error.illegal; rw [bind_ok, WP.spec_ok]
                  dsimp only [VcpuTopPostA]
                  have hD := fl4LabelOf_other_vcpu_illegalA lbl h60 h61 h62 h63 h64 h67 h68 h69
                    call (args.map UScalar.bv) xSlot cte (specPtr vc) extras σ
                  exact ⟨rfl, hAR, .illegalOperation, hD, Or.inl trivial⟩

end vcpu_top

end
end Fl4ProofsA64.P3.Vcpu
