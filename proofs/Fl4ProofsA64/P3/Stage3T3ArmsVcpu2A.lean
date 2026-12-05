/-
P3 (aarch64, A64-P3 S4 VCPU Phase 2): **Syscall-level VCPU arms (`ReadState` 67, `SetTCB` 60,
`WriteState` 68, `Run` 69) and unified `JSyscallA.vcpuDecodeA`** (`JSyscallA → JStage3A`,
Plan B `hpin`-compatible).

Architecture (zero global `FrameMemRelA`, zero hand-rebuilt records):
* `vcpuReadStateA` (67): reuses `VcpuDelReadA.vcpu_read_state_to_frame_stage3TA` +
  `JStage3TA.toJA_vcpuA` + `JSyscallA.decodeFinA` (zero `FrameMemRelA`).
* `vcpuSetTcbA` (60): reuses `VcpuDelHookA.vcpu_unbind_stage3TA` + `vcpu_complete_run_stage3TA` +
  `VcpuDelStepsA.vcpu_cancel_run_stage3TA` + `JStage3TA.of_vcpuStepA` +
  `VcpuSetTcbJA.fl4SetTcb_rust_order_eqA` + `JStage3TA.toJA_vcpuA` (zero `FrameMemRelA`).
* `vcpuWriteStateA` (68) / `vcpuRunA` (69): slice-local input-agreement `FrameInputAgreeA`
  (`[scope limit]`, only when `mask ≠ 0`) + `JStage3TA.of_vcpuStepA` + `JStage3TA.toJA_vcpuA`.
-/
import Fl4ProofsA64.P3.Stage3VcpuBridgeA
import Fl4ProofsA64.P3.VcpuDelReadA
import Fl4ProofsA64.P3.VcpuDelHookA
import Fl4ProofsA64.P3.VcpuSetTcbJA
import Fl4ProofsA64.P3.VcpuXferWriteJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section arms2
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
variable {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
variable {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
variable {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem lift_ok2 {α : Type} (x : α) : lift x = ok x := rfl
private theorem okinj2 {α : Type} {x y : α} (h : ok x = ok y) : x = y := by
  have hx : ok x ⦃ fun z => z = x ⦄ := (WP.spec_ok x).2 rfl
  rw [h, WP.spec_ok] at hx; exact hx.symm

private theorem bind_ok_pair2 {α β γ : Type} {x : α} {y : β} {f : α × β → Result γ} :
    (do let (a, b) ← ok (x, y); f (a, b)) = f (x, y) := by rw [bind_ok]; rfl

private theorem u64_eq_of_bv_eq2 {x y : U64} (h : x.bv = y.bv) : x = y := by
  apply UScalar.eq_of_val_eq; exact congrArg BitVec.toNat h

private theorem wa_zero2 (x : U64) : wa x 0#u64 = x :=
  UScalar.eq_of_val_eq (by rw [wa_valm]; change (x.val + 0) % 2 ^ 64 = x.val; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt x.hBounds)

private theorem frameSize_bits_spec2 {sz : capability.FrameSize} {bits : U64}
    (hb : capability.FrameSize.bits sz = ok bits) :
    bits.val = Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) ∧ bits.val < 64 ∧
    (bits &&& 63#u64) = bits ∧
    (1#u64 <<< (bits &&& 63#u64)) = ok ⟨BitVec.ofNat 64 (2 ^ bits.val)⟩ := by
  cases sz <;> simp [capability.FrameSize.bits, frameSizeOfA, Fl4SpecA64.pageBitsForSize] at hb ⊢ <;>
    subst hb <;> refine ⟨rfl, by decide, by decide, ?_⟩ <;> rfl

/-- `[scope limit]` Slice-local input-agreement on the 128-word transfer window `[frame, frame + 1024)`.
Replaces global `FrameMemRelA` for `WriteState` (68) and `Run` (69, when `inMask ≠ 0`). -/
def FrameInputAgreeA (st : machine.Store S) [L : LawfulStore st]
    (s : S) (σ : Fl4SpecA64.State Unit) (frame : U64) : Prop :=
  ∀ k < 128, (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).bv =
    loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) k)

set_option maxHeartbeats 600000 in
/-- **Label 67 (`ARMVCPUReadState`)** at a syscall entry (`JSyscallA → JStage3A`, Plan B `hpin`,
zero `FrameMemRelA`). -/
theorem JSyscallA.vcpuReadStateA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {slot vc length buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Vcpu vc) (hvc : vc ∈ Z.V)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {mi : MessageInfo} {sl : CslotPtr} {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List U64}
    (hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer (args.map UScalar.bv))
    (hlbl : fl4LabelOf mi.miLabel = .ext .armVCPUReadState)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hex0 : ∀ s1, Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      ∃ c0 sl0, excaps[0]? = some (c0, sl0) ∧ CapRelA (capA st s s1) c0)
    (hNoS2 : ∀ s1 p sz r d mp ept asid va, Array.index_usize extra 0#usize = ok s1 →
      capA st s s1 = .Frame p sz r d mp ept asid va → ept = false)
    {s3 : S} {a3 : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUReadState length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (frame mask : U64) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv true (0, [])))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv true (0, [])))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have C := J.vcpuDecCtxA W hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUReadState, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ,
    fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUAckVPPI] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos trivial] at hdec
  unfold vcpu.decode_state_transfer at hdec
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen2] at hdec
  have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge2
  | cons offset rest1 =>
    cases hrest_eq : rest1 with
    | nil => simp [hargs_eq, hrest_eq] at hge2
    | cons mask rest2 =>
      have hlt0 : 0 < extra.val.length := by rw [extra.property]; decide
      have hs1_idx : Array.index_usize extra 0#usize = ok (extra.val[0]'hlt0) :=
        eq_of_spec_fd (Array.index_usize_spec extra 0#usize hlt0)
      set s1 := extra.val[0]'hlt0
      rw [hs1_idx, bind_ok] at hdec
      have hisn : obj.Slot.is_null s1 = ok (decide (s1 = 0#u64)) := by unfold obj.Slot.is_null; rfl
      rw [hisn, bind_ok] at hdec
      by_cases hs1_0 : s1 = 0#u64
      · simp [hs1_0, error.truncated, bind_ok] at hdec
      simp only [hs1_0, decide_false, Bool.false_eq_true, ↓reduceIte] at hdec
      have hs1_mem : s1 ∈ extra.val := List.getElem_mem hlt0
      have hs1_OS : s1 ∈ OS := hext s1 hs1_mem hs1_0
      obtain ⟨c0, sl0, hex0_eq, hcapRel0⟩ := hex0 s1 hs1_idx hs1_0
      rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok,
          hargs 0#u64 offset (by simp [hargs_eq]), bind_ok,
          hargs 1#u64 mask (by simp [hargs_eq, hrest_eq]), bind_ok] at hdec
      have hall : fl4_abi.consts.vcpu_state_mask.ALL = ok 63#u64 :=
        eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.ALL.spec
      rw [hall, bind_ok, lift_ok2, bind_ok, lift_ok2, bind_ok] at hdec
      by_cases hmask_bad : (mask &&& ~~~63#u64 != 0#u64) = true
      · rw [if_pos hmask_bad] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hmask_bad] at hdec
      have hmask_ok : mask.bv &&& ~~~smAll = 0 := by
        have h0 : mask &&& ~~~63#u64 = 0#u64 := by
          by_contra hne; exact hmask_bad (bne_iff_ne.2 hne)
        exact congrArg UScalar.bv h0
      have hcap_s1 : obj.Slot.cap st s1 s = ok (capA st s s1) := Fl4ProofsA64.P1.W7.R.ST.capA_eq s s1
      rw [hcap_s1, bind_ok] at hdec
      have hfr_ex : ∃ ptr sz rights is_dev mp ept asid va,
          capA st s s1 = .Frame ptr sz rights is_dev mp ept asid va := by
        cases hc : capA st s s1 <;> rw [hc] at hdec <;>
          first | (simp [error.invalid_cap, bind_ok] at hdec; done) | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      obtain ⟨ptr, sz, rights, is_dev, mp, ept, asid, va, hc_s1⟩ := hfr_ex
      rw [hc_s1] at hdec hcapRel0; dsimp only at hdec
      by_cases hdev : is_dev = true
      · rw [if_pos hdev] at hdec; simp [error.invalid_cap, bind_ok] at hdec
      have hdevF : is_dev = false := by cases is_dev <;> simp_all
      subst hdevF
      rw [if_neg (by decide)] at hdec
      by_cases hko : rights = capability.VM_KERNEL_ONLY
      · rw [if_pos hko] at hdec; simp [error.invalid_cap, bind_ok] at hdec
      rw [if_neg hko] at hdec
      by_cases hrw : (rights != capability.VM_READ_WRITE) = true
      · rw [if_pos hrw] at hdec; simp [error.invalid_cap, bind_ok] at hdec
      rw [if_neg hrw] at hdec
      have hrw_eq : rights = capability.VM_READ_WRITE := by
        by_contra hne; exact hrw (bne_iff_ne.2 hne)
      subst hrw_eq
      have hbits_ex : ∃ bits, capability.FrameSize.bits sz = ok bits := by
        cases sz <;> exact ⟨_, rfl⟩
      obtain ⟨bits, hbits⟩ := hbits_ex
      obtain ⟨hbits_sp, hbits_lt, hbits_and, hshl⟩ := frameSize_bits_spec2 hbits
      rw [hbits, bind_ok, lift_ok2, bind_ok, hshl, bind_ok, lift_ok2, bind_ok] at hdec
      by_cases hoff64 : (offset &&& 63#u64 != 0#u64) = true
      · rw [if_pos hoff64] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hoff64] at hdec
      have hoff64_eq : offset &&& 63#u64 = 0#u64 := by
        by_contra hne; exact hoff64 (bne_iff_ne.2 hne)
      set size1 : U64 := ⟨BitVec.ofNat 64 (2 ^ bits.val)⟩
      have hsize1_val : size1.val = 2 ^ bits.val := by
        show (BitVec.ofNat 64 (2 ^ bits.val)).toNat = 2 ^ bits.val
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbits_lt)
      by_cases hoff_ge : size1 ≤ offset
      · rw [if_pos hoff_ge] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hoff_ge] at hdec
      have hoff_lt : offset.val < 2 ^ bits.val := by
        have : ¬ size1.val ≤ offset.val := hoff_ge; omega
      have hsub : size1 - offset = ok ⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ := by
        change UScalar.sub size1 offset = _; unfold UScalar.sub
        rw [if_neg (Nat.not_lt.mpr (by omega : offset.val ≤ size1.val))]
        congr 1; apply UScalar.eq_of_val_eq; rw [hsize1_val]; rfl
      rw [hsub, bind_ok] at hdec
      have hsz_c : fl4_abi.consts.vcpu_state_mask.SIZE = 1024#u64 := by
        unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
      rw [hsz_c] at hdec
      by_cases hrem_lt : (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64) < 1024#u64
      · rw [if_pos hrem_lt] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hrem_lt] at hdec
      have hoff_sz : 2 ^ bits.val - offset.val ≥ 1024 := by
        have : ¬ (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64).val < 1024 := hrem_lt
        have hv : (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64).val = 2 ^ bits.val - offset.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by omega) hbits_lt; omega)
        omega
      rw [lift_ok2, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok] at hdec
      obtain ⟨g, hga, -⟩ := hP.gic a
      rw [hga, bind_ok] at hdec
      obtain ⟨⟨s1', a1⟩, hst_eq, hs1'_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
      dsimp only at hs1'_eq hAR1; rw [hs1'_eq] at hst_eq
      rw [hst_eq, bind_ok] at hdec
      change (do let s3 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
                 let s4 ← vcpu.read_state_to_frame st ar s3 a1 vc (wa ptr offset) mask
                 ok (core.result.Result.Ok (), s4, a1)) = ok (core.result.Result.Ok (), s3, a3) at hdec
      have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv =>
        ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb v hv _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
            rw [wa_zero2] at this; exact this.symm,
         by rw [stA_eq_wa]; exact (hpl.disj_tcb v hv _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
      obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
      obtain ⟨x, hkx, hst_ok, hsts_spec, J1, -, osk1, -⟩ :=
        J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
      rw [hst_ok, bind_ok] at hdec
      set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
      set σ1 := stUpdA σ σ.curThread x .restart
      have J1a : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s2 a1 σ1 m :=
        { J1 with j := ⟨{ J1.j.1 with ar := hAR1 }, J1.j.2⟩ }
      have hSAct1 : SActA σ1 := by
        refine ⟨fun u hu => J.sact.f1 u hu, ?_⟩
        refine ⟨{ x with tcbState := .restart }, ?_, Or.inr (Or.inl rfl)⟩
        unfold σ1 stUpdA setObjA; simp [Function.update]
      have hNoSw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := J.noSwitch
      have hcap_s2 : capA st s2 s1 = .Frame ptr sz capability.VM_READ_WRITE false mp ept asid va := by
        rw [osk1.capA hs1_OS, hc_s1]
      have hread := vcpu_read_state_to_frame_stage3TA (Clock := fun _ _ => True)
        (J1a.toTA hSAct1 hNoSw1) J1a.schedValid J1a.vcpuRec6A trivial (fun _ _ _ _ _ _ => trivial)
        hP hvc hs1_OS hcap_s2 hbits hoff64_eq hoff_lt hoff_sz mask
      obtain ⟨s4, hread_eq, σ3, hsp3, J3T, hSV3, R6_3, -, -, -, -, -, -, osk3, -, -, -, -⟩ := spec_ex_fd hread
      rw [hread_eq, bind_ok] at hdec
      obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj2 hdec)
      obtain ⟨-, _, sysl3, symL3, -, -, -⟩ :=
        J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
          (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
          hdec0 σ3 m
      have J3_fin : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
        have hZ_eq : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
        have h := J3T.toJA_vcpuA J1a hSV3 R6_3 osk3 sysl3 symL3
        rwa [hZ_eq] at h
      -- Spec decode pin for `ARMVCPUReadState`
      have heptF : ept = false := hNoS2 s1 ptr sz capability.VM_READ_WRITE false mp ept asid va hs1_idx hc_s1
      subst heptF
      have hc0_eq : c0 = .archObjectCap (.frameCap (specPtr ptr) vmReadWrite (frameSizeOfA sz) false (mapDataA mp asid va)) := by
        have h1 := hcapRel0.2.symm
        have hvm : vmRightsOfA capability.VM_READ_WRITE = vmReadWrite := by
          unfold vmRightsOfA capability.VM_READ_WRITE; simp
        simpa [absCapA, absFrameE, hvm] using h1
      have hframe_eq : stateWindow c0 offset.bv = some (some (specPtr (wa ptr offset))) := by
        rw [hc0_eq]; unfold stateWindow; dsimp only
        have h63 : (offset.bv &&& 63) = 0 := congrArg UScalar.bv hoff64_eq
        have hsp_add : specPtr (wa ptr offset) = specPtr ptr + offset.bv := by
          unfold specPtr; change (ptr.bv + offset.bv) + pptrShiftA = (ptr.bv + pptrShiftA) + offset.bv
          rw [BitVec.add_assoc, BitVec.add_comm offset.bv pptrShiftA, ← BitVec.add_assoc]
        have hsz_bv : ((1 : Word) <<< pageBitsForSize (frameSizeOfA sz)) = size1.bv := by
          rw [← hbits_sp]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, show (1 : Word).toNat = 1 from rfl, Nat.one_shiftLeft,
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbits_lt), ← hsize1_val]; rfl
        rw [hsz_bv]
        have hcond : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ size1.bv ∨ size1.bv - offset.bv < smSize) := by
          rintro (h | h | h)
          · exact h h63
          · exact hoff_ge h
          · have hsub_toNat : (size1.bv - offset.bv).toNat = 2 ^ bits.val - offset.val := by
              have hle : offset.bv.toNat ≤ size1.bv.toNat := by show offset.val ≤ size1.val; omega
              rw [BitVec.toNat_sub_of_le hle]; show size1.val - offset.val = _; omega
            have hlt : (size1.bv - offset.bv).toNat < (smSize : Word).toNat := h
            have hsm : (smSize : Word).toNat = 1024 := by unfold smSize; decide
            omega
        rw [if_neg hcond, ← hsp_add]
      have hfrd_eq : frameRightsDev c0 = some (vmReadWrite, false) := by
        rw [hc0_eq]; rfl
      have hargs2 : args = offset :: mask :: rest2 := by rw [hargs_eq, hrest_eq]
      have hfp2 : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer
          ((offset :: mask :: rest2).map UScalar.bv) := hargs2 ▸ hfp
      have hpin : VcpuDecPinA call Z.th σ slot
          (.invokeArchObject (.vcpu (.stateTransfer (specPtr vc) (specPtr (wa ptr offset)) mask.bv true (0, [])))) := by
        refine ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer,
          (offset :: mask :: rest2).map UScalar.bv, hfp2, fun cptr => fl4DecodeInvocation_vcpu_of_archA ?_⟩
        rw [hlbl]; unfold fl4ArchDecodeInvocation
        simp only [↓reduceIte, decodeVcpuStateTransfer, NonDetE.whenE, the]
        have hex_ne : excaps ≠ [] := fun h => by rw [h] at hex0_eq; cases hex0_eq
        simp only [List.map_cons, hex_ne, or_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, hmask_ok, ne_eq, not_true_eq_false]
        rw [if_neg (by simp), if_neg (by simp), hex0_eq]
        dsimp only; rw [hfrd_eq, hframe_eq]
        have hne_ko : vmReadWrite ≠ vmKernelOnly := fun h => by
          have hr : Fl4SpecA64.Rights.allowRead ∈ vmReadWrite := by simp [vmReadWrite]
          rw [h] at hr; simp [vmKernelOnly] at hr
        simp [NonDetE.liftME, NonDetE.returnOk, hne_ko]
      have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
          (.vcpu (.stateTransfer (specPtr vc) (specPtr (wa ptr offset)) mask.bv true (0, [])))).run σ1).1 := by
        unfold fl4ArchPerformInvocation fl4PerformVcpuInv
        simp only [↓reduceIte, NonDetE.liftE]
        have hfl : fl4VcpuFlush (Z := Unit) (specPtr vc) σ1 = ({((), σ1)}, False) := by
          unfold fl4VcpuFlush NonDet.when
          rw [nd_bind_oneSc (m := NonDet.gets _) rfl, J1a.curVcpuNone]; simp; rfl
        change (Except.ok [], σ3) ∈ (((fl4VcpuFlush (specPtr vc) >>=
          fun _ => fl4ReadStateToFrame (specPtr vc) (specPtr (wa ptr offset)) mask.bv >>=
            fun _ => pure ([] : List Data)) >>= fun r => pure (Except.ok r)) σ1).1
        rw [nd_bind_oneSc (by rw [nd_bind_oneSc hfl, nd_bind_oneSc hsp3]; rfl)]
        exact Set.mem_singleton _
      exact ⟨x, wa ptr offset, mask, σ3, hkx, hpin, hsts_spec, hperf, J3_fin⟩

/-! ### Label 60 (`ARMVCPUSetTCB`) on `JSyscallA → JStage3A` -/

/-- Upgrade `VcpuDelHookA.vcpu_unbind_stage3TA` from `fl4VcpuUnbind` to `fl4VcpuUnbindExt`
(zeroing `ownerCpu := 0` in spec when bound; concrete state is unchanged). -/
private theorem vcpu_unbind_ext_stage3TA
    {J7 : JSlotA S} [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z OS Bf s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) :
    vcpu.unbind st ar s a vc ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st { Z with hw := hw' } OS Bf res.1 σ' ∧
        L.mem res.1 vc = 0#u64 ∧
        L.mem res.1 (wa vc 24#u64) = 0#u64 ∧
        (L.mem s vc ≠ 0#u64 → L.mem res.1 (wa (L.mem s vc) 3664#u64) = 0#u64) ∧
        (∀ v ∈ Z.V, v ≠ vc → L.mem s v = 0#u64 → L.mem res.1 v = 0#u64) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ⦄ := by
  have hunb := vcpu_unbind_stage3TA (Clock := fun a _ => ∃ h, AR a h) J hSV R6 ⟨Z.hw, J.j.1.ar⟩
    (fun s' a' _ u ⟨h, har⟩ => WP.spec_mono (hVR.set_vm_root s' a' h u har) (fun _ ⟨_, h', har'⟩ => ⟨h', har'⟩))
    (fun a' _ v ⟨h, har⟩ => WP.spec_mono (hAK.vcpu_flush a' h v har) (fun _ har' => ⟨h, har'⟩))
    (fun a' _ v om ⟨h, har⟩ => WP.spec_mono (hAK.vcpu_flush_state a' h v om har) (fun _ har' => ⟨h, har'⟩))
    (fun _ _ _ hc _ _ => hc) hP hAK hVR hCs h1 hvc hvc_nz
  -- Evaluate `fl4VcpuEndRun (specPtr vc) σ` deterministically and show `ve.vcpuTcb = v0.vcpuTcb`.
  obtain ⟨v0, hkv0, hvt0, hrc0⟩ := J.j.2.1.obj vc hvc
  have hend : ∃ σe ve, fl4VcpuEndRun (Z := Unit) (specPtr vc) σ = ({((), σe)}, False) ∧
      σe.archState.armCurrentVcpu = none ∧
      σe.kheap (specPtr vc) = some (.archObj (.vcpu ve)) ∧ ve.vcpuTcb = v0.vcpuTcb ∧
      (∀ v ∈ Z.V, L.mem s v = 0#u64 → ∃ ve', σe.kheap (specPtr v) = some (.archObj (.vcpu ve')) ∧ ve'.vcpuTcb = none) ∧
      (∀ t ∈ Z.T, ∀ xt, σ.kheap (specPtr t) = some (.tcb xt) →
        ∃ xt', σe.kheap (specPtr t) = some (.tcb xt') ∧ xt'.tcbArch.tcbVcpu = xt.tcbArch.tcbVcpu) := by
    by_cases hrc_z : L.mem s (wa vc 24#u64) = 0#u64
    · have hrc_n : v0.vcpuExt.runCaller = none := by rw [hrc0, hrc_z]; rfl
      refine ⟨σ, v0, fl4VcpuEndRun_noneA hkv0 hrc_n, J.curVcpuNone, hkv0, rfl,
        fun v hv hvz => by
          obtain ⟨xv, hkv', hvt', -⟩ := J.j.2.1.obj v hv
          exact ⟨xv, hkv', by rw [hvt', hvz]; rfl⟩,
        fun _ _ xt hkt => ⟨xt, hkt, rfl⟩⟩
    · set rc := L.mem s (wa vc 24#u64)
      have hrcT : rc ∈ Z.T := (J.vcRun.vcpu vc hvc).resolve_left hrc_z
      obtain ⟨xrc, hkrc, -, -⟩ := J.j.2.1.tcb rc hrcT
      have hrc_s : v0.vcpuExt.runCaller = some (specPtr rc) := by
        rw [hrc0]; unfold optRefA; rw [if_neg hrc_z]
      by_cases hvm : xrc.tcbState = .ext .runningVM
      · have hcr := vcpu_complete_run_stage3TA (Clock := fun a _ => ∃ h, AR a h) J hSV R6 ⟨Z.hw, J.j.1.ar⟩
          (fun s' a' _ u ⟨h, har⟩ => WP.spec_mono (hVR.set_vm_root s' a' h u har) (fun _ ⟨_, h', har'⟩ => ⟨h', har'⟩))
          (fun a' _ v om ⟨h, har⟩ => WP.spec_mono (hAK.vcpu_flush_state a' h v om har) (fun _ har' => ⟨h, har'⟩))
          (fun _ _ _ hc _ _ => hc) hP hAK hVR hrcT
          (show fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word by
            unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl) 0#u64 0#u64 0#u64
        obtain ⟨res_c, -, hw_c, σe, hcr_eq, Je, -, -, -, -, -, -, -, hvc_eq, -, -, -, -, -, -, ht_pres, -⟩ := spec_ex_fd hcr
        obtain ⟨ve, hkve, hve_t, -⟩ := Je.j.2.1.obj vc hvc
        refine ⟨σe, ve, by rw [fl4VcpuEndRun_runningVmA hkv0 hkrc hrc_s hvm]; exact hcr_eq,
          Je.curVcpuNone, hkve, by rw [hve_t, hvc_eq vc hvc, ← hvt0],
          fun v hv hvz => by
            obtain ⟨ve', hkve', hve'_t, -⟩ := Je.j.2.1.obj v hv
            exact ⟨ve', hkve', by rw [hve'_t, hvc_eq v hv, hvz]; rfl⟩,
          fun t ht xt hkt => by
            obtain ⟨xt', hkt', htv, -⟩ := ht_pres t ht xt hkt
            exact ⟨xt', hkt', htv⟩⟩
      · have hne : specPtr rc ≠ specPtr vc := fun e => by rw [e, hkv0] at hkrc; cases hkrc
        refine ⟨_, { v0 with vcpuExt := { v0.vcpuExt with runCaller := none } },
          fl4VcpuEndRun_staleA hkv0 hkrc hrc_s hvm, J.curVcpuNone,
          by rw [updKSc_other _ hne.symm, updKSc_same], rfl,
          fun v hv hvz => ?_, fun t ht xt hkt => ?_⟩
        · obtain ⟨xv, hkv', hvt', -⟩ := J.j.2.1.obj v hv
          have hv0n : xv.vcpuTcb = none := by rw [hvt', hvz]; rfl
          have hne_rc : specPtr v ≠ specPtr rc := fun e => by rw [e, hkrc] at hkv'; cases hkv'
          by_cases hvv : v = vc
          · subst hvv; rw [hkv0] at hkv'; cases hkv'
            exact ⟨{ v0 with vcpuExt := { v0.vcpuExt with runCaller := none } },
              by rw [updKSc_other _ hne_rc, updKSc_same], hv0n⟩
          · exact ⟨xv, by rw [updKSc_other _ hne_rc, updKSc_other _ (fun e => hvv (specPtr_inj e))]; exact hkv', hv0n⟩
        · have hne_vc : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hkt; cases hkt
          by_cases htt : t = rc
          · subst htt; rw [hkrc] at hkt; cases hkt; exact ⟨_, updKSc_same _ _ _, rfl⟩
          · exact ⟨xt, by rw [updKSc_other _ (fun e => htt (specPtr_inj e)), updKSc_other _ hne_vc]; exact hkt, rfl⟩
  obtain ⟨σe, ve, hend_eq, hcur_e, hkve, hve_tcb, hve_z, hte_pres⟩ := hend
  refine WP.spec_mono hunb ?_
  rintro ⟨s', a'⟩ ⟨hw', σ', hsp, J', hSV', R6', -, -, -, hvc0, hrc0', hclr, hksb, hcpu, osk, -, -, -⟩
  have hkeep0 : ∀ v ∈ Z.V, v ≠ vc → L.mem s v = 0#u64 → L.mem s' v = 0#u64 := fun v hv hne hvz => by
    by_contra hnz
    obtain ⟨xv', hkv', hvt', -⟩ := J'.j.2.1.obj v hv
    obtain ⟨ve', hkve', hve'_n⟩ := hve_z v hv hvz
    unfold fl4VcpuUnbind at hsp
    rw [nd_bind_oneSc hend_eq, nd_bind_oneSc (getVcpu_eqA hkve), hve_tcb] at hsp
    by_cases hbd0 : L.mem s vc = 0#u64
    · have : v0.vcpuTcb = none := by rw [hvt0, hbd0]; rfl
      rw [this] at hsp; dsimp only at hsp
      cases (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj hsp).1)).2
      rw [hkve'] at hkv'; cases hkv'; rw [hvt'] at hve'_n; unfold optRefA at hve'_n; rw [if_neg hnz] at hve'_n; cases hve'_n
    · have hv0s : v0.vcpuTcb = some (specPtr (L.mem s vc)) := by rw [hvt0]; unfold optRefA; rw [if_neg hbd0]
      rw [hv0s] at hsp; dsimp only at hsp
      have htT := (J.vcRun.vtcb vc hvc).resolve_left hbd0
      obtain ⟨xt0, hkt0, htv0, -⟩ := J.j.2.1.tcb _ htT
      obtain ⟨xte, hkte, htve⟩ := hte_pres _ htT xt0 hkt0
      have htv_eq : xte.tcbArch.tcbVcpu = some (specPtr vc) := by
        rw [htve, htv0, R6.vcBack vc hvc hbd0]; unfold optRefA; rw [if_neg hvc_nz]
      have hdiss := dissociateVcpuTcb_eqA hcur_e hkve hkte (hve_tcb.trans hv0s) htv_eq
      rw [hdiss] at hsp
      cases (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj hsp).1)).2
      have hne_vc : specPtr v ≠ specPtr vc := fun e => hne (specPtr_inj e)
      have hne_t : specPtr v ≠ specPtr (L.mem s vc) := fun e => by rw [e, hkte] at hkve'; cases hkve'
      rw [updKSc_other _ hne_vc, updKSc_other _ hne_t, hkve'] at hkv'; cases hkv'
      rw [hvt'] at hve'_n; unfold optRefA at hve'_n; rw [if_neg hnz] at hve'_n; cases hve'_n
  by_cases hbound : L.mem s vc = 0#u64
  · have hv0_none : v0.vcpuTcb = none := by rw [hvt0, hbound]; rfl
    have hsp_ext : fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ')}, False) := by
      unfold fl4VcpuUnbind at hsp; unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hend_eq, nd_bind_oneSc (getVcpu_eqA hkve), hve_tcb, hv0_none] at hsp ⊢
      exact hsp
    exact ⟨hw', σ', hsp_ext, J', hSV', R6', hvc0, hrc0', hclr, hkeep0, hksb, hcpu, osk⟩
  · have hv0_some : v0.vcpuTcb = some (specPtr (L.mem s vc)) := by
      rw [hvt0]; unfold optRefA; rw [if_neg hbound]
    obtain ⟨v', hkv', hvt', hrc'⟩ := J'.j.2.1.obj vc hvc
    set v'' : Fl4SpecA64.Vcpu := { v' with vcpuExt := { v'.vcpuExt with ownerCpu := 0 } }
    set σ'' := updKSc σ' (specPtr vc) (.archObj (.vcpu v''))
    have hsp_ext : fl4VcpuUnbindExt (specPtr vc) σ = ({((), σ'')}, False) := by
      unfold fl4VcpuUnbind at hsp; unfold fl4VcpuUnbindExt
      rw [nd_bind_oneSc hend_eq, nd_bind_oneSc (getVcpu_eqA hkve), hve_tcb, hv0_some] at hsp ⊢
      dsimp only at hsp ⊢
      unfold fl4DissociateVcpuTcb
      rw [nd_bind_oneSc hsp]
      unfold fl4VcpuExtUpdate
      rw [nd_bind_oneSc (getVcpu_eqA hkv')]
      exact setVcpu_eqA hkv'
    have hHS : VcpuSpecStepA H σ' σ'' :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       fun p => by
         by_cases hp : p = specPtr vc
         · subst hp; exact Or.inr (Or.inr ⟨v', v'', hkv', updKSc_same _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩)
         · exact Or.inl (updKSc_other _ hp),
       fun _ hne => absurd rfl hne⟩
    have hw_refl : WritesIn st s' s' (VcpuWrNoStA st { Z with hw := hw' } OS s') :=
      ⟨rfl, rfl, fun _ _ _ => rfl⟩
    have hVcCore'' : VcpuCoreA (L := L) { Z with hw := hw' } s' σ'' := by
      refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, J'.j.2.1.cap⟩
      · by_cases hvp : v = vc
        · subst hvp; exact ⟨v'', updKSc_same _ _ _, hvt', hrc'⟩
        · obtain ⟨x, hkx, h1, h2⟩ := J'.j.2.1.obj v hv
          exact ⟨x, by rw [updKSc_other _ (fun e => hvp (specPtr_inj e))]; exact hkx, h1, h2⟩
      · by_cases hp : p = specPtr vc
        · subst hp; exact ⟨vc, hvc, rfl⟩
        · exact J'.j.2.1.back p x (by rwa [updKSc_other _ hp] at hkp)
      · obtain ⟨x, hkx, h1, h2⟩ := J'.j.2.1.tcb t ht
        have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv'] at hkx; cases hkx
        exact ⟨x, by rw [updKSc_other _ hne]; exact hkx, h1, h2⟩
    have hEpTcb'' : ∀ t ∈ Z.T, ∃ x, σ''.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') t x := fun t ht => by
      obtain ⟨x, hkx, hrel⟩ := J'.ep.tcb t ht
      have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv'] at hkx; cases hkx
      exact ⟨x, by rw [updKSc_other _ hne]; exact hkx, hrel⟩
    have hDeadVcpu'' : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ''.kheap (specPtr v) = some (.archObj (.vcpu x)) →
        x.vcpuTcb = none := fun v hv hd x hx => by
      by_cases hvp : v = vc
      · subst hvp; rw [updKSc_same] at hx; cases hx; exact J'.deadExt.vcpu v hv hd v' hkv'
      · exact J'.deadExt.vcpu v hv hd x (by rwa [updKSc_other _ (fun e => hvp (specPtr_inj e))] at hx)
    have J'' := JStage3TA.of_vcpuStepA J' R6' hw_refl hHS J'.j.1.ar (fun _ _ => rfl)
      hVcCore'' J'.vcRun J'.runVcpu hEpTcb'' J'.ep.buf hDeadVcpu'' J'.deadExt.tvcpu J'.deadExt.vcDeadRun J'.zombieNoVcpu
    have hSV'' := SchedValidA.of_vcpuStepA hSV' hHS
    have hSnap'' := VcpuStateSnapA.of_vcpuStepA J' R6'.snap hw_refl hHS fun v hv => by
      obtain ⟨x, hkx, -⟩ := J'.j.2.1.obj v hv
      exact (R6'.snap.snap v hv x hkx).2.2.2.2
    have hFrTh'' : FrThA st Z.th OS s' := R6'.frTh.keepA (fun _ _ => rfl) fun _ _ e => e
    have hUserFr'' : UserFrSpecA st OS s' σ'' :=
      R6'.userFr.keepA (fun _ _ => rfl) fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
    have hR6'' : VcpuRec6A st { Z with hw := hw' } OS Bf s' σ'' :=
      ⟨hSnap'', R6'.vcSym1, R6'.vcSym2, R6'.vcBack, R6'.runBack, R6'.vcOS, R6'.frOff, hUserFr'', hFrTh'', R6'.bfSpec⟩
    exact ⟨hw', σ'', hsp_ext, J'', hSV'', hR6'', hvc0, hrc0', hclr, hkeep0, hksb, hcpu, osk⟩

/-- Two-write association step (`vc + 0 := ptr`, `ptr + 3664 := vc`) lifted across `JStage3TA`
via `JStage3TA.of_vcpuStepA`. -/
private theorem vcpu_assoc_stage3TA
    {J7 : JSlotA S} [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z OS Bf s σ)
    {vc ptr : U64} (hvc : vc ∈ Z.V) (hptr : ptr ∈ Z.T)
    (hvc_nz_all : ∀ v ∈ Z.V, v ≠ 0#u64) (ht_nz_all : ∀ t ∈ Z.T, t ≠ 0#u64)
    (hvc_live : ¬ DeadA st OS .vcpu s vc) (hptr_live : ¬ DeadA st OS .tcb s ptr)
    (hptr_nzomb : ∀ u ∈ OS, ∀ num, capA st s u ≠ .Zombie ptr capability.ZOMBIE_TCB num)
    (hptr_not_idle : ∀ c < n, specPtr ptr ≠ m.idleThreadOf c)
    (hvc_unb : L.mem s vc = 0#u64) (hptr_unb : L.mem s (wa ptr 3664#u64) = 0#u64)
    (hptr_norun : L.mem s (runVcpuA ptr) = 0#u64) :
    ∃ σ' : Fl4SpecA64.State Unit,
      (do
        archThreadSet (Z := Unit) (fun atcb => { atcb with tcbVcpu := some (specPtr vc) }) (specPtr ptr)
        vcpuUpdate (Z := Unit) (specPtr vc) fun v => { v with vcpuTcb := some (specPtr ptr) }
        pure ([] : List Data)) σ = ({([], σ')}, False) ∧
      let s' := L.wr (L.wr s vc ptr) (wa ptr 3664#u64) vc
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
      SchedValidA σ' ∧
      VcpuRec6A st Z OS Bf s' σ' ∧
      OSKeep st OS s s' := by
  have hvc_nz : vc ≠ 0#u64 := hvc_nz_all vc hvc
  have hptr_nz : ptr ≠ 0#u64 := ht_nz_all ptr hptr
  obtain ⟨v0, hkv0, hvt0, hrc0⟩ := J.j.2.1.obj vc hvc
  obtain ⟨xt0, hkt0, htv0, htr0⟩ := J.j.2.1.tcb ptr hptr
  have hne_pt_vc : specPtr ptr ≠ specPtr vc := fun e => by rw [e, hkv0] at hkt0; cases hkt0
  set xt1 : Fl4SpecA64.Tcb := { xt0 with tcbArch := { xt0.tcbArch with tcbVcpu := some (specPtr vc) } }
  set v1 : Fl4SpecA64.Vcpu := { v0 with vcpuTcb := some (specPtr ptr) }
  set σ1 := updKSc σ (specPtr ptr) (.tcb xt1)
  set σ' := updKSc σ1 (specPtr vc) (.archObj (.vcpu v1))
  have hsp : (do
      archThreadSet (Z := Unit) (fun atcb => { atcb with tcbVcpu := some (specPtr vc) }) (specPtr ptr)
      vcpuUpdate (Z := Unit) (specPtr vc) fun v => { v with vcpuTcb := some (specPtr ptr) }
      pure ([] : List Data)) σ = ({([], σ')}, False) := by
    have h1 : archThreadSet (Z := Unit) (fun atcb => { atcb with tcbVcpu := some (specPtr vc) }) (specPtr ptr) σ =
        ({((), σ1)}, False) := archThreadSet_eqA _ hkt0
    have hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v0)) := by
      rw [updKSc_other _ hne_pt_vc.symm]; exact hkv0
    have h2 : vcpuUpdate (Z := Unit) (specPtr vc) (fun v => { v with vcpuTcb := some (specPtr ptr) }) σ1 =
        ({((), σ')}, False) := by
      unfold vcpuUpdate; rw [nd_bind_oneSc (getVcpu_eqA hkv1)]; exact setVcpu_eqA hkv1
    rw [nd_bind_oneSc h1, nd_bind_oneSc h2]; rfl
  set s1 := L.wr s vc ptr
  set s' := L.wr s1 (wa ptr 3664#u64) vc
  obtain ⟨_, _, -, arm, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hvc_al : Aligned vc := by
    have hH := arm.vh vc hvc; have hal := J.ent.heap.align vc _ hH
    simp only [HKind.bits] at hal; show vc.val % 8 = 0; omega
  have hptr_al3664 : Aligned (wa ptr 3664#u64) :=
    field_aligned (J.sq.tcbs ptr (J.tcbs ▸ hptr)) (by decide) (by decide)
  have hdisj_vt : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → ∀ t ∈ Z.T, ∀ k : U64, k.val < 4096 →
      wa v o ≠ wa t k := fun v hv o ho t ht k hk => by
    have hH1 := arm.vh v hv; have hH2 : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hfit1 := J.ent.heap.fits v _ hH1; have hfit2 := J.ent.heap.fits t _ hH2
    simp only [HKind.bits] at hfit1 hfit2
    have hne : v ≠ t := fun e => by subst e; rw [hH1] at hH2; cases hH2
    have hdisj := J.ent.heap.disj v _ t _ hH1 hH2 hne
    simp only [HKind.bits] at hdisj
    intro heq
    have e1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (wa t k).val = t.val + k.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg UScalar.val heq; rw [e1, e2] at hval; omega
  have hne_addr : vc ≠ wa ptr 3664#u64 := by
    have := hdisj_vt vc hvc 0#u64 (by decide) ptr hptr 3664#u64 (by decide)
    rwa [wa_zero2] at this
  have hw : WritesIn st s s' (VcpuWrNoStA st Z OS s) := by
    refine ⟨by simp [s', s1], by simp [s', s1], fun b hbal hne => ?_⟩
    have hnb1 : b ≠ wa ptr 3664#u64 := fun e => hne (Or.inr (Or.inl ⟨ptr, hptr, 3664#u64, by decide, Or.inr (Or.inl rfl), e⟩))
    have hnb2 : b ≠ vc := fun e => hne (Or.inl ⟨vc, hvc, Or.inl e⟩)
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 hbal (fun e => hnb1 (UScalar.eq_of_val_eq e.symm)),
        L.mem_wr_ne hvc_al hbal (fun e => hnb2 (UScalar.eq_of_val_eq e.symm))]
  have hxt_not_idle : xt0.tcbState ≠ .idleThreadState := fun hi => by
    obtain ⟨c, hc, heq⟩ := J.sinv.onlyIdle (specPtr ptr) xt0 hkt0 hi
    exact hptr_not_idle c hc heq
  have hHS : VcpuSpecStepA H σ σ' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun p => ?_, fun _ h => absurd rfl h⟩
    by_cases hp1 : p = specPtr vc
    · subst hp1; exact Or.inr (Or.inr ⟨v0, v1, hkv0, updKSc_same _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · by_cases hp2 : p = specPtr ptr
      · subst hp2
        exact Or.inr (Or.inl ⟨xt0, xt1, hkt0, by rw [updKSc_other _ hp1, updKSc_same],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           fun hi => absurd hi hxt_not_idle⟩⟩)
      · exact Or.inl (by rw [updKSc_other _ hp1, updKSc_other _ hp2])
  have osk := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => osk.capA hu
  -- Helper reads on `s'`
  have hmem_vc_same : L.mem s' vc = ptr := by
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 hvc_al (fun e => hne_addr (UScalar.eq_of_val_eq e.symm)), L.mem_wr_same hvc_al]
  have hmem_ptr3664 : L.mem s' (wa ptr 3664#u64) = vc := by
    simp only [s']; exact L.mem_wr_same hptr_al3664
  have hmem_vc_other : ∀ v ∈ Z.V, v ≠ vc → L.mem s' v = L.mem s v := fun v hv hne => by
    have hval : Aligned v := by
      have hH := arm.vh v hv; have hal := J.ent.heap.align v _ hH
      simp only [HKind.bits] at hal; show v.val % 8 = 0; omega
    have hne1 : v ≠ wa ptr 3664#u64 := by
      have := hdisj_vt v hv 0#u64 (by decide) ptr hptr 3664#u64 (by decide); rwa [wa_zero2] at this
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 hval (fun e => hne1 (UScalar.eq_of_val_eq e.symm)),
        L.mem_wr_ne hvc_al hval (fun e => hne (UScalar.eq_of_val_eq e.symm))]
  have hmem_vc_off : ∀ v ∈ Z.V, ∀ o : U64, 0 < o.val → o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa v o) = L.mem s (wa v o) := fun v hv o ho1 ho2 ho8 => by
    have hH := arm.vh v hv; have hfit := J.ent.heap.fits v _ hH; have hal := J.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hval : Aligned (wa v o) := by show (wa v o).val % 8 = 0; rw [ev]; omega
    have hne1 : wa v o ≠ wa ptr 3664#u64 := hdisj_vt v hv o ho2 ptr hptr 3664#u64 (by decide)
    have hne2 : wa v o ≠ vc := by
      by_cases hvv : v = vc
      · subst hvv; intro e; have := congrArg UScalar.val e; rw [ev] at this; omega
      · have hH2 := arm.vh vc hvc; have hdisj := J.ent.heap.disj v _ vc _ hH hH2 hvv
        simp only [HKind.bits] at hdisj
        intro e; have := congrArg UScalar.val e; rw [ev] at this; omega
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 hval (fun e => hne1 (UScalar.eq_of_val_eq e.symm)),
        L.mem_wr_ne hvc_al hval (fun e => hne2 (UScalar.eq_of_val_eq e.symm))]
  have hmem_tcb_other : ∀ t ∈ Z.T, ∀ k : U64, k.val < 4096 → k.val % 8 = 0 →
      (t ≠ ptr ∨ k ≠ 3664#u64) → L.mem s' (wa t k) = L.mem s (wa t k) := fun t ht k hk hk8 hne => by
    have htal : Aligned (wa t k) := field_aligned (J.sq.tcbs t (J.tcbs ▸ ht)) hk hk8
    have hne2 : wa t k ≠ vc := by
      have := hdisj_vt vc hvc 0#u64 (by decide) t ht k hk; rw [wa_zero2] at this; exact this.symm
    have hne1 : wa t k ≠ wa ptr 3664#u64 := by
      have hH1 : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
      have hH2 : H ptr = some .tcb := show ptr ∈ H.tcbs by rw [J.tcbs]; exact hptr
      have hf1 := J.ent.heap.fits t _ hH1; have hf2 := J.ent.heap.fits ptr _ hH2
      simp only [HKind.bits] at hf1 hf2
      have e1 : (wa t k).val = t.val + k.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have h3664 : (3664#u64).val = 3664 := rfl
      have e2 : (wa ptr 3664#u64).val = ptr.val + 3664 := by rw [wa_valm, h3664]; exact Nat.mod_eq_of_lt (by omega)
      by_cases htt : t = ptr
      · subst htt; have hk_ne : k ≠ 3664#u64 := hne.resolve_left (not_not.mpr rfl)
        intro e; apply hk_ne; apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val e; rw [e1, e2] at this; omega
      · have hdisj := J.ent.heap.disj t _ ptr _ hH1 hH2 htt
        simp only [HKind.bits] at hdisj
        intro e; have := congrArg UScalar.val e; rw [e1, e2] at this; omega
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 htal (fun e => hne1 (UScalar.eq_of_val_eq e.symm)),
        L.mem_wr_ne hvc_al htal (fun e => hne2 (UScalar.eq_of_val_eq e.symm))]
  have hVcCore' : VcpuCoreA (L := L) Z s' σ' := by
    refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, fun y hy p hc => ?_⟩
    · by_cases hvv : v = vc
      · subst v
        refine ⟨v1, updKSc_same _ _ _, ?_, ?_⟩
        · rw [hmem_vc_same]; unfold optRefA; rw [if_neg hptr_nz]
        · rw [hmem_vc_off vc hvc 24#u64 (by decide) (by decide) (by decide)]; exact hrc0
      · obtain ⟨x, hkx, h1, h2⟩ := J.j.2.1.obj v hv
        have hne1 : specPtr v ≠ specPtr vc := fun e => hvv (specPtr_inj e)
        have hne2 : specPtr v ≠ specPtr ptr := fun e => by rw [e, hkt0] at hkx; cases hkx
        refine ⟨x, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkx, ?_, ?_⟩
        · rw [hmem_vc_other v hv hvv]; exact h1
        · rw [hmem_vc_off v hv 24#u64 (by decide) (by decide) (by decide)]; exact h2
    · by_cases hp1 : p = specPtr vc
      · subst hp1; exact ⟨vc, hvc, rfl⟩
      · rw [updKSc_other _ hp1] at hkp
        by_cases hp2 : p = specPtr ptr
        · subst hp2; rw [updKSc_same] at hkp; cases hkp
        · exact J.j.2.1.back p x (by rwa [updKSc_other _ hp2] at hkp)
    · by_cases htt : t = ptr
      · subst t
        refine ⟨xt1, by rw [updKSc_other _ hne_pt_vc, updKSc_same], ?_, ?_⟩
        · rw [hmem_ptr3664]; unfold optRefA; rw [if_neg hvc_nz]
        · unfold runVcpuA; rw [hmem_tcb_other ptr hptr 3672#u64 (by decide) (by decide) (Or.inr (by decide))]; exact htr0
      · obtain ⟨x, hkx, h1, h2⟩ := J.j.2.1.tcb t ht
        have hne1 : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hkx; cases hkx
        have hne2 : specPtr t ≠ specPtr ptr := fun e => htt (specPtr_inj e)
        refine ⟨x, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkx, ?_, ?_⟩
        · rw [hmem_tcb_other t ht 3664#u64 (by decide) (by decide) (Or.inl htt)]; exact h1
        · unfold runVcpuA; rw [hmem_tcb_other t ht 3672#u64 (by decide) (by decide) (Or.inl htt)]; exact h2
    · exact J.j.2.1.cap y hy p (by rw [capAtA_eq, ← capE y (J.j5.2.1 y hy), ← capAtA_eq]; exact hc)
  have hVcRun' : VcRunA st Z.T Z.V s' := by
    refine ⟨fun t ht => ?_, fun v hv => ?_, fun v hv => ?_, fun t ht => ?_, fun t ht hne => ?_⟩
    · by_cases htt : t = ptr
      · subst t; rw [hmem_ptr3664]; exact Or.inr hvc
      · rw [hmem_tcb_other t ht 3664#u64 (by decide) (by decide) (Or.inl htt)]; exact J.vcRun.tcb t ht
    · rw [hmem_vc_off v hv 24#u64 (by decide) (by decide) (by decide)]; exact J.vcRun.vcpu v hv
    · by_cases hvv : v = vc
      · subst v; rw [hmem_vc_same]; exact Or.inr hptr
      · rw [hmem_vc_other v hv hvv]; exact J.vcRun.vtcb v hv
    · unfold runVcpuA; rw [hmem_tcb_other t ht 3672#u64 (by decide) (by decide) (Or.inr (by decide))]; exact J.vcRun.run t ht
    · by_cases htt : t = ptr
      · subst t; unfold runVcpuA
        rw [hmem_tcb_other ptr hptr 3672#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hptr_norun
      · rw [hmem_tcb_other t ht 3664#u64 (by decide) (by decide) (Or.inl htt)] at hne
        unfold runVcpuA; rw [hmem_tcb_other t ht 3672#u64 (by decide) (by decide) (Or.inl htt)]
        exact J.vcRun.disj t ht hne
  have hRunVcpu' : RunVcpuInv st Z.T s' := fun t ht h => by
    have hst := hmem_tcb_other t ht 3328#u64 (by decide) (by decide) (Or.inr (by decide))
    have hrv := hmem_tcb_other t ht 3672#u64 (by decide) (by decide) (Or.inr (by decide))
    unfold runVcpuA at h; rw [hrv] at h
    have h0 := J.runVcpu t ht h
    rw [stA_eq] at h0 ⊢; rwa [hst]
  have hEpTcb' : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') t x := fun t ht => by
    obtain ⟨x, hkx, hrel⟩ := J.ep.tcb t ht
    have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
    have hrel' : TcbRelE Rp (L.mem s') t x :=
      hrel.frame (J.sq.tcbs t htH) fun a ha8 ⟨hlo, hhi⟩ => by
        unfold TOffN at hhi
        have htfit := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at htfit
        have hne1 : a ≠ wa ptr 3664#u64 := by
          have hpH : H ptr = some .tcb := show ptr ∈ H.tcbs by rw [J.tcbs]; exact hptr
          have hpfit := J.ent.heap.fits ptr .tcb hpH; change ptr.val + 4096 ≤ 2 ^ 64 at hpfit
          have h3664 : (3664#u64).val = 3664 := rfl
          have ep : (wa ptr 3664#u64).val = ptr.val + 3664 := by rw [wa_valm, h3664]; exact Nat.mod_eq_of_lt (by omega)
          by_cases htt : t = ptr
          · subst t; intro e; rw [e, ep] at hhi; omega
          · have hd := J.ent.heap.disj t .tcb ptr .tcb htH hpH htt; change t.val + 4096 ≤ ptr.val ∨ ptr.val + 4096 ≤ t.val at hd
            intro e; rw [e, ep] at hlo hhi; omega
        have hne2 : a ≠ vc := by
          have hvH := arm.vh vc hvc; have hvfit := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hvfit
          have hne_tv : t ≠ vc := fun e => by subst e; rw [htH] at hvH; cases hvH
          have hd := J.ent.heap.disj t .tcb vc _ htH hvH hne_tv; simp only [HKind.bits] at hd
          intro e; rw [e] at hlo hhi; omega
        simp only [s', s1]
        rw [L.mem_wr_ne hptr_al3664 ha8 (fun e => hne1 (UScalar.eq_of_val_eq e.symm)),
            L.mem_wr_ne hvc_al ha8 (fun e => hne2 (UScalar.eq_of_val_eq e.symm))]
    by_cases htt : t = ptr
    · subst t; rw [hkt0] at hkx; cases hkx
      exact ⟨xt1, by rw [updKSc_other _ hne_pt_vc, updKSc_same], { hrel' with }⟩
    · have hne1 : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hkx; cases hkx
      have hne2 : specPtr t ≠ specPtr ptr := fun e => htt (specPtr_inj e)
      exact ⟨x, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkx, hrel'⟩
  have hEpBuf' : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s' (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
    have hbufW : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hbal := J.iplaced.e.balign _ hbufW
    have hne1 : bufW bp.1 k ≠ wa ptr 3664#u64 := by
      intro e
      have hpH : H ptr = some .tcb := show ptr ∈ H.tcbs by rw [J.tcbs]; exact hptr
      have hfit_p := J.ent.heap.fits ptr .tcb hpH; change ptr.val + 4096 ≤ 2 ^ 64 at hfit_p
      have h3664 : (3664#u64).val = 3664 := rfl
      have ev : (wa ptr 3664#u64).val = ptr.val + 3664 := by rw [wa_valm, h3664]; exact Nat.mod_eq_of_lt (by omega)
      have hbt := J.iplaced.e.bt _ hbufW ptr hptr
      rw [e, ev] at hbt; omega
    have hne2 : bufW bp.1 k ≠ vc := by
      have := J.bufOff.vcw _ hbufW vc hvc 0#u64 (by decide) (by decide)
      rwa [wa_zero2] at this
    simp only [s', s1]
    rw [L.mem_wr_ne hptr_al3664 hbal (fun e => hne1 (UScalar.eq_of_val_eq e.symm)),
        L.mem_wr_ne hvc_al hbal (fun e => hne2 (UScalar.eq_of_val_eq e.symm))]
    exact ⟨h1, h2⟩
  have hDeadVcpu' : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none := fun v hv hd x hx => by
    have hd0 : DeadA st OS .vcpu s v := fun u hu => by rw [← capE u hu]; exact hd u hu
    by_cases hvv : v = vc
    · subst hvv; exact absurd hd0 hvc_live
    · have hne1 : specPtr v ≠ specPtr vc := fun e => hvv (specPtr_inj e)
      have hne2 : specPtr v ≠ specPtr ptr := fun e => by
        rw [updKSc_other _ hne1, e, updKSc_same] at hx; cases hx
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hx
      exact J.deadExt.vcpu v hv hd0 x hx
  have hDeadTvcpu' : ∀ t ∈ Z.T, DeadA st OS .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64 := fun t ht hd => by
    have hd0 : DeadA st OS .tcb s t := fun u hu => by rw [← capE u hu]; exact hd u hu
    by_cases htt : t = ptr
    · subst htt; exact absurd hd0 hptr_live
    · rw [hmem_tcb_other t ht 3664#u64 (by decide) (by decide) (Or.inl htt)]
      exact J.deadExt.tvcpu t ht hd0
  have hDeadVcRun' : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → L.mem s' (wa v 24#u64) = 0#u64 := fun v hv hd => by
    have hd0 : DeadA st OS .vcpu s v := fun u hu => by rw [← capE u hu]; exact hd u hu
    rw [hmem_vc_off v hv 24#u64 (by decide) (by decide) (by decide)]
    exact J.deadExt.vcDeadRun v hv hd0
  have hZombNoVc' : ZombieTcbNoVcpuA st OS s' := fun z hz u num hzcap => by
    have hz0 : capA st s z = .Zombie u capability.ZOMBIE_TCB num := by rw [← capE z hz]; exact hzcap
    have huT : u ∈ Z.T := by rw [← J.tcbs]; exact J.zombieTcb z hz u num hz0
    have hne : u ≠ ptr := fun e => by subst e; exact hptr_nzomb z hz num hz0
    rw [hmem_tcb_other u huT 3664#u64 (by decide) (by decide) (Or.inl hne)]
    exact J.zombieNoVcpu z hz u num hz0
  have J' := JStage3TA.of_vcpuStepA J R6 hw hHS J.j.1.ar
    (fun b hb => hw.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrA J hb))
    hVcCore' hVcRun' hRunVcpu' hEpTcb' hEpBuf' hDeadVcpu' hDeadTvcpu' hDeadVcRun' hZombNoVc'
  have hSV' := SchedValidA.of_vcpuStepA hSV hHS
  have hSnap' := VcpuStateSnapA.of_vcpuStepA J R6.snap hw hHS fun v hv => by
    rw [hmem_vc_off v hv 8#u64 (by decide) (by decide) (by decide)]
    obtain ⟨x, hkx, -⟩ := J.j.2.1.obj v hv
    exact (R6.snap.snap v hv x hkx).2.2.2.2
  have hFrOff' : FrOff st Z.Cs OS (L.ksb s') s' := by
    rw [hw.1]
    intro u hu p0 sz0 r0 mp0 ept0 a0 va0 hc0 b0 hb0
    exact R6.frOff u hu p0 sz0 r0 mp0 ept0 a0 va0 ((capE u hu).symm.trans hc0) b0 hb0
  have hFrTh' : FrThA st Z.th OS s' := R6.frTh.keepA capE fun _ _ e => e
  have hUserFr' : UserFrSpecA st OS s' σ' :=
    R6.userFr.keepA capE fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
  have hR6' : VcpuRec6A st Z OS Bf s' σ' := by
    refine ⟨hSnap', fun u hu hne => ?_, fun v hv hne => ?_, fun v hv hne => ?_, fun u hu hne => ?_,
      R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
    · by_cases huu : u = ptr
      · subst huu; rw [hmem_ptr3664, hmem_vc_same]
      · rw [hmem_tcb_other u hu 3664#u64 (by decide) (by decide) (Or.inl huu)] at hne ⊢
        have hvV := (J.vcRun.tcb u hu).resolve_left hne
        have hvv : L.mem s (wa u 3664#u64) ≠ vc := fun e => by
          have := R6.vcSym1 u hu hne; rw [e, hvc_unb] at this; exact absurd this.symm (ht_nz_all u hu)
        rw [hmem_vc_other _ hvV hvv]; exact R6.vcSym1 u hu hne
    · rw [hmem_vc_off v hv 24#u64 (by decide) (by decide) (by decide)] at hne ⊢
      have huT := (J.vcRun.vcpu v hv).resolve_left hne
      unfold runVcpuA
      rw [hmem_tcb_other _ huT 3672#u64 (by decide) (by decide) (Or.inr (by decide))]
      exact R6.vcSym2 v hv hne
    · by_cases hvv : v = vc
      · subst hvv; rw [hmem_vc_same, hmem_ptr3664]
      · rw [hmem_vc_other v hv hvv] at hne ⊢
        have huT := (J.vcRun.vtcb v hv).resolve_left hne
        have huu : L.mem s v ≠ ptr := fun e => by
          have := R6.vcBack v hv hne; rw [e, hptr_unb] at this
          exact absurd this.symm (hvc_nz_all v hv)
        rw [hmem_tcb_other _ huT 3664#u64 (by decide) (by decide) (Or.inl huu)]
        exact R6.vcBack v hv hne
    · unfold runVcpuA at hne ⊢
      rw [hmem_tcb_other u hu 3672#u64 (by decide) (by decide) (Or.inr (by decide))] at hne ⊢
      have hvV := (J.vcRun.run u hu).resolve_left hne
      change L.mem s' (wa (L.mem s (runVcpuA u)) 24#u64) = u
      rw [hmem_vc_off _ hvV 24#u64 (by decide) (by decide) (by decide)]
      exact R6.runBack u hu hne
  exact ⟨σ', hsp, J', hSV', hR6', osk⟩

/-- **Label 60 (`ARMVCPUSetTCB`)** on `JSyscallA → JStage3A` (zero global `FrameMemRelA`).
Reuses `VcpuDelHookA.vcpu_unbind_stage3TA`, `vcpu_complete_run_stage3TA`,
`VcpuDelStepsA.vcpu_cancel_run_stage3TA`, `VcpuDelStepsA.remote_tcb_stall_singleA`,
`VcpuSetTcbJA.fl4SetTcb_rust_order_eqA`, `JStage3TA.toJA_vcpuA`, and `JSyscallA.decodeFinA`. -/
theorem JSyscallA.vcpuSetTcbA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {slot vc length buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Vcpu vc) (hvc : vc ∈ Z.V)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {mi : MessageInfo} {sl : CslotPtr} {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Fl4SpecA64.Data}
    (hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer args)
    (hlbl : fl4LabelOf mi.miLabel = archL .armVCPUSetTCB)
    (hex0 : ∀ s1, Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      ∃ c0 sl0, excaps[0]? = some (c0, sl0) ∧ CapRelA (capA st s s1) c0)
    (hNoZomb : ∀ s1 ptr, Array.index_usize extra 0#usize = ok s1 → capA st s s1 = .Thread ptr →
      ∀ u ∈ OS, ∀ num, capA st s u ≠ .Zombie ptr capability.ZOMBIE_TCB num)
    {s3 : S} {a3 : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUSetTCB length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (ptr : U64) (hw' : HwRootA) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.setTcb (specPtr vc) (specPtr ptr)))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.vcpu (.setTcb (specPtr vc) (specPtr ptr)))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUSetTCB] at hdec
  rw [if_pos trivial] at hdec
  unfold vcpu.decode_set_tcb at hdec
  have hlt0 : 0 < extra.val.length := by rw [extra.property]; decide
  have hs1_idx : Array.index_usize extra 0#usize = ok (extra.val[0]'hlt0) :=
    eq_of_spec_fd (Array.index_usize_spec extra 0#usize hlt0)
  set s1 := extra.val[0]'hlt0
  rw [hs1_idx, bind_ok] at hdec
  have hisn : obj.Slot.is_null s1 = ok (decide (s1 = 0#u64)) := by unfold obj.Slot.is_null; rfl
  rw [hisn, bind_ok] at hdec
  by_cases hs1_0 : s1 = 0#u64
  · rw [if_pos (by simp [hs1_0])] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg (by simp [hs1_0])] at hdec
  have hs1_OS : s1 ∈ OS := hext s1 (Array.getElem_mem_toList hlt0) hs1_0
  obtain ⟨c0, sl0, hex0_eq, hcapRel0⟩ := hex0 s1 hs1_idx hs1_0
  have hcap_s1 : obj.Slot.cap st s1 s = ok (capA st s s1) := Fl4ProofsA64.P1.W7.R.ST.capA_eq s s1
  rw [hcap_s1, bind_ok] at hdec
  have hthr_ex : ∃ ptr, capA st s s1 = .Thread ptr := by
    cases hc : capA st s s1 <;> rw [hc] at hdec <;>
      first | (simp [error.illegal, bind_ok] at hdec; done) | exact ⟨_, rfl⟩
  obtain ⟨ptr, hc_s1⟩ := hthr_ex
  rw [hc_s1] at hdec hcapRel0; dsimp only at hdec
  have hslot1 : IsSlotA Z.th s1 := by
    by_contra hns
    have hnull := J3.j5.2.2 s1 hs1_OS hns
    rw [hc_s1] at hnull; cases hnull
  have hptrT : ptr ∈ Z.T := by
    have ho : CapObjOkA Z (capA st s s1) := J3.j.capObj hslot1
    rw [hc_s1] at ho
    exact (J3.j.1.thT ptr).1 ho.2.2.2.2
  obtain ⟨_, _, -, arm3, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J3.j7
  have hvc_nz_all : ∀ v ∈ Z.V, v ≠ 0#u64 := fun v hv h0 => by
    have hwin := (J3.heapWin v _ (arm3.vh v hv)).1
    rw [h0] at hwin
    have h0v : (0#u64 : U64).val = 0 := rfl
    have hpv := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    rw [h0v, hpv] at hwin; omega
  have ht_nz_all : ∀ t ∈ Z.T, t ≠ 0#u64 := fun t ht h0 => by
    have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J3.tcbs]; exact ht
    have hwin := (J3.heapWin t _ htH).1
    rw [h0] at hwin
    have h0v : (0#u64 : U64).val = 0 := rfl
    have hpv := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    rw [h0v, hpv] at hwin; omega
  have hvc_nz : vc ≠ 0#u64 := hvc_nz_all vc hvc
  have hptr_nz : ptr ≠ 0#u64 := ht_nz_all ptr hptrT
  have hptr_not_idle : ∀ c < n, specPtr ptr ≠ m.idleThreadOf c := fun c hc heq => by
    have hsl1_ex : ∃ sl1, specCapAtA σ sl1 = some (.threadCap (specPtr ptr)) := by
      rcases hslot1 with ⟨p, ⟨r, hp, i, hi, heq1⟩ | ⟨hp, i, hi, heq1⟩⟩
      · obtain ⟨cs, hkp, hwf, hsl⟩ := J3.j.1.st.cnode p r hp
        have hr64 : r ≤ 64 := by
          have hfit := J3.j.1.place.fit p (.cnode r) hp
          change p.val + 2 ^ (r + 5) ≤ 2 ^ 64 at hfit
          by_contra h
          have h1 : 2 ^ 65 ≤ 2 ^ (r + 5) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsr := hsl (bitsOfA i r) (length_bitsOfA i r)
        rw [ofBl_bitsOfA i r hr64, Nat.mod_eq_of_lt hi, ← heq1] at hsr
        unfold SlotRelA at hsr; rw [capAtA_eq, hc_s1] at hsr
        obtain ⟨cap1, hcap1_eq, hcr1⟩ := hsr
        have hc1 : cap1 = .threadCap (specPtr ptr) := by
          have := hcr1.2.symm; simpa [absCapA] using this
        refine ⟨(specPtr p, bitsOfA i r), ?_⟩
        simp [specCapAtA, hkp, hwf, hcap1_eq, hc1]
      · obtain ⟨xt, hkt, hsl⟩ := J3.j.1.st.tcb p hp
        have hsr := hsl i hi
        rw [← heq1] at hsr
        unfold SlotRelA at hsr; rw [capAtA_eq, hc_s1] at hsr
        obtain ⟨cap1, hcap1_eq, hcr1⟩ := hsr
        have hc1 : cap1 = .threadCap (specPtr ptr) := by
          have := hcr1.2.symm; simpa [absCapA] using this
        refine ⟨(specPtr p, tcbCnodeIndex i), ?_⟩
        simp [specCapAtA, hkt, hcap1_eq, hc1]
    obtain ⟨sl1, hc1_eq⟩ := hsl1_ex
    rw [heq] at hc1_eq
    exact (J3.sidle.f6 sl1).1 c hc hc1_eq
  -- Step 1: `sched.set_thread_state cur TS_RESTART`
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv =>
    ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb v hv _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
        rw [wa_zero2] at this; exact this.symm,
     by rw [stA_eq_wa]; exact (hpl.disj_tcb v hv _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
  obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
  obtain ⟨xct, hkx, hst_ok, hsts_spec, J1, -, osk1, -⟩ :=
    J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
  rw [hst_ok, bind_ok] at hdec
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread xct .restart
  have hSAct1 : SActA σ1 := by
    refine ⟨fun u hu => J.sact.f1 u hu, ?_⟩
    refine ⟨{ xct with tcbState := .restart }, ?_, Or.inr (Or.inl rfl)⟩
    unfold σ1 stUpdA setObjA; simp [Function.update]
  have hNoSw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := J.noSwitch
  have J1T := J1.toTA hSAct1 hNoSw1
  -- Step 2: `vcpu.unbind vc`
  obtain ⟨⟨s_u1, a_u1⟩, hu1_eq, hw_u1, σ_u1, hsp_u1, J_u1, hSV_u1, R6_u1, hvc0_u1, -, -, -, hksb_u1, hcpu_u1, osk_u1⟩ :=
    spec_ex_fd (vcpu_unbind_ext_stage3TA J1T J1.schedValid J1.vcpuRec6A hP hAK hVR hCs h1 hvc hvc_nz)
  dsimp only at J_u1 R6_u1 hvc0_u1 hksb_u1 hcpu_u1 osk_u1
  rw [hu1_eq, bind_ok] at hdec
  -- Step 3: `old_v ← vcpu.bound ptr`; optional `vcpu.unbind old_v`
  have hbd_eq : vcpu.bound st s_u1 ptr = ok (L.mem s_u1 (wa ptr 3664#u64)) := by
    unfold vcpu.bound
    have hv_off : layout.tcb.VCPU = ok 3664#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec
    rw [hv_off, bind_ok, lift_ok2, bind_ok, L.read_eq]
  change (do let old_v ← vcpu.bound st s_u1 ptr
             let (s4, a2) ← if (old_v != 0#u64) = true then vcpu.unbind st ar s_u1 a_u1 old_v else ok (s_u1, a_u1)
             let (s5, a3) ← smp.remote_tcb_stall st ar s4 a2 ptr
             let i ← layout.tcb.RUN_VCPU
             let i1 ← lift (wa ptr i)
             let i2 ← st.read s5 i1
             let (s6, a4) ← if (i2 != 0#u64) = true then do
               let st_p ← obj.Tcb.state st ptr s5
               if st_p = sched.TS_RUNNING_VM then
                 vcpu.complete_run st ar s5 a3 ptr fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64
               else vcpu.cancel_run st ar s5 a3 ptr
             else ok (s5, a3)
             let i3 ← lift (wa vc vcpu.TCB)
             let s7 ← st.write s6 i3 ptr
             let s8 ← vcpu.set_bound st s7 ptr vc
             let t ← sched.cur_thread st s8
             let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr t
             if b1 = true then do
               let (s9, a5) ← vspace.set_vm_root st ar s8 a4 ptr
               ok (core.result.Result.Ok (), s9, a5)
             else ok (core.result.Result.Ok (), s8, a4)) = ok (core.result.Result.Ok (), s3, a3) at hdec
  rw [hbd_eq, bind_ok] at hdec
  set old_v := L.mem s_u1 (wa ptr 3664#u64)
  have hstep3 : ∃ (s_u2 : S) (a_u2 : A) (hw_u2 : HwRootA) (σ_u2 : Fl4SpecA64.State Unit),
      (if (old_v != 0#u64) = true then vcpu.unbind st ar s_u1 a_u1 old_v else ok (s_u1, a_u1)) = ok (s_u2, a_u2) ∧
      (do let ov ← archThreadGet ArchTcb.tcbVcpu (specPtr ptr)
          match ov with | some v => fl4VcpuUnbindExt v | none => pure ()) σ_u1 = ({((), σ_u2)}, False) ∧
      JStage3TA st AR { Z with hw := hw_u2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s_u2 a_u2 σ_u2 m ∧
      SchedValidA σ_u2 ∧
      VcpuRec6A st { Z with hw := hw_u2 } OS Bf s_u2 σ_u2 ∧
      L.mem s_u2 vc = 0#u64 ∧
      L.mem s_u2 (wa ptr 3664#u64) = 0#u64 ∧
      OSKeep st OS s_u1 s_u2 := by
    obtain ⟨xp1, hkp1, htv1, -⟩ := J_u1.j.2.1.tcb ptr hptrT
    by_cases hov : L.mem s_u1 (wa ptr 3664#u64) = 0#u64
    · refine ⟨s_u1, a_u1, hw_u1, σ_u1, by rw [if_neg (by simp [old_v, hov])], ?_, J_u1, hSV_u1, R6_u1, hvc0_u1, hov,
        fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkp1), htv1, hov]; rfl
    · have hovV : old_v ∈ Z.V := (J_u1.vcRun.tcb ptr hptrT).resolve_left hov
      have hov_ne_vc : old_v ≠ vc := fun e => by
        have hsym := R6_u1.vcSym1 ptr hptrT hov
        change L.mem s_u1 old_v = ptr at hsym
        rw [e, hvc0_u1] at hsym; exact absurd hsym.symm hptr_nz
      have htv1_s : xp1.tcbArch.tcbVcpu = some (specPtr old_v) := by
        rw [htv1]; unfold optRefA; rw [if_neg hov]
      obtain ⟨⟨s_u2, a_u2⟩, hu2_eq, hw_u2, σ_u2, hsp_u2, J_u2, hSV_u2, R6_u2, hov0_u2, -, hclr_u2, hkeep_u2, -, -, osk_u2⟩ :=
        spec_ex_fd (vcpu_unbind_ext_stage3TA J_u1 hSV_u1 R6_u1 hP hAK hVR hCs h1 hovV hov)
      dsimp only at J_u2 R6_u2 hov0_u2 hclr_u2 hkeep_u2 osk_u2
      have hvc0_u2 : L.mem s_u2 vc = 0#u64 := hkeep_u2 vc hvc hov_ne_vc.symm hvc0_u1
      have hptr0_u2 : L.mem s_u2 (wa ptr 3664#u64) = 0#u64 := by
        have hsym := R6_u1.vcSym1 ptr hptrT hov
        change L.mem s_u1 old_v = ptr at hsym
        have := hclr_u2 (by rw [hsym]; exact hptr_nz)
        rwa [hsym] at this
      refine ⟨s_u2, a_u2, hw_u2, σ_u2, by rw [if_pos (by simp [old_v, hov]), hu2_eq], ?_, J_u2, hSV_u2, R6_u2,
        hvc0_u2, hptr0_u2, osk_u2⟩
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkp1), htv1_s]; exact hsp_u2
  obtain ⟨s_u2, a_u2, hw_u2, σ_u2, hu2_eq, hsp_u2, J_u2, hSV_u2, R6_u2, hvc0_u2, hptr0_u2, osk_u2⟩ := hstep3
  rw [hu2_eq, bind_ok] at hdec
  change (do let (s5, a3) ← smp.remote_tcb_stall st ar s_u2 a_u2 ptr
             let i ← layout.tcb.RUN_VCPU
             let i1 ← lift (wa ptr i)
             let i2 ← st.read s5 i1
             let (s6, a4) ← if (i2 != 0#u64) = true then do
               let st_p ← obj.Tcb.state st ptr s5
               if st_p = sched.TS_RUNNING_VM then
                 vcpu.complete_run st ar s5 a3 ptr fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64
               else vcpu.cancel_run st ar s5 a3 ptr
             else ok (s5, a3)
             let i3 ← lift (wa vc vcpu.TCB)
             let s7 ← st.write s6 i3 ptr
             let s8 ← vcpu.set_bound st s7 ptr vc
             let t ← sched.cur_thread st s8
             let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr t
             if b1 = true then do
               let (s9, a5) ← vspace.set_vm_root st ar s8 a4 ptr
               ok (core.result.Result.Ok (), s9, a5)
             else ok (core.result.Result.Ok (), s8, a4)) = ok (core.result.Result.Ok (), s3, a3) at hdec
  -- Step 4: `smp.remote_tcb_stall ptr`
  rw [remote_tcb_stall_singleA J_u2 hCs h1 hptrT, bind_ok] at hdec
  change (do let i ← layout.tcb.RUN_VCPU
             let i1 ← lift (wa ptr i)
             let i2 ← st.read s_u2 i1
             let (s6, a4) ← if (i2 != 0#u64) = true then do
               let st_p ← obj.Tcb.state st ptr s_u2
               if st_p = sched.TS_RUNNING_VM then
                 vcpu.complete_run st ar s_u2 a_u2 ptr fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64
               else vcpu.cancel_run st ar s_u2 a_u2 ptr
             else ok (s_u2, a_u2)
             let i3 ← lift (wa vc vcpu.TCB)
             let s7 ← st.write s6 i3 ptr
             let s8 ← vcpu.set_bound st s7 ptr vc
             let t ← sched.cur_thread st s8
             let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr t
             if b1 = true then do
               let (s9, a5) ← vspace.set_vm_root st ar s8 a4 ptr
               ok (core.result.Result.Ok (), s9, a5)
             else ok (core.result.Result.Ok (), s8, a4)) = ok (core.result.Result.Ok (), s3, a3) at hdec
  -- Step 5: optional `complete_run` / `cancel_run` on `ptr`
  have hrv_off : layout.tcb.RUN_VCPU = ok 3672#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  rw [hrv_off, bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok] at hdec
  have hstep5 : ∃ (s_r : S) (a_r : A) (hw_r : HwRootA) (σ_r : Fl4SpecA64.State Unit),
      (if (L.mem s_u2 (wa ptr 3672#u64) != 0#u64) = true then do
        let st_p ← obj.Tcb.state st ptr s_u2
        if st_p = sched.TS_RUNNING_VM then
          vcpu.complete_run st ar s_u2 a_u2 ptr fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64
        else vcpu.cancel_run st ar s_u2 a_u2 ptr
       else ok (s_u2, a_u2)) = ok (s_r, a_r) ∧
      (do let rv ← getRunVcpu (specPtr ptr)
          NonDet.when (rv ≠ none) do
            let stp ← getThreadState (specPtr ptr)
            if stp = ThreadState.ext .runningVM then fl4CompleteRun (specPtr ptr) .interrupt 0 0 0
            else fl4CancelRun (specPtr ptr)) σ_u2 = ({((), σ_r)}, False) ∧
      JStage3TA st AR { Z with hw := hw_r } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s_r a_r σ_r m ∧
      SchedValidA σ_r ∧
      VcpuRec6A st { Z with hw := hw_r } OS Bf s_r σ_r ∧
      L.mem s_r vc = 0#u64 ∧
      L.mem s_r (wa ptr 3664#u64) = 0#u64 ∧
      L.mem s_r (runVcpuA ptr) = 0#u64 ∧
      OSKeep st OS s_u2 s_r := by
    obtain ⟨xp2, hkp2, htv2, htr2⟩ := J_u2.j.2.1.tcb ptr hptrT
    by_cases hrv0 : L.mem s_u2 (wa ptr 3672#u64) = 0#u64
    · have htr2_n : xp2.tcbExt.tcbRunVcpu = none := by rw [htr2]; unfold runVcpuA; rw [hrv0]; rfl
      refine ⟨s_u2, a_u2, hw_u2, σ_u2, by rw [if_neg (by simp [hrv0])], ?_, J_u2, hSV_u2, R6_u2,
        hvc0_u2, hptr0_u2, hrv0, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      rw [nd_bind_oneSc (getRunVcpu_eqA hkp2), htr2_n]; simp [NonDet.when]; rfl
    · have htr2_s : xp2.tcbExt.tcbRunVcpu ≠ none := by
        rw [htr2]; unfold runVcpuA optRefA; rw [if_neg hrv0]; exact Option.some_ne_none _
      have hst_p : obj.Tcb.state st ptr s_u2 = ok (L.mem s_u2 (stA ptr)) := by
        unfold obj.Tcb.state; rw [lift_ok2, bind_ok, L.read_eq]; rfl
      have hst_iff : L.mem s_u2 (stA ptr) = sched.TS_RUNNING_VM ↔ xp2.tcbState = .ext .runningVM := by
        have hcode := (J_u2.ep.at_tcb hptrT hkp2).st
        have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
        constructor
        · intro h; rw [h, h8] at hcode
          cases hs : xp2.tcbState with
          | ext e => cases e; rfl
          | _ => rw [hs] at hcode; simp [tsCode] at hcode
        · intro h; rw [h] at hcode; simp [tsCode] at hcode
          apply UScalar.eq_of_val_eq; rw [h8]; exact hcode
      by_cases hvm : L.mem s_u2 (stA ptr) = sched.TS_RUNNING_VM
      · have hcr := vcpu_complete_run_stage3TA (Clock := fun a _ => ∃ h, AR a h) J_u2 hSV_u2 R6_u2
          ⟨hw_u2, J_u2.j.1.ar⟩
          (fun s' a' _ u ⟨h, har⟩ => WP.spec_mono (hVR.set_vm_root s' a' h u har) (fun _ ⟨_, h', har'⟩ => ⟨h', har'⟩))
          (fun a' _ v om ⟨h, har⟩ => WP.spec_mono (hAK.vcpu_flush_state a' h v om har) (fun _ har' => ⟨h, har'⟩))
          (fun _ _ _ hc _ _ => hc) hP hAK hVR hptrT
          (show fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word by
            simp [fl4_abi.consts.vcpu_run_stop.INTERRUPT, RunStop.word]) 0#u64 0#u64 0#u64
        obtain ⟨⟨s_r, a_r⟩, hcr_eq, hw_r, σ_r, hsp_r, J_r, hSV_r, R6_r, -, -, -, hrv_r, -, hvc_eq, htcb_eq, -, -, osk_r, -, -, -⟩ :=
          spec_ex_fd hcr
        refine ⟨s_r, a_r, hw_r, σ_r, by rw [if_pos (by simp [hrv0]), hst_p, bind_ok, if_pos hvm, hcr_eq], ?_,
          J_r, hSV_r, R6_r, by rw [hvc_eq vc hvc]; exact hvc0_u2, by rw [htcb_eq ptr hptrT]; exact hptr0_u2, hrv_r, osk_r⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkp2)]; unfold NonDet.when; rw [if_pos htr2_s]
        unfold getThreadState; rw [nd_bind_oneSc (threadGet_eqSc _ hkp2), if_pos (hst_iff.mp hvm)]
        exact hsp_r
      · have hcan := vcpu_cancel_run_stage3TA (ar := ar) (Clock := fun _ _ => True) J_u2 hSV_u2 R6_u2 trivial hptrT
        obtain ⟨⟨s_r, a_r⟩, hcan_eq, σ_r, ha_eq, hsp_r, J_r, hSV_r, R6_r, -, -, -, hrv_r, -, -, -, osk_r, hrest_r⟩ :=
          spec_ex_fd hcan
        subst ha_eq
        obtain ⟨v_rv, hkv_rv, -, -⟩ := J_u2.j.2.1.obj _ ((J_u2.vcRun.run ptr hptrT).resolve_left hrv0)
        have hcan_eq_det := fl4CancelRun_someA hkp2 hkv_rv
          (by rw [htr2]; unfold runVcpuA optRefA; rw [if_neg hrv0])
        rw [hcan_eq_det] at hsp_r
        have hσr := (Prod.mk.inj (Set.mem_singleton_iff.mp hsp_r)).2
        have hvc0_r : L.mem s_r vc = 0#u64 := by
          obtain ⟨v_r, hkv_r, hvt_r, -⟩ := J_r.j.2.1.obj vc hvc
          obtain ⟨v2, hkv2, hvt2, -⟩ := J_u2.j.2.1.obj vc hvc
          have hv2_n : v2.vcpuTcb = none := by rw [hvt2, hvc0_u2]; rfl
          have hne_tp : specPtr ptr ≠ specPtr vc := fun e => by rw [e, hkv2] at hkp2; cases hkp2
          rw [hσr, updKSc_other _ hne_tp.symm] at hkv_r
          by_cases hrv_vc : specPtr (L.mem s_u2 (runVcpuA ptr)) = specPtr vc
          · rw [hrv_vc, updKSc_same] at hkv_r; cases hkv_r
            rw [hrv_vc, hkv2] at hkv_rv; cases hkv_rv
            rw [hvt_r] at hv2_n; unfold optRefA at hv2_n; split_ifs at hv2_n with hz; exact hz
          · rw [updKSc_other _ (fun e => hrv_vc e.symm), hkv2] at hkv_r; cases hkv_r
            rw [hvt_r] at hv2_n; unfold optRefA at hv2_n; split_ifs at hv2_n with hz; exact hz
        have hptr0_r : L.mem s_r (wa ptr 3664#u64) = 0#u64 := by
          obtain ⟨x_r, hkx_r, htv_r, -⟩ := J_r.j.2.1.tcb ptr hptrT
          rw [hσr, updKSc_same] at hkx_r; cases hkx_r
          have htv2_n : xp2.tcbArch.tcbVcpu = none := by rw [htv2, hptr0_u2]; rfl
          rw [htv_r] at htv2_n; unfold optRefA at htv2_n; split_ifs at htv2_n with hz; exact hz
        have hsp_det : fl4CancelRun (Z := Unit) (specPtr ptr) σ_u2 = ({((), σ_r)}, False) := by
          rw [hcan_eq_det, hσr]
        refine ⟨s_r, a_r, hw_u2, σ_r, by rw [if_pos (by simp [hrv0]), hst_p, bind_ok, if_neg hvm, hcan_eq], ?_,
          J_r, hSV_r, R6_r, hvc0_r, hptr0_r, hrv_r, osk_r⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkp2)]; unfold NonDet.when; rw [if_pos htr2_s]
        unfold getThreadState; rw [nd_bind_oneSc (threadGet_eqSc _ hkp2), if_neg (mt hst_iff.mpr hvm)]
        exact hsp_det
  obtain ⟨s_r, a_r, hw_r, σ_r, hr_eq, hsp_r, J_r, hSV_r, R6_r, hvc0_r, hptr0_r, hrv0_r, osk_r⟩ := hstep5
  rw [hr_eq, bind_ok] at hdec
  change (do let i3 ← lift (wa vc vcpu.TCB)
             let s7 ← st.write s_r i3 ptr
             let s8 ← vcpu.set_bound st s7 ptr vc
             let t ← sched.cur_thread st s8
             let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr t
             if b1 = true then do
               let (s9, a5) ← vspace.set_vm_root st ar s8 a_r ptr
               ok (core.result.Result.Ok (), s9, a5)
             else ok (core.result.Result.Ok (), s8, a_r)) = ok (core.result.Result.Ok (), s3, a3) at hdec
  -- Step 6: Link writes (`vc + 0 := ptr`, `ptr + 3664 := vc`) via `vcpu_assoc_stage3TA`
  have osk_all : OSKeep st OS s s_r :=
    fun u hu => ⟨by rw [(osk_r u hu).1, (osk_u2 u hu).1, (osk_u1 u hu).1, (osk1 u hu).1],
                 by rw [(osk_r u hu).2.1, (osk_u2 u hu).2.1, (osk_u1 u hu).2.1, (osk1 u hu).2.1],
                 by rw [(osk_r u hu).2.2.1, (osk_u2 u hu).2.2.1, (osk_u1 u hu).2.2.1, (osk1 u hu).2.2.1],
                 by rw [(osk_r u hu).2.2.2, (osk_u2 u hu).2.2.2, (osk_u1 u hu).2.2.2, (osk1 u hu).2.2.2]⟩
  have hvc_live : ¬ DeadA st OS .vcpu s_r vc := fun hd =>
    hd slot hslot (by rw [osk_all.capA hslot, hcap]; rfl)
  have hptr_live : ¬ DeadA st OS .tcb s_r ptr := fun hd =>
    hd s1 hs1_OS (by rw [osk_all.capA hs1_OS, hc_s1]; exact Or.inl rfl)
  have hptr_nzomb : ∀ u ∈ OS, ∀ num, capA st s_r u ≠ .Zombie ptr capability.ZOMBIE_TCB num := fun u hu num => by
    rw [osk_all.capA hu]; exact hNoZomb s1 ptr hs1_idx hc_s1 u hu num
  obtain ⟨σ3, hsp_assoc, J_a, hSV_a, R6_a, osk_a⟩ :=
    vcpu_assoc_stage3TA J_r hSV_r R6_r hvc hptrT hvc_nz_all ht_nz_all hvc_live hptr_live hptr_nzomb hptr_not_idle
      hvc0_r hptr0_r hrv0_r
  have hvc_off0 : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl
  have hsb_eq : vcpu.set_bound st (L.wr s_r vc ptr) ptr vc = ok (L.wr (L.wr s_r vc ptr) (wa ptr 3664#u64) vc) := by
    unfold vcpu.set_bound
    have hv_off : layout.tcb.VCPU = ok 3664#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec
    rw [hv_off, bind_ok, lift_ok2, bind_ok, L.write_eq]
  rw [hvc_off0, lift_ok2, bind_ok, wa_zero2, L.write_eq, bind_ok, hsb_eq, bind_ok] at hdec
  set s_a := L.wr (L.wr s_r vc ptr) (wa ptr 3664#u64) vc
  -- Step 7: optional `vspace.set_vm_root ptr` when `ptr = cur_thread`
  rw [show sched.cur_thread st s_a = ok (L.curW s_a) from eq_of_spec_fd (sched.cur_thread.spec s_a), bind_ok] at hdec
  have hpeq : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ptr (L.curW s_a) = ok (decide (ptr = L.curW s_a)) := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rfl
  rw [hpeq, bind_ok] at hdec
  have hstep7 : ∃ hw_fin,
      JStage3TA st AR { Z with hw := hw_fin } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
      VcpuRec6A st { Z with hw := hw_fin } OS Bf s3 σ3 ∧
      OSKeep st OS s2 s3 := by
    have osk_2a : OSKeep st OS s2 s_a :=
      fun u hu => ⟨by rw [(osk_a u hu).1, (osk_r u hu).1, (osk_u2 u hu).1, (osk_u1 u hu).1],
                   by rw [(osk_a u hu).2.1, (osk_r u hu).2.1, (osk_u2 u hu).2.1, (osk_u1 u hu).2.1],
                   by rw [(osk_a u hu).2.2.1, (osk_r u hu).2.2.1, (osk_u2 u hu).2.2.1, (osk_u1 u hu).2.2.1],
                   by rw [(osk_a u hu).2.2.2, (osk_r u hu).2.2.2, (osk_u2 u hu).2.2.2, (osk_u1 u hu).2.2.2]⟩
    by_cases hcur : ptr = L.curW s_a
    · rw [if_pos (by simp [hcur])] at hdec
      obtain ⟨⟨s_vr, a_vr⟩, hvr_eq, hs_vr, hw_fin, hAR_fin⟩ :=
        spec_ex_fd (hVR.set_vm_root s_a a_r hw_r ptr J_a.j.1.ar)
      dsimp only at hs_vr hAR_fin; subst hs_vr
      rw [hvr_eq, bind_ok] at hdec
      have hp := (Prod.mk.inj (okinj2 hdec)).2
      have hs3_eq := (Prod.mk.inj hp).1
      have ha3_eq := (Prod.mk.inj hp).2
      rw [← hs3_eq, ← ha3_eq]
      have hHS_refl : VcpuSpecStepA H σ3 σ3 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         fun _ => Or.inl rfl, fun _ h => absurd rfl h⟩
      have hw_refl : WritesIn st s_a s_a (VcpuWrNoStA st { Z with hw := hw_r } OS s_a) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
      have J_vr := JStage3TA.of_vcpuStepA (hw' := hw_fin) J_a R6_a hw_refl hHS_refl hAR_fin (fun _ _ => rfl)
        { J_a.j.2.1 with } J_a.vcRun J_a.runVcpu J_a.ep.tcb J_a.ep.buf
        J_a.deadExt.vcpu J_a.deadExt.tvcpu J_a.deadExt.vcDeadRun J_a.zombieNoVcpu
      exact ⟨hw_fin, J_vr, { R6_a with }, osk_2a⟩
    · rw [if_neg (by simp [hcur])] at hdec
      have hp := (Prod.mk.inj (okinj2 hdec)).2
      have hs3_eq := (Prod.mk.inj hp).1
      have ha3_eq := (Prod.mk.inj hp).2
      rw [← hs3_eq, ← ha3_eq]
      exact ⟨hw_r, J_a, R6_a, osk_2a⟩
  obtain ⟨hw_fin, J_finT, R6_fin, osk_fin⟩ := hstep7
  obtain ⟨-, _, sysl3, symL3, -, -, -⟩ :=
    J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
      (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
      hdec0 σ3 m
  have J3_fin : JStage3A st AR { Z with hw := hw_fin } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m :=
    J_finT.toJA_vcpuA J1 hSV_a R6_fin osk_fin sysl3 symL3
  -- Spec decode pin + `fl4SetTcb_rust_order_eqA`
  have hc0_eq : c0 = .threadCap (specPtr ptr) := by
    have := hcapRel0.2.symm; simpa [absCapA] using this
  have hpin : VcpuDecPinA call Z.th σ slot
      (.invokeArchObject (.vcpu (.setTcb (specPtr vc) (specPtr ptr)))) := by
    refine ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, args, hfp,
      fun cptr => fl4DecodeInvocation_vcpu_of_archA ?_⟩
    rw [hlbl]; unfold fl4ArchDecodeInvocation
    cases hex_eq : excaps with
    | nil => rw [hex_eq] at hex0_eq; cases hex0_eq
    | cons ep rest_ex =>
      rw [hex_eq] at hex0_eq; simp only [List.getElem?_cons_zero] at hex0_eq
      cases hex0_eq
      simp [archL, decodeVcpuSetTcb, hc0_eq, NonDetE.returnOk, ExceptT.bind, ExceptT.bindCont, NonDet.bind, NonDet.pure]
  have hrust : fl4VcpuSetTcbRustOrder (specPtr vc) (specPtr ptr) σ1 = ({([], σ3)}, False) := by
    unfold fl4VcpuSetTcbRustOrder
    rw [nd_bind_oneSc hsp_u1]
    obtain ⟨xp1, hkp1, -, -⟩ := J_u1.j.2.1.tcb ptr hptrT
    rw [nd_bind_oneSc (archThreadGet_eqA _ hkp1)] at hsp_u2 ⊢
    dsimp only at hsp_u2 ⊢
    have hstep_u2 : (match xp1.tcbArch.tcbVcpu with
        | some ov => fl4VcpuUnbindExt ov
        | none => pure ()) σ_u1 = ({((), σ_u2)}, False) := hsp_u2
    have hpb : ∀ {α β : Type} (a : α) (f : α → SMonad Unit β) τ, (pure a >>= f) τ = f a τ := fun _ _ _ => by
      change NonDet.bind (NonDet.pure _) _ _ = _; unfold NonDet.bind NonDet.pure; simp
    have htail : (do
        let rv ← getRunVcpu (specPtr ptr)
        NonDet.when (rv ≠ none) do
          let stp ← getThreadState (specPtr ptr)
          if stp = ThreadState.ext .runningVM then fl4CompleteRun (specPtr ptr) .interrupt 0 0 0
          else fl4CancelRun (specPtr ptr)
        archThreadSet (fun atcb => { atcb with tcbVcpu := some (specPtr vc) }) (specPtr ptr)
        vcpuUpdate (specPtr vc) fun v => { v with vcpuTcb := some (specPtr ptr) }
        pure ([] : List Data)) σ_u2 = ({([], σ3)}, False) := by
      obtain ⟨xp2, hkp2, -, -⟩ := J_u2.j.2.1.tcb ptr hptrT
      rw [nd_bind_oneSc (getRunVcpu_eqA hkp2)] at hsp_r ⊢
      rw [nd_bind_oneSc hsp_r]; exact hsp_assoc
    cases hov : xp1.tcbArch.tcbVcpu with
    | none =>
      rw [hov] at hstep_u2; dsimp only at hstep_u2 ⊢
      have hσ2 : σ_u1 = σ_u2 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj hstep_u2).1)).2
      rw [hσ2]; exact htail
    | some ov =>
      rw [hov] at hstep_u2; dsimp only at hstep_u2 ⊢
      rw [nd_bind_oneSc hstep_u2]; exact htail
  have hperf_eq : fl4PerformVcpuInv (Z := Unit) (.setTcb (specPtr vc) (specPtr ptr)) σ1 = ({([], σ3)}, False) := by
    obtain ⟨v1_0, hkv1_0, -, -⟩ := J1.j.2.1.obj vc hvc
    obtain ⟨xt1_0, hkt1_0, -, -⟩ := J1.j.2.1.tcb ptr hptrT
    exact fl4SetTcb_rust_order_eqA (inT := fun p => ∃ t ∈ Z.T, specPtr t = p) ⟨ptr, hptrT, rfl⟩
      J1.curVcpuNone hkv1_0 hkt1_0
      (fun v' xv p hkv' hvtp => by
        obtain ⟨v, hv, rfl⟩ := J1.j.2.1.back v' xv hkv'
        obtain ⟨xv', hkv'', hvt, -⟩ := J1.j.2.1.obj v hv
        rw [hkv'] at hkv''; cases hkv''
        have hnz : L.mem s2 v ≠ 0#u64 := fun hz => by rw [hz] at hvt; rw [hvtp] at hvt; cases hvt
        have hp_eq : p = specPtr (L.mem s2 v) := by
          rw [hvt] at hvtp; unfold optRefA at hvtp; rw [if_neg hnz] at hvtp; exact (Option.some.inj hvtp).symm
        have htT : L.mem s2 v ∈ Z.T := (J1.vcRun.vtcb v hv).resolve_left hnz
        obtain ⟨xp, hkp, htv, -⟩ := J1.j.2.1.tcb _ htT
        refine ⟨⟨_, htT, hp_eq.symm⟩, xp, hp_eq ▸ hkp, ?_⟩
        rw [htv, J1.vcBack v hv hnz]; unfold optRefA; rw [if_neg (hvc_nz_all v hv)])
      (fun p xp v' ⟨t, ht, hp⟩ hkp htv => by
        subst hp
        obtain ⟨xp', hkp', htv', -⟩ := J1.j.2.1.tcb t ht
        rw [hkp] at hkp'; cases hkp'
        have hnz : L.mem s2 (wa t 3664#u64) ≠ 0#u64 := fun hz => by rw [hz] at htv'; rw [htv] at htv'; cases htv'
        have hv_eq : v' = specPtr (L.mem s2 (wa t 3664#u64)) := by
          rw [htv'] at htv; unfold optRefA at htv; rw [if_neg hnz] at htv; exact (Option.some.inj htv).symm
        have hvV : L.mem s2 (wa t 3664#u64) ∈ Z.V := (J1.vcRun.tcb t ht).resolve_left hnz
        obtain ⟨xv, hkv, hvt, -⟩ := J1.j.2.1.obj _ hvV
        refine ⟨xv, hv_eq ▸ hkv, ?_⟩
        rw [hvt, J1.vcSym1 t ht hnz]; unfold optRefA; rw [if_neg (ht_nz_all t ht)])
      (fun v' xv c hkv' hrcp => by
        obtain ⟨v, hv, rfl⟩ := J1.j.2.1.back v' xv hkv'
        obtain ⟨xv', hkv'', -, hrc⟩ := J1.j.2.1.obj v hv
        rw [hkv'] at hkv''; cases hkv''
        have hnz : L.mem s2 (wa v 24#u64) ≠ 0#u64 := fun hz => by rw [hz] at hrc; rw [hrcp] at hrc; cases hrc
        have hc_eq : c = specPtr (L.mem s2 (wa v 24#u64)) := by
          rw [hrc] at hrcp; unfold optRefA at hrcp; rw [if_neg hnz] at hrcp; exact (Option.some.inj hrcp).symm
        have hcT : L.mem s2 (wa v 24#u64) ∈ Z.T := (J1.vcRun.vcpu v hv).resolve_left hnz
        obtain ⟨xc, hkc, -, htr⟩ := J1.j.2.1.tcb _ hcT
        refine ⟨⟨_, hcT, hc_eq.symm⟩, xc, hc_eq ▸ hkc, ?_⟩
        rw [htr, J1.vcSym2 v hv hnz]; unfold optRefA; rw [if_neg (hvc_nz_all v hv)])
      (fun c xc v' ⟨t, ht, hc⟩ hkc htr => by
        subst hc
        obtain ⟨xc', hkc', -, htr'⟩ := J1.j.2.1.tcb t ht
        rw [hkc] at hkc'; cases hkc'
        have hnz : L.mem s2 (runVcpuA t) ≠ 0#u64 := fun hz => by rw [hz] at htr'; rw [htr] at htr'; cases htr'
        have hv_eq : v' = specPtr (L.mem s2 (runVcpuA t)) := by
          rw [htr'] at htr; unfold optRefA at htr; rw [if_neg hnz] at htr; exact (Option.some.inj htr).symm
        have hvV : L.mem s2 (runVcpuA t) ∈ Z.V := (J1.vcRun.run t ht).resolve_left hnz
        obtain ⟨xv, hkv, -, hrc⟩ := J1.j.2.1.obj _ hvV
        refine ⟨xv, hv_eq ▸ hkv, ?_⟩
        rw [hrc, J1.runBack t ht hnz]; unfold optRefA; rw [if_neg (ht_nz_all t ht)])
      (fun p xp ⟨t, ht, hp⟩ hkp hne => by
        subst hp
        obtain ⟨xp', hkp', htv', htr'⟩ := J1.j.2.1.tcb t ht
        rw [hkp] at hkp'; cases hkp'
        have hnz : L.mem s2 (wa t 3664#u64) ≠ 0#u64 := fun hz => hne (by rw [htv', hz]; rfl)
        rw [htr', J1.vcRun.disj t ht hnz]; rfl)
      (fun p xp sc ⟨u, huT, hp⟩ hkp hsc => by
        subst hp
        obtain ⟨xp0, hkp0, _, hsc0⟩ := J1.j.1.sch.tcb u huT
        have hx_eq : xp0 = xp := KernelObject.tcb.inj (Option.some.inj (hkp0.symm.trans hkp))
        rw [← hx_eq, hsc0] at hsc
        have hnz : L.mem s2 (scA u) ≠ 0#u64 := fun e => by
          unfold optScA at hsc; rw [e, if_pos rfl] at hsc; cases hsc
        have hscC := J1.j.1.rest.scMem u huT hnz
        obtain ⟨y, k, hks, -⟩ := J1.j.1.sch.sc _ hscC
        unfold optScA at hsc; rw [if_neg hnz] at hsc
        rw [← Option.some.inj hsc]; exact ⟨y, k, hks⟩)
      hrust
  have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
      (.vcpu (.setTcb (specPtr vc) (specPtr ptr)))).run σ1).1 := by
    unfold fl4ArchPerformInvocation NonDetE.liftE
    change (Except.ok [], σ3) ∈ ((fl4PerformVcpuInv (.setTcb (specPtr vc) (specPtr ptr)) >>= fun r => pure (Except.ok r)) σ1).1
    rw [nd_bind_oneSc hperf_eq]; exact Set.mem_singleton _
  exact ⟨xct, ptr, hw_fin, σ3, hkx, hpin, hsts_spec, hperf, J3_fin⟩

/-! ### `vcpu.write_state_from_frame` on `JStage3TA` (reused by `WriteState` 68 & `Run` 69) -/

private theorem specPtr_al3 {b : U64} (hb : Aligned b) : specPtr b &&& mask 3 = 0 := by
  apply BitVec.eq_of_toNat_eq
  have hm3 : (mask 3 : Word).toNat = 7 := by decide
  rw [BitVec.toNat_and, hm3]
  change (specPtr b).toNat &&& (2 ^ 3 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 3 : Nat) = 8 from rfl]
  rw [show (8 : Nat) = 2 ^ 3 from rfl, specPtr_mod b (by omega)]
  exact hb

private theorem nd_bind_pure_r {α : Type} (m : SMonad Unit α) (σ : Fl4SpecA64.State Unit) :
    (m >>= fun x => NonDet.pure x) σ = m σ := by
  simp only [Bind.bind, NonDet.bind, NonDet.pure]
  ext1
  · ext ⟨a, s⟩; simp
  · simp

def WfSet (vc v_tcb : U64) (b : U64) : Prop :=
  b = wa vc 16#u64 ∨ (∃ i < 64, b = vcpuRegWA vc i) ∨
    (v_tcb ≠ 0#u64 ∧ ∃ K : U64, K.val % 8 = 0 ∧ 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa v_tcb K)

private theorem wf_trans {s1 s2 s3 : S} {P : U64 → Prop}
    (h1 : WritesIn st s1 s2 P) (h2 : WritesIn st s2 s3 P) : WritesIn st s1 s3 P :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun q hqa hnf => (h2.2.2 q hqa hnf).trans (h1.2.2 q hqa hnf)⟩

private theorem vcpuSpecStep_refl (H : Heap) (σ : Fl4SpecA64.State Unit) : VcpuSpecStepA H σ σ true :=
  VcpuSpecStepA.refl H σ true

private theorem vcpuSpecStep_trans {H : Heap} {σ0 σ1 σ2 : Fl4SpecA64.State Unit}
    (h1 : VcpuSpecStepA H σ0 σ1 true) (h2 : VcpuSpecStepA H σ1 σ2 true) : VcpuSpecStepA H σ0 σ2 true := by
  refine ⟨h2.rq.trans h1.rq, h2.rls.trans h1.rls, h2.cur.trans h1.cur, h2.idle.trans h1.idle,
    h2.csc.trans h1.csc, h2.act.trans h1.act, h2.cdt.trans h1.cdt, h2.orig.trans h1.orig,
    h2.irqN.trans h1.irqN, h2.irqS.trans h1.irqS, h2.dom.trans h1.dom, h2.domT.trans h1.domT,
    h2.domI.trans h1.domI, h2.domL.trans h1.domL, h2.curT.trans h1.curT,
    h2.consT.trans h1.consT, h2.reprog.trans h1.reprog, h2.asid.trans h1.asid, h2.vcur.trans h1.vcur,
    h2.timeS.trans h1.timeS, h2.lastT.trans h1.lastT, h2.domS.trans h1.domS, h2.gvs.trans h1.gvs, fun p => ?_, fun a hne => ?_⟩
  · rcases h1.kh p with e1 | ⟨x0, x1, hk0, hk1, kf1⟩ | ⟨v0, v1, hk0, hk1, -⟩
    · rcases h2.kh p with e2 | ⟨x1, x2, hk1, hk2, kf2⟩ | ⟨v1, v2, hk1, hk2, -⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (Or.inl ⟨x1, x2, e1 ▸ hk1, hk2, kf2⟩)
      · exact Or.inr (Or.inr ⟨v1, v2, e1 ▸ hk1, hk2, trivial⟩)
    · rcases h2.kh p with e2 | ⟨x1', x2, hk1', hk2, kf2⟩ | ⟨v1, v2, hk1', -, -⟩
      · exact Or.inr (Or.inl ⟨x0, x1, hk0, e2.trans hk1, kf1⟩)
      · rw [hk1] at hk1'; cases hk1'
        exact Or.inr (Or.inl ⟨x0, x2, hk0, hk2,
          ⟨kf2.ctable.trans kf1.ctable, kf2.vtable.trans kf1.vtable, kf2.ipcfr.trans kf1.ipcfr,
           kf2.fh.trans kf1.fh, kf2.th.trans kf1.th, kf2.s2.trans kf1.s2, kf2.hv.trans kf1.hv,
           kf2.ibuf.trans kf1.ibuf, kf2.fault.trans kf1.fault, kf2.bnd.trans kf1.bnd,
           kf2.sc.trans kf1.sc, kf2.prio.trans kf1.prio, kf2.mcp.trans kf1.mcp, kf2.dom.trans kf1.dom,
           kf2.flags.trans kf1.flags, kf2.state.trans kf1.state, kf2.yield.trans kf1.yield,
           fun hs hn => kf2.vcpuNone (kf1.state.trans hs) (kf1.vcpuNone hs hn)⟩⟩)
      · rw [hk1] at hk1'; cases hk1'
    · rcases h2.kh p with e2 | ⟨x1, x2, hk1', -, -⟩ | ⟨v1', v2, hk1', hk2, -⟩
      · exact Or.inr (Or.inr ⟨v0, v1, hk0, e2.trans hk1, trivial⟩)
      · rw [hk1] at hk1'; cases hk1'
      · rw [hk1] at hk1'; cases hk1'
        exact Or.inr (Or.inr ⟨v0, v2, hk0, hk2, trivial⟩)
  · by_cases heq : σ2.machineState.underlyingMemory a = σ1.machineState.underlyingMemory a
    · exact h1.umOff a (heq ▸ hne)
    · exact h2.umOff a heq

private structure WfInv (st : machine.Store S) [L : LawfulStore st]
    (Z : XSetsA) (H : Heap) (s0 : S) (σ0 : Fl4SpecA64.State Unit)
    (vc v_tcb : U64) (s' : S) (σ' : Fl4SpecA64.State Unit) : Prop where
  hw : WritesIn st s0 s' (WfSet vc v_tcb)
  core : VcpuCoreA (L := L) Z s' σ'
  snap : VcpuStateSnapA Z.V (L.mem s') σ'
  regs : TcbRegsRelA (L.mem s') σ' Z.T
  hHS : VcpuSpecStepA H σ0 σ' true
  um : σ'.machineState.underlyingMemory = σ0.machineState.underlyingMemory

private theorem wfInv_step_vcpu {s0 s1 s2 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb : U64} (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    {v1 v2 : Fl4SpecA64.Vcpu}
    (hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v1)))
    (_hvt : v2.vcpuTcb = v1.vcpuTcb) (_hrc : v2.vcpuExt.runCaller = v1.vcpuExt.runCaller)
    (_hro : v2.vcpuExt.runOffset = v1.vcpuExt.runOffset) (_hrm : v2.vcpuExt.runOutMask = v1.vcpuExt.runOutMask)
    (_hoc : v2.vcpuExt.ownerCpu = v1.vcpuExt.ownerCpu)
    (hw12 : WritesIn st s1 s2 (WfSet vc v_tcb))
    (hC2 : VcpuCoreA (L := L) Z s2 (updKSc σ1 (specPtr vc) (.archObj (.vcpu v2))))
    (hS2 : VcpuStateSnapA Z.V (L.mem s2) (updKSc σ1 (specPtr vc) (.archObj (.vcpu v2))))
    (hreg_eq : ∀ t ∈ Z.T, ∀ r : Register, L.mem s2 (Endp.regA t (regIdxA r)) = L.mem s1 (Endp.regA t (regIdxA r))) :
    WfInv st Z H s0 σ0 vc v_tcb s2 (updKSc σ1 (specPtr vc) (.archObj (.vcpu v2))) := by
  have h12 : VcpuSpecStepA H σ1 (updKSc σ1 (specPtr vc) (.archObj (.vcpu v2))) true :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun p => by
       by_cases hp : p = specPtr vc
       · subst hp; exact Or.inr (Or.inr ⟨v1, v2, hkv1, updKSc_same _ _ _, trivial⟩)
       · exact Or.inl (updKSc_other _ hp),
     fun _ hne => absurd rfl hne⟩
  refine ⟨wf_trans inv.hw hw12, hC2, hS2, fun t ht xt hkt r => ?_, vcpuSpecStep_trans inv.hHS h12, inv.um⟩
  have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, updKSc_same] at hkt; cases hkt
  rw [updKSc_other _ hne] at hkt
  rw [hreg_eq t ht r]; exact inv.regs t ht xt hkt r

private theorem wf_wr1 {s1 : S} {b w : U64} {P : U64 → Prop} (hba : Aligned b) (hb : P b) :
    WritesIn st s1 (L.wr s1 b w) P :=
  ⟨L.ksb_wr s1 b w, L.cpu_wr s1 b w, fun _ hqa hnf => mem_wr_neA hba hqa (fun e => hnf (e ▸ hb))⟩

private theorem wfInv_reg_wr {Ub : Set U64} {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb : U64} (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    (hvc : vc ∈ Z.V) (hVcP : VcPlacedA Z OS Ub (L.ksb s0))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    {v1 : Fl4SpecA64.Vcpu} (hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v1)))
    {r : Nat} (hr : r < 64) (w : U64) (hw_u32 : r = vrVgicHcr → w.bv >>> 32 = 0) :
    WfInv st Z H s0 σ0 vc v_tcb
      (L.wr s1 (vcpuRegWA vc r) w)
      (updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet r w.bv v1)))) := by
  have hba : Aligned (vcpuRegWA vc r) := hVcP.vcPage_al (vcpuRegWA_in_vcPage hvc hr)
  have hw12 : WritesIn st s1 (L.wr s1 (vcpuRegWA vc r) w) (WfSet vc v_tcb) :=
    wf_wr1 hba (Or.inr (Or.inl ⟨r, hr, rfl⟩))
  have hne_off : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → vcpuRegWA vc r ≠ wa v o := fun v hv o ho => by
    by_cases hvv : v = vc
    · subst hvv
      exact hVcP.same_vcpu_ne hv (by rw [vcpuRegOffA_val hr]; omega) (by omega)
        (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hr] at this; omega)
    · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by rw [vcpuRegOffA_val hr]; omega) (by omega)
  have hne_tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → vcpuRegWA vc r ≠ wa t o := fun t ht o ho =>
    hVcP.disj_tcb vc hvc t ht (vcpuRegOffA r) o (by rw [vcpuRegOffA_val hr]; omega) ho
  have hmeta := fl4VcpuRegSet_pres_metaA r w.bv v1
  have hC2 : VcpuCoreA (L := L) Z (L.wr s1 (vcpuRegWA vc r) w)
      (updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet r w.bv v1)))) := by
    refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hkx, hxt, hxr⟩ := inv.core.obj v hv
      have halv := hVcP.vc_al hv
      rw [mem_wr_neA hba halv (by simpa [wa_zero2] using hne_off v hv 0#u64 (by decide)),
          mem_wr_neA hba (aligned_wa halv 24#u64 (by decide)) (hne_off v hv 24#u64 (by decide))]
      by_cases hvv : v = vc
      · subst hvv; rw [hkv1] at hkx; cases hkx
        exact ⟨fl4VcpuRegSet r w.bv v1, updKSc_same _ _ _, by rw [hmeta.1]; exact hxt,
          by rw [hmeta.2.2.1]; exact hxr⟩
      · exact ⟨x, by rw [updKSc_other _ (fun e => hvv (specPtr_inj e))]; exact hkx, hxt, hxr⟩
    · by_cases hp : p = specPtr vc
      · subst hp; exact ⟨vc, hvc, rfl⟩
      · exact inv.core.back p x (by rwa [updKSc_other _ hp] at hkp)
    · obtain ⟨xt, hkt, htv, htr⟩ := inv.core.tcb t ht
      have hta := hVcP.al_t t ht
      have hne_s : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv1] at hkt; cases hkt
      exact ⟨xt, by rw [updKSc_other _ hne_s]; exact hkt,
        by rw [mem_wr_neA hba (aligned_wa hta 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))]; exact htv,
        by unfold runVcpuA; rw [mem_wr_neA hba (aligned_wa hta 3672#u64 (by decide)) (hne_tcb t ht 3672#u64 (by decide))]; exact htr⟩
    · have hos := hVcP.disj_os _ (vcpuRegWA_in_vcPage hvc hr) y (hsub y hy)
      have haly := hVcP.al_os y (hsub y hy)
      have hcap : capAtA (L.mem (L.wr s1 (vcpuRegWA vc r) w)) y = capAtA (L.mem s1) y := by
        unfold capAtA
        rw [mem_wr_neA hba haly hos.1, mem_wr_neA hba (aligned_wa haly 8#u64 (by decide)) hos.2.1]
      rw [hcap]; exact inv.core.cap y hy
  have hS2 : VcpuStateSnapA Z.V (L.mem (L.wr s1 (vcpuRegWA vc r) w))
      (updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet r w.bv v1)))) := by
    refine ⟨fun v hv x hkx => ?_, fun v hv x hkx => ?_⟩
    · have halv := hVcP.vc_al hv
      rw [mem_wr_neA hba (aligned_wa halv 16#u64 (by decide)) (hne_off v hv 16#u64 (by decide)),
          mem_wr_neA hba (aligned_wa halv 32#u64 (by decide)) (hne_off v hv 32#u64 (by decide)),
          mem_wr_neA hba (aligned_wa halv 40#u64 (by decide)) (hne_off v hv 40#u64 (by decide)),
          mem_wr_neA hba (aligned_wa halv 8#u64 (by decide)) (hne_off v hv 8#u64 (by decide))]
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := inv.snap.snap v hv v1 hkv1
        refine ⟨fun i hi => ?_, by rw [hmeta.2.1]; exact hvp0,
          by rw [hmeta.2.2.2.1]; exact hro0, by rw [hmeta.2.2.2.2.1]; exact hrm0, how0⟩
        by_cases hir : i = r
        · subst hir; rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl, L.mem_wr_same hba,
              fl4VcpuRegGet_set_sameA v1 hr w.bv]
          split_ifs with h35
          · apply BitVec.eq_of_toNat_eq
            have hlt : w.bv.toNat < 2 ^ 32 := by
              have hshr := hw_u32 h35
              have hdiv : w.bv.toNat / 2 ^ 32 = 0 := by
                have := congrArg BitVec.toNat hshr
                rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
              exact (Nat.div_eq_zero_iff.1 hdiv).resolve_left (by decide)
            change w.bv.toNat = (ucast 64 (ucast 32 w.bv)).toNat
            unfold ucast
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
                Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
          · rfl
        · have hne : vcpuRegWA v r ≠ vcpuRegWA v i :=
            hVcP.same_vcpu_ne hv (by rw [vcpuRegOffA_val hr]; omega) (by rw [vcpuRegOffA_val hi]; omega)
              (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hr, vcpuRegOffA_val hi] at this; omega)
          rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
              mem_wr_neA hba (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) hne,
              fl4VcpuRegGet_set_otherA v1 hr hi hir w.bv]
          exact hr0 i hi
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := inv.snap.snap v hv x hkx
        refine ⟨fun i hi => ?_, hvp0, hro0, hrm0, how0⟩
        have hne : vcpuRegWA vc r ≠ vcpuRegWA v i :=
          hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by rw [vcpuRegOffA_val hr]; omega) (by rw [vcpuRegOffA_val hi]; omega)
        rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
            mem_wr_neA hba (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) hne]
        exact hr0 i hi
    · by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx; rw [hmeta.2.2.2.2.1]; exact inv.snap.mask v hv v1 hkv1
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx; exact inv.snap.mask v hv x hkx
  refine wfInv_step_vcpu inv hkv1 hmeta.1 hmeta.2.2.1 hmeta.2.2.2.1 hmeta.2.2.2.2.1 hmeta.2.2.2.2.2
    hw12 hC2 hS2 (fun t ht reg => ?_)
  obtain ⟨hK, hwa_r⟩ := regA_eq_wa_KA t reg; have hlt := regIdxA_lt reg; rw [hwa_r]
  exact mem_wr_neA hba (aligned_wa (hVcP.al_t t ht) _ (by rw [hK]; omega)) (hne_tcb t ht _ (by rw [hK]; omega))

private theorem wfInv_frame_eq {Ub : Set U64} {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb frame : U64} (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    (hvc : vc ∈ Z.V) (hVcP : VcPlacedA Z OS Ub (L.ksb s0)) (hWin : FrameWinA Ub frame)
    (hfr_al : Aligned frame)
    (hfr_disj_tcb : v_tcb ≠ 0#u64 → ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa v_tcb K)
    {k : Nat} (hk : k < 128) :
    L.mem s1 (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) = L.mem s0 (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) := by
  have hal : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) :=
    aligned_wa hfr_al _ (by
      change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega)
  exact inv.hw.mem_eq hal (fun hm => by
    have hub := hWin.2 k hk
    rcases hm with heq | ⟨i, hi, heq⟩ | ⟨hnz, K, -, hK1, hK2, heq⟩
    · exact hVcP.disj_ub _ (vcpuHdr_in_vcPage hvc (by decide) (by decide)) (heq ▸ hub)
    · exact hVcP.disj_ub _ (vcpuRegWA_in_vcPage hvc hi) (heq ▸ hub)
    · exact hfr_disj_tcb hnz k hk K hK1 hK2 heq)

private theorem wfInv_copy_range {Ub : Set U64} {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb frame lo hi : U64}
    (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    (hvc : vc ∈ Z.V) (hVcP : VcPlacedA Z OS Ub (L.ksb s0))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hWin : FrameWinA Ub frame) (hfr_al : Aligned frame)
    (hAgree : FrameInputAgreeA st s0 σ0 frame)
    (hfr_disj_tcb : v_tcb ≠ 0#u64 → ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa v_tcb K)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val < 64)
    (hno_hcr : ∀ r, lo.val ≤ r → r ≤ hi.val → r ≠ vrVgicHcr) :
    vcpu.copy_reg_range_from_frame st s1 vc frame lo hi ⦃ s2 =>
      ∃ σ2, copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange lo.val hi.val) σ1 = ({((), σ2)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb s2 σ2 ⦄ := by
  have hal3 : ∀ k < 128, bufAddr (specPtr frame) k &&& mask 3 = 0 := fun k hk => by
    rw [← specPtr_wa_wordA (by have := hWin.1; omega)]
    exact specPtr_al3 (aligned_wa hfr_al _ (by
      change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega))
  unfold vcpu.copy_reg_range_from_frame vcpu.copy_reg_range_from_frame_loop
  let Inv : (S × U64) → Prop := fun (sc, r) =>
    lo.val ≤ r.val ∧ r.val ≤ hi.val + 1 ∧
    ∃ σc, copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (List.range' lo.val (r.val - lo.val)) σ1 = ({((), σc)}, False) ∧
      WfInv st Z H s0 σ0 vc v_tcb sc σc
  let Post : S → Prop := fun s2 =>
    ∃ σ2, copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange lo.val hi.val) σ1 = ({((), σ2)}, False) ∧
      WfInv st Z H s0 σ0 vc v_tcb s2 σ2
  apply loop.spec_decr_nat (measure := fun p => hi.val + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · refine ⟨le_refl _, by omega, σ1, ?_, inv⟩
    simp [Nat.sub_self, copyRegsFromFrame, NonDet.mapMx, NonDet.pure]
  rintro ⟨sc, r⟩ ⟨hr1, hr2, σc, hsp_c, inv_c⟩
  dsimp only
  unfold vcpu.copy_reg_range_from_frame_loop.body
  by_cases hle : r ≤ hi
  · have hr_le : r.val ≤ hi.val := hle
    have hr64 : r.val < 64 := by omega
    rw [if_pos hle, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
    have hmul : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; exact congrArg (BitVec.ofNat 64) (by change r.val * 8 = 8 * r.val; omega)
    rw [hmul, wfInv_frame_eq inv_c hvc hVcP hWin hfr_al hfr_disj_tcb (by omega)]
    have hset := vcpu_reg_set_eqA (L := L) sc vc hr64 (L.mem s0 (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩))
    have hr_of : (⟨BitVec.ofNat 64 r.val⟩ : U64) = r := UScalar.eq_of_val_eq (by
      change (BitVec.ofNat 64 r.val).toNat = r.val; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hr_of] at hset; rw [hset, bind_ok]
    have hadd : r + 1#u64 = ok ⟨BitVec.ofNat 64 (r.val + 1)⟩ := u64_add_ok (by change r.val + 1 < 2 ^ 64; omega)
    rw [hadd, bind_ok, WP.spec_ok]
    have hr1_val : (⟨BitVec.ofNat 64 (r.val + 1)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨vc_obj, hkv_c, -, -⟩ := inv_c.core.obj vc hvc
    have inv_n := wfInv_reg_wr inv_c hvc hVcP hsub hkv_c hr64 (L.mem s0 (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩))
      (fun e => absurd e (hno_hcr r.val hr1 hr_le))
    have hload : loadWordOffs (Z := Unit) (specPtr frame) r.val σc =
        ({((L.mem s0 (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩)).bv, σc)}, False) := by
      rw [Vcpu.loadWordOffs_eqA (specPtr frame) r.val σc (hal3 r.val (by omega)),
          inv_c.um, ← hAgree r.val (by omega)]
    refine ⟨⟨by rw [hr1_val]; omega, by rw [hr1_val]; omega, _, ?_, inv_n⟩, by dsimp only; rw [hr1_val]; omega⟩
    rw [hr1_val, show r.val + 1 - lo.val = (r.val - lo.val) + 1 by omega, List.range'_concat]
    unfold copyRegsFromFrame at hsp_c ⊢
    rw [mapMx_appendA, nd_bind_oneSc hsp_c]
    simp only [NonDet.mapMx, NonDet.pure]
    have hidx : lo.val + 1 * (r.val - lo.val) = r.val := by omega
    rw [hidx]
    change (((loadWordOffs (specPtr frame) r.val >>= fun w => fl4VcpuSet (specPtr vc) r.val w) >>= fun _ => pure ()) σc) = _
    rw [nd_bind_assocSc, nd_bind_oneSc hload, nd_bind_oneSc (fl4VcpuSet_eqA r.val _ hkv_c)]; rfl
  · rw [if_neg hle, WP.spec_ok]
    have hr_eq : r.val = hi.val + 1 := by
      have : ¬ r.val ≤ hi.val := hle; omega
    refine ⟨σc, ?_, inv_c⟩
    have hidx_eq : idxRange lo.val hi.val = List.range' lo.val (r.val - lo.val) := by
      unfold idxRange; congr 1; omega
    rwa [hidx_eq]

private theorem wfInv_write_lrs {Ub : Set U64} {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb : U64}
    (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    (hvc : vc ∈ Z.V) (hVcP : VcPlacedA Z OS Ub (L.ksb s0))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    {arr : Array U64 16#usize} {lrsList : List Word}
    (hlen : lrsList.length = fl4NumLrs)
    (harr : ∀ j, j < fl4NumLrs → (arr.val[j]!).bv = lrsList[j]!) :
    vcpu.write_state_from_frame_loop0 st s1 vc arr ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 ⦃ s2 =>
      ∃ σ2, NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w)
          ((List.range fl4NumLrs).zip lrsList) σ1 = ({((), σ2)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb s2 σ2 ⦄ := by
  have hlrs16 : fl4NumLrs ≤ 16 := fl4NumLrs_le_16
  have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
    change (BitVec.ofNat 64 fl4NumLrs).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold vcpu.write_state_from_frame_loop0
  let Inv : (S × U64) → Prop := fun (sc, i) =>
    i.val ≤ fl4NumLrs ∧
    ∃ σc, NonDet.mapMx (fun (j, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + j) w)
        ((List.range i.val).zip (lrsList.take i.val)) σ1 = ({((), σc)}, False) ∧
      WfInv st Z H s0 σ0 vc v_tcb sc σc
  let Post : S → Prop := fun s2 =>
    ∃ σ2, NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w)
        ((List.range fl4NumLrs).zip lrsList) σ1 = ({((), σ2)}, False) ∧
      WfInv st Z H s0 σ0 vc v_tcb s2 σ2
  apply loop.spec_decr_nat (measure := fun p => fl4NumLrs - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨Nat.zero_le _, σ1, rfl, inv⟩
  rintro ⟨sc, i⟩ ⟨hle, σc, hsp_c, inv_c⟩
  dsimp only
  unfold vcpu.write_state_from_frame_loop0.body
  by_cases hlt : i < ⟨BitVec.ofNat 64 fl4NumLrs⟩
  · have hilt : i.val < fl4NumLrs := by change i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val at hlt; omega
    have hi16 : i < 16#u64 := by change i.val < 16; omega
    rw [if_pos hlt, if_pos hi16, lift_ok2, bind_ok, lift_ok2, bind_ok]
    have hcast_val : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      change i.val % 2 ^ System.Platform.numBits = i.val
      exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)
    have harr_len : arr.length = 16 := arr.property
    refine WP.spec_bind (Array.index_usize_spec arr (UScalar.cast .Usize i) (by rw [hcast_val]; omega)) ?_
    rintro w hw_eq
    have hw_bv : w.bv = lrsList[i.val]! := by
      have h1 : w = arr.val[i.val]! := by
        have hvl : arr.val.length = 16 := arr.property
        rw [hw_eq, ← getElem!_pos arr.val (UScalar.cast .Usize i).val (by rw [hcast_val, hvl]; omega), hcast_val]
      rw [h1]; exact harr i.val hilt
    have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
      rw [wa_valP]
      have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    have hr64 : vrVgicLr0 + i.val < 64 := by unfold vrVgicLr0; omega
    have hr_eq : wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i = ⟨BitVec.ofNat 64 (vrVgicLr0 + i.val)⟩ :=
      UScalar.eq_of_val_eq (by rw [hr_val]; change _ = (BitVec.ofNat 64 _).toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hr_eq, vcpu_reg_set_eqA sc vc hr64 _, bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨vc_obj, hkv_c, -, -⟩ := inv_c.core.obj vc hvc
    have inv_n := wfInv_reg_wr inv_c hvc hVcP hsub hkv_c hr64 w
      (fun e => by unfold vrVgicLr0 vrVgicHcr at e; omega)
    refine ⟨⟨by rw [hi1_val]; omega, _, ?_, inv_n⟩, by dsimp only; rw [hi1_val]; omega⟩
    rw [hi1_val, List.range_succ, List.take_succ_eq_append_getElem (by omega : i.val < lrsList.length),
        List.zip_append (by simp [List.length_take]; omega), mapMx_appendA, nd_bind_oneSc hsp_c]
    simp only [List.zip_cons_cons, List.zip_nil_right, NonDet.mapMx, NonDet.pure]
    have hel : lrsList[i.val] = w.bv := by
      rw [hw_bv]; exact (getElem!_pos lrsList i.val (by omega)).symm
    rw [hel]
    change (fl4VcpuSet (specPtr vc) (vrVgicLr0 + i.val) w.bv >>= fun _ => pure ()) σc = _
    rw [nd_bind_oneSc (fl4VcpuSet_eqA (vrVgicLr0 + i.val) _ hkv_c)]; rfl
  · rw [if_neg hlt, WP.spec_ok]
    have hi_eq : i.val = fl4NumLrs := by
      have : ¬ i.val < fl4NumLrs := by intro h; exact hlt (by change i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val; omega)
      omega
    refine ⟨σc, ?_, inv_c⟩
    rwa [hi_eq, show lrsList.take fl4NumLrs = lrsList from List.take_of_length_le (by omega)] at hsp_c

set_option maxHeartbeats 600000 in
private theorem wfInv_write_gprs {Ub : Set U64} {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc v_tcb frame : U64}
    (inv : WfInv st Z H s0 σ0 vc v_tcb s1 σ1)
    (hvc : vc ∈ Z.V) (hvtT : v_tcb ∈ Z.T) (hvt_nz : v_tcb ≠ 0#u64)
    (hVcP : VcPlacedA Z OS Ub (L.ksb s0)) (hU : UbFootDisjAtA Z OS Ub (L.ksb s0))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hWin : FrameWinA Ub frame) (hfr_al : Aligned frame)
    (hAgree : FrameInputAgreeA st s0 σ0 frame)
    (hfr_disj_tcb : v_tcb ≠ 0#u64 → ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa v_tcb K)
    (hDisjTcb : ∀ t1 ∈ Z.T, ∀ t2 ∈ Z.T, t1 ≠ t2 → t1.val + 4096 ≤ t2.val ∨ t2.val + 4096 ≤ t1.val) :
    (do
      let s2 ← vcpu.write_state_from_frame_loop1 st s1 (wa frame 512#u64) v_tcb 0#u64
      let pc ← obj.Tcb.reg st v_tcb s2 layout.reg.ELR_EL1
      obj.Tcb.set_reg st v_tcb s2 layout.reg.FAULT_IP pc) ⦃ s3 =>
      ∃ σ3, (do
          NonDet.mapMx (fun (i, r) => do
            let w ← loadWordOffs (Z := Unit) (specPtr frame) (64 + i)
            asUser (specPtr v_tcb) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
            ((List.range fl4UserRegs.length).zip fl4UserRegs)
          asUser (specPtr v_tcb) do
            let pc ← getRegister nextInstructionRegister
            setRegister faultRegister pc) σ1 = ({((), σ3)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb s3 σ3 ⦄ := by
  have hta : TcbAddr v_tcb := hU.tcb_al v_tcb hvtT
  have hal_t : Aligned v_tcb := by unfold Aligned; have := hta.align; omega
  have hal3 : ∀ k < 128, bufAddr (specPtr frame) k &&& mask 3 = 0 := fun k hk => by
    rw [← specPtr_wa_wordA (by have := hWin.1; omega)]
    exact specPtr_al3 (aligned_wa hfr_al _ (by
      change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega))
  have hstep_reg : ∀ (sc : S) (σc : Fl4SpecA64.State Unit)
      (invc : WfInv st Z H s0 σ0 vc v_tcb sc σc) (r : Register) (w : U64),
      ∃ σn, asUser (Z := Unit) (specPtr v_tcb) (setRegister r w.bv) σc = ({((), σn)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb (L.wr sc (Endp.regA v_tcb (regIdxA r)) w) σn := by
    intro sc σc invc r w
    obtain ⟨xc, hkc, htv_c, htr_c⟩ := invc.core.tcb v_tcb hvtT
    obtain ⟨hK, hwa_r⟩ := regA_eq_wa_KA v_tcb r
    set Kr : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)
    have hlt := regIdxA_lt r
    have hKr_val : Kr.val = 256 + (regIdxA r).val * 8 := hK
    have hal_r : Aligned (Endp.regA v_tcb (regIdxA r)) := by
      rw [hwa_r]; exact aligned_wa hal_t Kr (by rw [hKr_val]; omega)
    have hw12 : WritesIn st sc (L.wr sc (Endp.regA v_tcb (regIdxA r)) w) (WfSet vc v_tcb) := by
      rw [hwa_r]; exact wf_wr1 (hwa_r ▸ hal_r) (Or.inr (Or.inr ⟨hvt_nz, Kr, by rw [hKr_val]; omega, by omega, by omega, rfl⟩))
    set uc' : UserContext := { xc.tcbArch.tcbContext with userRegs := Function.update xc.tcbArch.tcbContext.userRegs r w.bv }
    have hasu : asUser (Z := Unit) (specPtr v_tcb) (setRegister r w.bv) σc = ({((), ctxUpdA σc (specPtr v_tcb) xc uc')}, False) :=
      asUser_setReg_oneA hkc r w.bv
    have hne_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → Endp.regA v_tcb (regIdxA r) ≠ wa v o := fun v hv o ho => by
      rw [hwa_r]; exact (hVcP.disj_tcb v hv v_tcb hvtT o Kr ho (by omega)).symm
    have hne_t : ∀ t ∈ Z.T, ∀ o : U64, (t = v_tcb → o.val < 256 ∨ 3328 ≤ o.val) → o.val < 4096 →
        Endp.regA v_tcb (regIdxA r) ≠ wa t o := fun t ht o ho1 ho2 e => by
      rw [hwa_r] at e
      have hft := hta.fits
      have hft2 := (hU.tcb_al t ht).fits
      have h1 : (wa v_tcb Kr).val = v_tcb.val + (256 + (regIdxA r).val * 8) := by
        rw [wa_valP, hKr_val]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (wa t o).val = t.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hv := congrArg UScalar.val e; rw [h1, h2] at hv
      by_cases ht_eq : t = v_tcb
      · subst ht_eq; have := ho1 rfl; omega
      · have := hDisjTcb v_tcb hvtT t ht (Ne.symm ht_eq); omega
    have hkh_ctx : ∀ p, (ctxUpdA σc (specPtr v_tcb) xc uc').kheap p =
        if p = specPtr v_tcb then some (.tcb { xc with tcbArch := { xc.tcbArch with tcbContext := uc' } }) else σc.kheap p := fun p => by
      unfold ctxUpdA setObjA; dsimp only
      by_cases hp : p = specPtr v_tcb
      · subst hp; simp [Function.update_self]
      · simp [hp, Function.update_of_ne]
    have hC2 : VcpuCoreA (L := L) Z (L.wr sc (Endp.regA v_tcb (regIdxA r)) w)
        (ctxUpdA σc (specPtr v_tcb) xc uc') := by
      refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, fun y hy => ?_⟩
      · obtain ⟨xv, hkv, hxt, hxr⟩ := invc.core.obj v hv
        have hne_s : specPtr v ≠ specPtr v_tcb := fun e => by rw [e, hkc] at hkv; cases hkv
        have halv := hVcP.vc_al hv
        refine ⟨xv, by rw [hkh_ctx, if_neg hne_s]; exact hkv, ?_, ?_⟩
        · rw [mem_wr_neA hal_r halv (by simpa [wa_zero2] using hne_vc v hv 0#u64 (by decide))]; exact hxt
        · rw [mem_wr_neA hal_r (aligned_wa halv 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide))]; exact hxr
      · have hne_s : p ≠ specPtr v_tcb := fun e => by rw [e, hkh_ctx, if_pos rfl] at hkp; cases hkp
        exact invc.core.back p x (by rwa [hkh_ctx, if_neg hne_s] at hkp)
      · obtain ⟨xt, hkt, htv, htr⟩ := invc.core.tcb t ht
        have halt := hVcP.al_t t ht
        have htv' : xt.tcbArch.tcbVcpu = optRefA (L.mem (L.wr sc (Endp.regA v_tcb (regIdxA r)) w) (wa t 3664#u64)) := by
          rw [mem_wr_neA hal_r (aligned_wa halt 3664#u64 (by decide)) (hne_t t ht 3664#u64 (fun _ => by decide) (by decide))]; exact htv
        have htr' : xt.tcbExt.tcbRunVcpu = optRefA (L.mem (L.wr sc (Endp.regA v_tcb (regIdxA r)) w) (runVcpuA t)) := by
          unfold runVcpuA at htr ⊢
          rw [mem_wr_neA hal_r (aligned_wa halt 3672#u64 (by decide)) (hne_t t ht 3672#u64 (fun _ => by decide) (by decide))]; exact htr
        by_cases ht_eq : t = v_tcb
        · subst ht_eq; rw [hkc] at hkt; cases hkt
          exact ⟨{ xc with tcbArch := { xc.tcbArch with tcbContext := uc' } }, by rw [hkh_ctx, if_pos rfl], htv', htr'⟩
        · exact ⟨xt, by rw [hkh_ctx, if_neg (fun e => ht_eq (specPtr_inj e))]; exact hkt, htv', htr'⟩
      · have hos := hU.tcb_offOs v_tcb hvtT Kr (by omega) (by omega) y (hsub y hy)
        have haly := hVcP.al_os y (hsub y hy)
        have hcap : capAtA (L.mem (L.wr sc (Endp.regA v_tcb (regIdxA r)) w)) y = capAtA (L.mem sc) y := by
          unfold capAtA; rw [hwa_r]
          rw [mem_wr_neA (hwa_r ▸ hal_r) haly hos.1,
              mem_wr_neA (hwa_r ▸ hal_r) (aligned_wa haly 8#u64 (by decide)) hos.2.1]
        rw [hcap]; exact invc.core.cap y hy
    have hS2 : VcpuStateSnapA Z.V (L.mem (L.wr sc (Endp.regA v_tcb (regIdxA r)) w))
        (ctxUpdA σc (specPtr v_tcb) xc uc') := by
      refine ⟨fun v hv x hkx => ?_, fun v hv x hkx => ?_⟩
      · have hne_s : specPtr v ≠ specPtr v_tcb := fun e => by rw [e, hkh_ctx, if_pos rfl] at hkx; cases hkx
        rw [hkh_ctx, if_neg hne_s] at hkx
        have halv := hVcP.vc_al hv
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := invc.snap.snap v hv x hkx
        refine ⟨fun i hi => ?_,
          by rw [mem_wr_neA hal_r (aligned_wa halv 16#u64 (by decide)) (hne_vc v hv 16#u64 (by decide))]; exact hvp0,
          by rw [mem_wr_neA hal_r (aligned_wa halv 32#u64 (by decide)) (hne_vc v hv 32#u64 (by decide))]; exact hro0,
          by rw [mem_wr_neA hal_r (aligned_wa halv 40#u64 (by decide)) (hne_vc v hv 40#u64 (by decide))]; exact hrm0,
          by rw [mem_wr_neA hal_r (aligned_wa halv 8#u64 (by decide)) (hne_vc v hv 8#u64 (by decide))]; exact how0⟩
        rcases vcpuRegWA_in_vcPage hv hi with ⟨v', hv', ov, hov, -, heq⟩
        rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
            mem_wr_neA hal_r (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (heq ▸ hne_vc v' hv' ov hov)]
        exact hr0 i hi
      · have hne_s : specPtr v ≠ specPtr v_tcb := fun e => by rw [e, hkh_ctx, if_pos rfl] at hkx; cases hkx
        rw [hkh_ctx, if_neg hne_s] at hkx; exact invc.snap.mask v hv x hkx
    have h12 : VcpuSpecStepA H σc (ctxUpdA σc (specPtr v_tcb) xc uc') true :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       fun p => by
         by_cases hp : p = specPtr v_tcb
         · subst hp; exact Or.inr (Or.inl ⟨xc, { xc with tcbArch := { xc.tcbArch with tcbContext := uc' } },
             hkc, by rw [hkh_ctx, if_pos rfl],
             ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩⟩)
         · exact Or.inl (by rw [hkh_ctx, if_neg hp]),
       fun _ hne => absurd rfl hne⟩
    refine ⟨ctxUpdA σc (specPtr v_tcb) xc uc', hasu,
      wf_trans invc.hw hw12, hC2, hS2, fun t ht xt hkt reg => ?_, vcpuSpecStep_trans invc.hHS h12, invc.um⟩
    by_cases ht_eq : t = v_tcb
    · subst ht_eq; rw [hkh_ctx, if_pos rfl] at hkt; cases hkt
      by_cases hrr : reg = r
      · subst hrr; rw [L.mem_wr_same hal_r]; simp [uc']
      · obtain ⟨hKrr, hwa_rr⟩ := regA_eq_wa_KA t reg; have hltr := regIdxA_lt reg
        set Kreg : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA reg) 8#u64)
        have hne_rr : Endp.regA t (regIdxA r) ≠ Endp.regA t (regIdxA reg) := fun e => hrr (by
          rw [hwa_r, hwa_rr] at e
          have h1 : (wa t Kr).val = t.val + (256 + (regIdxA r).val * 8) := by rw [wa_valP, hKr_val]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
          have h2 : (wa t Kreg).val = t.val + (256 + (regIdxA reg).val * 8) := by rw [wa_valP, hKrr]; exact Nat.mod_eq_of_lt (by have := hta.fits; omega)
          have hv := congrArg UScalar.val e; rw [h1, h2] at hv
          have hi_eq : (regIdxA r).val = (regIdxA reg).val := by omega
          have := congrArg idxRegA hi_eq; simpa [idxRegA_regIdxA] using this.symm)
        rw [mem_wr_neA hal_r (by rw [hwa_rr]; exact aligned_wa hal_t Kreg (by rw [hKrr]; omega)) hne_rr]
        simp [uc', Function.update_of_ne hrr]; exact invc.regs t ht xc hkc reg
    · rw [hkh_ctx, if_neg (fun e => ht_eq (specPtr_inj e))] at hkt
      obtain ⟨hKrr, hwa_rr⟩ := regA_eq_wa_KA t reg; have hltr := regIdxA_lt reg
      set Kreg : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA reg) 8#u64)
      rw [mem_wr_neA hal_r (by rw [hwa_rr]; exact aligned_wa (hVcP.al_t t ht) Kreg (by rw [hKrr]; omega))
          (by rw [hwa_rr]; exact hne_t t ht Kreg (fun e => absurd e ht_eq) (by rw [hKrr]; omega))]
      exact invc.regs t ht xt hkt reg
  have hloop : vcpu.write_state_from_frame_loop1 st s1 (wa frame 512#u64) v_tcb 0#u64 ⦃ s2 =>
      ∃ σ2, NonDet.mapMx (fun (i, r) => do
          let w ← loadWordOffs (Z := Unit) (specPtr frame) (64 + i)
          asUser (specPtr v_tcb) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
          ((List.range fl4UserRegs.length).zip fl4UserRegs) σ1 = ({((), σ2)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb s2 σ2 ⦄ := by
    have hlen37 : fl4UserRegs.length = 37 := rfl
    unfold vcpu.write_state_from_frame_loop1
    let Inv : (S × U64) → Prop := fun (sc, i) =>
      i.val ≤ 37 ∧
      ∃ σc, NonDet.mapMx (fun (j, r) => do
          let w ← loadWordOffs (Z := Unit) (specPtr frame) (64 + j)
          asUser (specPtr v_tcb) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
          ((List.range i.val).zip (fl4UserRegs.take i.val)) σ1 = ({((), σc)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb sc σc
    let Post : S → Prop := fun s2 =>
      ∃ σ2, NonDet.mapMx (fun (i, r) => do
          let w ← loadWordOffs (Z := Unit) (specPtr frame) (64 + i)
          asUser (specPtr v_tcb) (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
          ((List.range fl4UserRegs.length).zip fl4UserRegs) σ1 = ({((), σ2)}, False) ∧
        WfInv st Z H s0 σ0 vc v_tcb s2 σ2
    apply loop.spec_decr_nat (measure := fun p => 37 - p.2.val) (inv := Inv) (post := Post)
    swap
    · exact ⟨Nat.zero_le _, σ1, rfl, inv⟩
    rintro ⟨sc, i⟩ ⟨hle, σc, hsp_c, inv_c⟩
    dsimp only
    unfold vcpu.write_state_from_frame_loop1.body
    by_cases hlt : i < layout.reg.COUNT
    · have hilt : i.val < 37 := by unfold layout.reg.COUNT at hlt; exact hlt
      rw [if_pos hlt, u64_mul_ok (by change i.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
      have hwa_g : wa (wa frame 512#u64) ⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ =
          wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ := UScalar.eq_of_val_eq (by
        have hfit := hWin.1
        rw [wa_valP, wa_valP, wa_valP]
        change ((frame.val + 512) % 2 ^ 64 + (BitVec.ofNat 64 (i.val * 8)).toNat) % 2 ^ 64 =
          (frame.val + (BitVec.ofNat 64 (8 * (64 + i.val))).toNat) % 2 ^ 64
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; congr 1; omega)
      rw [hwa_g, wfInv_frame_eq inv_c hvc hVcP hWin hfr_al hfr_disj_tcb (by omega)]
      set w0 := L.mem s0 (wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩)
      have hreg_el : fl4UserRegs[i.val]'(by rw [hlen37]; exact hilt) = idxRegA i.val := by
        have : i.val < 37 := hilt; interval_cases (i.val) <;> rfl
      have hidx_i : regIdxA (idxRegA i.val) = i := by
        have h1 : (regIdxA (idxRegA i.val)).val = i.val := by
          have : i.val < 37 := hilt; interval_cases (i.val) <;> rfl
        exact UScalar.eq_of_val_eq h1
      have hsan : (if i = layout.reg.SPSR_EL1 then regs.sanitise_vcpu_spsr w0 else ok w0) =
          ok (⟨if idxRegA i.val = Register.spsrEl1 then sanitiseVcpuSpsr w0.bv else w0.bv⟩ : U64) := by
        by_cases hs : i = layout.reg.SPSR_EL1
        · subst hs; rw [if_pos rfl, sanitise_vcpu_spsr_eqA]
          have : idxRegA layout.reg.SPSR_EL1.val = Register.spsrEl1 := by unfold layout.reg.SPSR_EL1 idxRegA; rfl
          rw [this, if_pos rfl]
        · rw [if_neg hs]
          have hne : idxRegA i.val ≠ Register.spsrEl1 := fun e => hs (by rw [← hidx_i, e]; unfold regIdxA layout.reg.SPSR_EL1; rfl)
          rw [if_neg hne]
      rw [hsan, bind_ok, eq_of_spec_fd (obj.Tcb.set_reg.spec sc v_tcb i _), bind_ok,
          u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      obtain ⟨σn, hasu, inv_n⟩ := hstep_reg sc σc inv_c (idxRegA i.val) _
      rw [hidx_i] at inv_n
      have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
        change (BitVec.ofNat 64 (i.val + 1)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hload : loadWordOffs (Z := Unit) (specPtr frame) (64 + i.val) σc = ({(w0.bv, σc)}, False) := by
        rw [Vcpu.loadWordOffs_eqA (specPtr frame) (64 + i.val) σc (hal3 (64 + i.val) (by omega)),
            inv_c.um, ← hAgree (64 + i.val) (by omega)]
      refine ⟨⟨by rw [hi1_val]; omega, σn, ?_, inv_n⟩, by dsimp only; rw [hi1_val]; omega⟩
      rw [hi1_val, List.range_succ, List.take_succ_eq_append_getElem (by rw [hlen37]; exact hilt),
          List.zip_append (by simp [List.length_take, hlen37]; omega), mapMx_appendA, nd_bind_oneSc hsp_c]
      simp only [List.zip_cons_cons, List.zip_nil_right, NonDet.mapMx, hreg_el]
      change ((loadWordOffs (specPtr frame) (64 + i.val) >>= fun w =>
        asUser (specPtr v_tcb) (setRegister (idxRegA i.val) (if idxRegA i.val = Register.spsrEl1 then sanitiseVcpuSpsr w else w))) >>=
        fun _ => NonDet.pure ()) σc = _
      rw [nd_bind_assocSc, nd_bind_oneSc hload, nd_bind_oneSc hasu]; rfl
    · rw [if_neg hlt, WP.spec_ok]
      have hi_eq : i.val = 37 := by
        have : ¬ i.val < 37 := fun h => hlt (by unfold layout.reg.COUNT; exact h); omega
      refine ⟨σc, ?_, inv_c⟩
      rwa [hi_eq, show fl4UserRegs.take 37 = fl4UserRegs from List.take_of_length_le (by rw [hlen37])] at hsp_c
  refine WP.spec_bind hloop ?_
  rintro s2 ⟨σ2, hsp2, inv2⟩
  rw [eq_of_spec_fd (obj.Tcb.reg.spec s2 v_tcb layout.reg.ELR_EL1), bind_ok,
      eq_of_spec_fd (obj.Tcb.set_reg.spec s2 v_tcb layout.reg.FAULT_IP _), WP.spec_ok]
  obtain ⟨x2, hk2, -, -⟩ := inv2.core.tcb v_tcb hvtT
  have hpc_eq : (L.mem s2 (Endp.regA v_tcb layout.reg.ELR_EL1)).bv =
      x2.tcbArch.tcbContext.userRegs nextInstructionRegister := by
    have h1 := inv2.regs v_tcb hvtT x2 hk2 nextInstructionRegister
    simpa [nextInstructionRegister, regIdxA, layout.reg.ELR_EL1] using h1
  have hfip_eq : layout.reg.FAULT_IP = regIdxA faultRegister := by unfold layout.reg.FAULT_IP regIdxA faultRegister; rfl
  rw [hfip_eq]
  obtain ⟨σ3, hasu3, inv3⟩ := hstep_reg s2 σ2 inv2 faultRegister (L.mem s2 (Endp.regA v_tcb layout.reg.ELR_EL1))
  refine ⟨σ3, ?_, inv3⟩
  rw [nd_bind_oneSc hsp2]
  have hasu_eq : (asUser (Z := Unit) (specPtr v_tcb) do
      let pc ← getRegister nextInstructionRegister
      setRegister faultRegister pc) σ2 =
    asUser (Z := Unit) (specPtr v_tcb) (setRegister faultRegister (x2.tcbArch.tcbContext.userRegs nextInstructionRegister)) σ2 := by
    have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr v_tcb)) σ2 = ({(x2, σ2)}, False) := by
      simp [NonDet.getsThe, getTcb, readObject, hk2, NonDet.assertOpt]; rfl
    have hpure : ∀ {α} (x : α), (pure x : SMonad Unit α) σ2 = ({(x, σ2)}, False) := fun _ => rfl
    unfold asUser
    rw [nd_bind_oneSc hg, nd_bind_oneSc (hpure _), nd_bind_oneSc hg, nd_bind_oneSc (hpure _)]
    congr 1; congr 1
    unfold getRegister setRegister nextInstructionRegister faultRegister archTcbContextGet
    simp [Bind.bind, NonDet.instMonad, NonDet.bind, NonDet.gets, NonDet.modify]
  rw [hasu_eq, ← hpc_eq]; exact hasu3

private theorem copyRegsFromFrame_lrs_comm2 {vc frame : ObjRef} {σ : Fl4SpecA64.State Unit}
    {v : Fl4SpecA64.Vcpu} (hkv : σ.kheap vc = some (.archObj (.vcpu v)))
    (hal : ∀ k < 128, bufAddr frame k &&& mask 3 = 0)
    (lrs : List (Nat × Word)) (hlrs : ∀ p ∈ lrs, p.1 < 16)
    (regs : List Nat) (hregs : ∀ r ∈ regs, r < 48) :
    (do NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs
        copyRegsFromFrame (Z := Unit) vc frame regs) σ =
    (do copyRegsFromFrame (Z := Unit) vc frame regs
        NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs) σ := by
  have h1 : ∀ (r : Nat) (w : Word) (σ0 : Fl4SpecA64.State Unit) (v0 : Fl4SpecA64.Vcpu),
      σ0.kheap vc = some (.archObj (.vcpu v0)) → r < 48 →
      (do NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs
          fl4VcpuSet (Z := Unit) vc r w) σ0 =
      (do fl4VcpuSet (Z := Unit) vc r w
          NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs) σ0 := by
    intro r w
    induction lrs with
    | nil =>
      intro σ0 v0 hkv0 _
      simp only [NonDet.mapMx, NonDet.pure]
      rw [nd_bind_oneSc (m := NonDet.pure ()) rfl]
      change fl4VcpuSet vc r w σ0 = (fl4VcpuSet vc r w >>= fun _ => NonDet.pure ()) σ0
      rw [nd_bind_oneSc (fl4VcpuSet_eqA r w hkv0)]; exact fl4VcpuSet_eqA r w hkv0
    | cons hd tl ih =>
      intro σ0 v0 hkv0 hr48
      have hhd : hd.1 < 16 := hlrs hd (by simp)
      have htl : ∀ p ∈ tl, p.1 < 16 := fun p hp => hlrs p (by simp [hp])
      change ((fl4VcpuSet vc (vrVgicLr0 + hd.1) hd.2 >>= fun _ =>
        NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet vc (vrVgicLr0 + p.1) p.2) tl) >>= fun _ =>
        fl4VcpuSet vc r w) σ0 =
        (fl4VcpuSet vc r w >>= fun _ =>
        fl4VcpuSet vc (vrVgicLr0 + hd.1) hd.2 >>= fun _ =>
        NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet vc (vrVgicLr0 + p.1) p.2) tl) σ0
      rw [nd_bind_assocSc, nd_bind_oneSc (fl4VcpuSet_eqA _ _ hkv0),
          ih htl _ _ (updKSc_same _ _ _) hr48,
          nd_bind_oneSc (fl4VcpuSet_eqA r w (updKSc_same _ _ _)),
          nd_bind_oneSc (fl4VcpuSet_eqA r w hkv0),
          nd_bind_oneSc (fl4VcpuSet_eqA _ _ (updKSc_same _ _ _))]
      have hcomm := fl4VcpuRegSet_comm (i := r) (j := vrVgicLr0 + hd.1) (by omega) (by unfold vrVgicLr0; omega) (by unfold vrVgicLr0; omega) w hd.2 v0
      simp only [updKSc, Function.update_idem, hcomm]
  induction regs generalizing σ v with
  | nil =>
    simp only [copyRegsFromFrame, NonDet.mapMx, NonDet.pure]
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl]
    change (NonDet.mapMx _ lrs >>= fun _ => NonDet.pure ()) σ = NonDet.mapMx _ lrs σ
    exact (nd_bind_pure_r _ σ)
  | cons r tl ih =>
    have hr48 : r < 48 := hregs r (by simp)
    have htl : ∀ r' ∈ tl, r' < 48 := fun r' hr' => hregs r' (by simp [hr'])
    have hload := Vcpu.loadWordOffs_eqA frame r σ (hal r (by omega))
    have hlrs_eval : ∃ v', NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs σ =
        ({((), updKSc σ vc (.archObj (.vcpu v')))}, False) := by
      clear ih h1 hregs hr48 htl hload
      induction lrs generalizing σ v with
      | nil =>
        have hu : Function.update σ.kheap vc (some (.archObj (.vcpu v))) = σ.kheap := by
          funext p; by_cases hp : p = vc
          · subst hp; simp [hkv]
          · simp [hp]
        exact ⟨v, by simp [NonDet.mapMx, NonDet.pure, updKSc, hu]⟩
      | cons p ps ihp =>
        obtain ⟨v', hv'⟩ := ihp (fun q hq => hlrs q (by simp [hq])) (updKSc_same _ _ _)
        refine ⟨v', ?_⟩
        change (fl4VcpuSet vc (vrVgicLr0 + p.1) p.2 >>= fun _ => NonDet.mapMx _ ps) σ = _
        rw [nd_bind_oneSc (fl4VcpuSet_eqA _ _ hkv)]
        simpa [updKSc, Function.update_idem] using hv'
    obtain ⟨vL, hvL⟩ := hlrs_eval
    unfold copyRegsFromFrame
    change (NonDet.mapMx _ lrs >>= fun _ => (loadWordOffs frame r >>= fun w => fl4VcpuSet vc r w) >>= fun _ => copyRegsFromFrame vc frame tl) σ =
      (((loadWordOffs frame r >>= fun w => fl4VcpuSet vc r w) >>= fun _ => copyRegsFromFrame vc frame tl) >>= fun _ => NonDet.mapMx _ lrs) σ
    rw [nd_bind_oneSc hvL, nd_bind_assocSc, nd_bind_oneSc (Vcpu.loadWordOffs_eqA frame r _ (hal r (by omega))),
        show (updKSc σ vc (.archObj (.vcpu vL))).machineState.underlyingMemory = σ.machineState.underlyingMemory from rfl,
        nd_bind_assocSc, nd_bind_assocSc, nd_bind_oneSc hload,
        nd_bind_oneSc (fl4VcpuSet_eqA r _ hkv)]
    have hstep := h1 r (loadWordAt σ.machineState.underlyingMemory (bufAddr frame r)) σ v hkv hr48
    rw [nd_bind_oneSc hvL, fl4VcpuSet_eqA r _ (updKSc_same _ _ _),
        nd_bind_oneSc (fl4VcpuSet_eqA r _ hkv)] at hstep
    rw [← ih (updKSc_same _ _ _) htl]
    have hstep' : (NonDet.mapMx (fun (p : Nat × Word) => fl4VcpuSet (Z := Unit) vc (vrVgicLr0 + p.1) p.2) lrs >>= fun _ =>
        copyRegsFromFrame (Z := Unit) vc frame tl) (updKSc σ vc (.archObj (.vcpu (fl4VcpuRegSet r (loadWordAt σ.machineState.underlyingMemory (bufAddr frame r)) v)))) =
        (copyRegsFromFrame (Z := Unit) vc frame tl) (updKSc (updKSc σ vc (.archObj (.vcpu vL))) vc (.archObj (.vcpu (fl4VcpuRegSet r (loadWordAt σ.machineState.underlyingMemory (bufAddr frame r)) vL)))) := by
      rw [nd_bind_oneSc hstep.symm]
    rw [nd_bind_oneSc (fl4VcpuSet_eqA r _ (updKSc_same _ _ _))]
    exact hstep'.symm

set_option maxHeartbeats 800000 in
/-- **`vcpu.write_state_from_frame` on `JStage3TA`** (zero global `FrameMemRelA`; slice-local
`FrameInputAgreeA` `[scope limit]` when `mask ≠ 0`). Reused by `WriteState` (68) and `Run` (69). -/
theorem vcpu_write_state_from_frame_stage3TA {ar : machine.Arch A} {Ub : Set U64}
    [J7PpA st J7] [J7FrA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z OS Bf s σ)
    (hP : VcpuPlatAgreeA ar) (hVcP : VcPlacedA Z OS Ub (L.ksb s))
    (hU : UbFootDisjAtA Z OS Ub (L.ksb s))
    (hCs128 : ∀ c ∈ Z.Cs, c.val < 128) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    {vc frame mask : U64} (hvc : vc ∈ Z.V)
    (hWin : FrameWinA Ub frame) (hfr_al : Aligned frame)
    (hAgree : mask ≠ 0#u64 → FrameInputAgreeA st s σ frame)
    (hfr_disj_tcb : ∀ t ∈ Z.T, ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa t K)
    {vgic : U64 × Array U64 16#usize} {vgicSpec : Word × List Word}
    (hVgic : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
      vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
      vgicSpec.2.length = fl4NumLrs ∧ ∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) :
    vcpu.write_state_from_frame st ar s a vc frame mask vgic ⦃ s' =>
      ∃ σ', fl4WriteStateFromFrame (specPtr vc) (specPtr frame) mask.bv vgicSpec σ = ({((), σ')}, False) ∧
        JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z OS Bf s' σ' ∧
        WritesIn st s s' (WfSet vc (L.mem s vc)) ⦄ := by
  unfold vcpu.write_state_from_frame
  by_cases hm0 : mask = 0#u64
  · rw [if_pos hm0, WP.spec_ok]
    refine ⟨σ, ?_, J, hSV, R6, ⟨rfl, rfl, fun _ _ _ => rfl⟩⟩
    subst hm0
    unfold fl4WriteStateFromFrame NonDet.when
    simp only [show (0#u64 : U64).bv = 0 from rfl,
               show (0 : Word) &&& smEl1 = 0 from rfl, show (0 : Word) &&& smHyp = 0 from rfl,
               show (0 : Word) &&& smTimer = 0 from rfl, show (0 : Word) &&& smVgic = 0 from rfl,
               show (0 : Word) &&& smVgicLr = 0 from rfl, show (0 : Word) &&& smGprs = 0 from rfl,
               ne_eq, not_true_eq_false, ↓reduceIte]
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl,
        nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl]; rfl
  rw [if_neg hm0]
  have hAg := hAgree hm0
  set v_tcb := L.mem s vc
  have hDisjTcb : ∀ t1 ∈ Z.T, ∀ t2 ∈ Z.T, t1 ≠ t2 → t1.val + 4096 ≤ t2.val ∨ t2.val + 4096 ≤ t1.val := by
    intro t1 ht1 t2 ht2 hne
    have h1 : H t1 = some .tcb := by have : t1 ∈ H.tcbs := J.tcbs ▸ ht1; exact this
    have h2 : H t2 = some .tcb := by have : t2 ∈ H.tcbs := J.tcbs ▸ ht2; exact this
    simpa [HKind.bits] using J.ent.heap.disj t1 .tcb t2 .tcb h1 h2 hne
  have hfr_dt : v_tcb ≠ 0#u64 → ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa v_tcb K := fun h0 =>
    hfr_disj_tcb v_tcb ((J.vcRun.vtcb vc hvc).resolve_left h0)
  have hal3 : ∀ k < 128, bufAddr (specPtr frame) k &&& Fl4SpecA64.mask 3 = 0 := fun k hk => by
    rw [← specPtr_wa_wordA (by have := hWin.1; omega)]
    exact specPtr_al3 (aligned_wa hfr_al _ (by
      change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega))
  have hregs0 : TcbRegsRelA (L.mem s) σ Z.T := fun t ht x hkt r => by
    obtain ⟨x', hkt', hrel⟩ := J.ep.tcb t ht
    rw [hkt] at hkt'; cases hkt'
    exact hrel.regs r
  have inv0 : WfInv st Z H s σ vc v_tcb s σ :=
    ⟨⟨rfl, rfl, fun _ _ _ => rfl⟩, J.j.2.1, R6.snap, hregs0, vcpuSpecStep_refl H σ, rfl⟩
  -- Helper: finish `WfInv` → `JStage3TA + SchedValidA + VcpuRec6A + WritesIn`
  have hFin : ∀ (sf : S) (σf : Fl4SpecA64.State Unit), WfInv st Z H s σ vc v_tcb sf σf →
      JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 sf a σf m ∧
      SchedValidA σf ∧ VcpuRec6A st Z OS Bf sf σf ∧ WritesIn st s sf (WfSet vc v_tcb) := by
    intro sf σf invf
    have hwf_sub : WritesIn st s sf (WfSet vc v_tcb) := invf.hw
    have hw_no : WritesIn st s sf (VcpuWrFootA st true Z OS s) :=
      ⟨invf.hw.1, invf.hw.2.1, fun q hqa hnf => invf.hw.2.2 q hqa (fun h => hnf (by
        rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨hnz, K, hK8, hK1, hK2, rfl⟩
        · exact Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩
        · exact Or.inl ⟨vc, hvc, vcpuRegOffA i, by rw [vcpuRegOffA_val hi]; omega, by rw [vcpuRegOffA_val hi]; omega, rfl⟩
        · exact Or.inr (Or.inl ⟨v_tcb, (J.vcRun.vtcb vc hvc).resolve_left hnz, K, hK8, Or.inl ⟨hK1, hK2⟩, rfl⟩)))⟩
    have hvc_eq : ∀ v ∈ Z.V, L.mem sf v = L.mem s v ∧ L.mem sf (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv => by
      have halv := hVcP.vc_al hv
      refine ⟨invf.hw.mem_eq halv (fun h => ?_), invf.hw.mem_eq (aligned_wa halv 24#u64 (by decide)) (fun h => ?_)⟩
      · rcases h with h | ⟨i, hi, h⟩ | ⟨hnz, K, -, hK1, hK2, h⟩
        · by_cases hvv : v = vc
          · subst hvv
            exact hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := 16#u64) (by decide) (by decide) (by decide) (by simpa [wa_zero2] using h)
          · exact hVcP.disj_vcpu hv hvc hvv (ov₁ := 0#u64) (ov₂ := 16#u64) (by decide) (by decide) (by simpa [wa_zero2] using h)
        · unfold vcpuRegWA at h
          by_cases hvv : v = vc
          · subst hvv
            exact hVcP.same_vcpu_ne hv (o₁ := 0#u64) (o₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
              (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 0 = _ at this; omega) (by simpa [wa_zero2] using h)
          · exact hVcP.disj_vcpu hv hvc hvv (ov₁ := 0#u64) (ov₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega) (by simpa [wa_zero2] using h)
        · exact hVcP.disj_tcb v hv v_tcb ((J.vcRun.vtcb vc hvc).resolve_left hnz) 0#u64 K (by decide) (by omega)
            (by simpa [wa_zero2] using h)
      · rcases h with h | ⟨i, hi, h⟩ | ⟨hnz, K, -, hK1, hK2, h⟩
        · by_cases hvv : v = vc
          · subst hvv
            exact hVcP.same_vcpu_ne hv (o₁ := 24#u64) (o₂ := 16#u64) (by decide) (by decide) (by decide) h
          · exact hVcP.disj_vcpu hv hvc hvv (ov₁ := 24#u64) (ov₂ := 16#u64) (by decide) (by decide) h
        · unfold vcpuRegWA at h
          by_cases hvv : v = vc
          · subst hvv
            exact hVcP.same_vcpu_ne hv (o₁ := 24#u64) (o₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
              (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 24 = _ at this; omega) h
          · exact hVcP.disj_vcpu hv hvc hvv (ov₁ := 24#u64) (ov₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega) h
        · exact hVcP.disj_tcb v hv v_tcb ((J.vcRun.vtcb vc hvc).resolve_left hnz) 24#u64 K (by decide) (by omega) h
    have ht_eq : ∀ t ∈ Z.T, ∀ o : U64, (o.val < 256 ∨ (3328 ≤ o.val ∧ o.val < 4096)) → o.val % 8 = 0 →
        L.mem sf (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 => by
      exact invf.hw.mem_eq (aligned_wa (hVcP.al_t t ht) o ho8) (fun h => by
        rcases h with h | ⟨i, hi, h⟩ | ⟨hnz, K, -, hK1, hK2, h⟩
        · exact (hVcP.disj_tcb vc hvc t ht 16#u64 o (by decide) (by omega)) h.symm
        · rcases vcpuRegWA_in_vcPage hvc hi with ⟨v', hv', ov, hov, -, heq⟩
          exact (hVcP.disj_tcb v' hv' t ht ov o hov (by omega)) (heq ▸ h.symm)
        · have hft := (hU.tcb_al t ht).fits; have hfv := (hU.tcb_al v_tcb ((J.vcRun.vtcb vc hvc).resolve_left hnz)).fits
          have h1 : (wa t o).val = t.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (wa v_tcb K).val = v_tcb.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          have hv := congrArg UScalar.val h; rw [h1, h2] at hv
          by_cases hteq : t = v_tcb
          · subst hteq; omega
          · have := hDisjTcb t ht v_tcb ((J.vcRun.vtcb vc hvc).resolve_left hnz) hteq; omega)
    have hvcRun' : VcRunA st Z.T Z.V sf :=
      ⟨fun t ht => by rw [ht_eq t ht 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]; exact J.vcRun.tcb t ht,
       fun v hv => by rw [(hvc_eq v hv).2]; exact J.vcRun.vcpu v hv,
       fun v hv => by rw [(hvc_eq v hv).1]; exact J.vcRun.vtcb v hv,
       fun t ht => by unfold runVcpuA; rw [ht_eq t ht 3672#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]; exact J.vcRun.run t ht,
       fun t ht hnz => by
         rw [ht_eq t ht 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)] at hnz
         unfold runVcpuA; rw [ht_eq t ht 3672#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]; exact J.vcRun.disj t ht hnz⟩
    have hrunVcpu' : RunVcpuInv st Z.T sf := fun t ht hne => by
      unfold runVcpuA at hne
      rw [ht_eq t ht 3672#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)] at hne
      rw [stA_eq_wa, ht_eq t ht 3328#u64 (Or.inr ⟨by decide, by decide⟩) (by decide), ← stA_eq_wa]
      exact J.runVcpu t ht hne
    have hEpTcb' : ∀ t ∈ Z.T, ∃ x, σf.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem sf) t x := fun t ht => by
      obtain ⟨x0, hk0, hrel0⟩ := J.ep.tcb t ht
      obtain ⟨xf, hkf, -, -⟩ := invf.core.tcb t ht
      have heq_f : ∀ {o : U64}, 3328 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → L.mem sf (wa t o) = L.mem s (wa t o) :=
        fun h1 h2 h8 => ht_eq t ht _ (Or.inr ⟨h1, h2⟩) h8
      have hTcb : ∀ {x' : Fl4SpecA64.Tcb}, σf.kheap (specPtr t) = some (.tcb x') →
          x'.tcbState = x0.tcbState → x'.tcbPriority = x0.tcbPriority →
          x'.tcbFault = x0.tcbFault → x'.tcbBoundNotification = x0.tcbBoundNotification →
          TcbRelE Rp (L.mem sf) t x' := fun hx' hst hpr hfl hbn =>
        ⟨by rw [stA_eq_wa, heq_f (by decide) (by decide) (by decide), ← stA_eq_wa, hst]; exact hrel0.st,
         fun e he => by rw [show tBlockA t = wa t 3336#u64 from rfl, heq_f (by decide) (by decide) (by decide)]; exact hrel0.blk e (hst ▸ he),
         fun e d he => by
           rw [show tBadgeA t = wa t 3344#u64 from rfl, show tFlagsA t = wa t 3352#u64 from rfl,
               heq_f (by decide) (by decide) (by decide), heq_f (by decide) (by decide) (by decide)]
           exact hrel0.send e d (hst ▸ he),
         fun e r d he => by rw [show tReplyA t = wa t 3360#u64 from rfl, heq_f (by decide) (by decide) (by decide)]; exact hrel0.recv e r d (hst ▸ he),
         fun r he => by rw [show tReplyA t = wa t 3360#u64 from rfl, heq_f (by decide) (by decide) (by decide)]; exact hrel0.reply r (hst ▸ he),
         invf.regs t ht _ hx',
         by rw [show prioA t = wa t 3448#u64 from rfl, heq_f (by decide) (by decide) (by decide), hpr]; exact hrel0.prio,
         by rw [show tFaultA t = wa t 3376#u64 from rfl, heq_f (by decide) (by decide) (by decide), hfl]; exact hrel0.fault0,
         by rw [show tFaultA t = wa t 3376#u64 from rfl, heq_f (by decide) (by decide) (by decide), hfl]; exact hrel0.faultT,
         by rw [show tBoundA t = wa t 3368#u64 from rfl, heq_f (by decide) (by decide) (by decide), hbn]; exact hrel0.bound,
         by rw [hfl]; exact hrel0.faultR.congr
              (heq_f (o := 3376#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3384#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3392#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3408#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3416#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3424#u64) (by decide) (by decide) (by decide))
              (heq_f (o := 3400#u64) (by decide) (by decide) (by decide))⟩
      rcases invf.hHS.kh (specPtr t) with heq | ⟨x0', xf', h1, h2, hkflds⟩ | ⟨v0, vf, h1, -, -⟩
      · rw [hk0] at heq; rw [heq] at hkf; cases hkf
        exact ⟨x0, heq, hTcb heq rfl rfl rfl rfl⟩
      · rw [hk0] at h1; cases h1; rw [hkf] at h2; cases h2
        exact ⟨xf, hkf, hTcb hkf hkflds.state hkflds.prio hkflds.fault hkflds.bnd⟩
      · rw [hk0] at h1; cases h1
    have hcapE : ∀ y ∈ OS, capA st sf y = capA st s y := fun y hy =>
      (osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw_no).capA hy
    have hDeadVcpu' : ∀ v ∈ Z.V, DeadA st OS .vcpu sf v → ∀ x, σf.kheap (specPtr v) = some (.archObj (.vcpu x)) →
        x.vcpuTcb = none := fun v hv hd x hx => by
      have hd0 : DeadA st OS .vcpu s v := fun y hy => by have := hd y hy; rwa [hcapE y hy] at this
      obtain ⟨x0, hk0, hvt0, -⟩ := J.j.2.1.obj v hv
      obtain ⟨x', hk', hvt', -⟩ := invf.core.obj v hv
      rw [hx] at hk'; cases hk'
      rw [hvt', (hvc_eq v hv).1, ← hvt0]; exact J.deadExt.vcpu v hv hd0 x0 hk0
    have hDeadTv' : ∀ t ∈ Z.T, DeadA st OS .tcb sf t → L.mem sf (wa t 3664#u64) = 0#u64 := fun t ht hd => by
      rw [ht_eq t ht 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]
      exact J.deadExt.tvcpu t ht (fun u hu => by rw [← hcapE u hu]; exact hd u hu)
    have hDeadRun' : ∀ v ∈ Z.V, DeadA st OS .vcpu sf v → L.mem sf (wa v 24#u64) = 0#u64 := fun v hv hd => by
      rw [(hvc_eq v hv).2]
      exact J.deadExt.vcDeadRun v hv (fun u hu => by rw [← hcapE u hu]; exact hd u hu)
    have hZomb' : ZombieTcbNoVcpuA st OS sf := fun z hz u num hzcap => by
      have hz0 : capA st s z = .Zombie u capability.ZOMBIE_TCB num := by rw [← hcapE z hz]; exact hzcap
      have huT : u ∈ Z.T := by rw [← J.tcbs]; exact J.zombieTcb z hz u num hz0
      rw [ht_eq u huT 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]
      exact J.zombieNoVcpu z hz u num hz0
    have hEpBuf' : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
        (L.mem sf (bufW bp.1 k)).bv = loadWordAt σf.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
        (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
      obtain ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
      have hbufW : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
      have hbal : Aligned (bufW bp.1 k) := J.iplaced.e.balign _ hbufW
      have hmem_b : L.mem sf (bufW bp.1 k) = L.mem s (bufW bp.1 k) := invf.hw.mem_eq hbal (fun hm => by
        rcases hm with h | ⟨i, hi, heq⟩ | ⟨hnz, K, -, hK1, hK2, heq⟩
        · exact J.bufOff.vcw _ hbufW vc hvc 16#u64 (by decide) (by decide) h
        · rcases vcpuRegWA_in_vcPage hvc hi with ⟨v', hv', ov, hov, hov8, heq2⟩
          exact J.bufOff.vcw _ hbufW v' hv' ov hov hov8 (heq.trans heq2)
        · have hvT := (J.vcRun.vtcb vc hvc).resolve_left hnz
          have hft := (hU.tcb_al v_tcb hvT).fits
          have ev : (wa v_tcb K).val = v_tcb.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          have hbt := J.iplaced.e.bt _ hbufW v_tcb hvT
          rw [heq, ev] at hbt; omega)
      rw [hmem_b, invf.um]
      exact ⟨h1, h2⟩
    have Jf := JStage3TA.of_vcpuStepA J R6 hw_no invf.hHS J.j.1.ar
      (fun b hb => hw_no.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrA J hb))
      invf.core hvcRun' hrunVcpu' hEpTcb' hEpBuf' hDeadVcpu' hDeadTv' hDeadRun' hZomb'
    exact ⟨Jf, SchedValidA.of_vcpuStepA hSV invf.hHS,
      ⟨invf.snap,
       fun t ht hnz => by
         rw [ht_eq t ht 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)] at hnz ⊢
         rw [(hvc_eq _ ((J.vcRun.tcb t ht).resolve_left hnz)).1]; exact R6.vcSym1 t ht hnz,
       fun v hv hnz => by
         rw [(hvc_eq v hv).2] at hnz ⊢; unfold runVcpuA
         rw [ht_eq _ ((J.vcRun.vcpu v hv).resolve_left hnz) 3672#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]
         exact R6.vcSym2 v hv hnz,
       fun v hv hnz => by
         rw [(hvc_eq v hv).1] at hnz ⊢
         rw [ht_eq _ ((J.vcRun.vtcb v hv).resolve_left hnz) 3664#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)]
         exact R6.vcBack v hv hnz,
       fun t ht hnz => by
         unfold runVcpuA at hnz ⊢
         rw [ht_eq t ht 3672#u64 (Or.inr ⟨by decide, by decide⟩) (by decide)] at hnz ⊢
         have hrv := J.vcRun.run t ht; unfold runVcpuA at hrv
         rw [(hvc_eq _ (hrv.resolve_left hnz)).2]; exact R6.runBack t ht hnz,
       R6.vcOS,
       fun y hy p sz r mp ept asid va hc b hb => by
         rw [invf.hw.1]; exact R6.frOff y hy p sz r mp ept asid va (by rwa [← hcapE y hy]) b hb,
       R6.userFr.keepA hcapE (fun _ _ _ h => invf.hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)),
       R6.frTh.keepA hcapE (fun _ _ e => e),
       R6.bfSpec⟩,
      hwf_sub⟩
  -- Helper for trailing GPRS block (identical across loop1, loop3, loop4)
  have hGprs : ∀ (sG : S) (σG : Fl4SpecA64.State Unit), WfInv st Z H s σ vc v_tcb sG σG →
      (do
        let i13 ← fl4_abi.consts.vcpu_state_mask.GPRS
        let i14 ← lift (mask &&& i13)
        if i14 != 0#u64 then do
          let i15 ← 64#u64 * 8#u64
          let gprs_base ← lift (wa frame i15)
          let i16 ← lift (wa vc vcpu.TCB)
          let t_ptr ← st.read sG i16
          if t_ptr != 0#u64 then do
            let s10 ← vcpu.write_state_from_frame_loop1 st sG gprs_base t_ptr 0#u64
            let pc ← obj.Tcb.reg st t_ptr s10 layout.reg.ELR_EL1
            obj.Tcb.set_reg st t_ptr s10 layout.reg.FAULT_IP pc
          else ok sG
        else ok sG) ⦃ s' =>
        ∃ σ', (NonDet.when (mask.bv &&& smGprs ≠ 0) do
            let v ← getVcpu (specPtr vc)
            match v.vcpuTcb with
            | some t => do
              NonDet.mapMx (fun (i, r) => do
                let w ← loadWordOffs (Z := Unit) (specPtr frame) (64 + i)
                asUser t (setRegister r (if r = Register.spsrEl1 then sanitiseVcpuSpsr w else w)))
                ((List.range fl4UserRegs.length).zip fl4UserRegs)
              asUser t do
                let pc ← getRegister nextInstructionRegister
                setRegister faultRegister pc
            | none => pure ()) σG = ({((), σ')}, False) ∧
          WfInv st Z H s σ vc v_tcb s' σ' ⦄ := by
    intro sG σG invG
    rw [sm_gprs_ok, bind_ok, lift_ok2, bind_ok]
    by_cases hg : (mask &&& 16#u64 != 0#u64) = true
    · have hgb : mask.bv &&& smGprs ≠ 0 := fun e => by
        have : mask &&& 16#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at hg
      rw [if_pos hg, u64_mul_ok (by decide), bind_ok, lift_ok2, bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
      have hwa0 : wa vc vcpu.TCB = vc := by unfold vcpu.TCB; exact wa_zero2 vc
      have hmem_vc : L.mem sG vc = v_tcb := invG.hw.mem_eq (hVcP.vc_al hvc) (fun h => by
        rcases h with h | ⟨i, hi, h⟩ | ⟨hnz, K, -, hK1, hK2, h⟩
        · exact hVcP.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := 16#u64) (by decide) (by decide) (by decide) (by simpa [wa_zero2] using h)
        · unfold vcpuRegWA at h
          exact hVcP.same_vcpu_ne hvc (o₁ := 0#u64) (o₂ := vcpuRegOffA i) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
            (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 0 = _ at this; omega) (by simpa [wa_zero2] using h)
        · exact hVcP.disj_tcb vc hvc v_tcb ((J.vcRun.vtcb vc hvc).resolve_left hnz) 0#u64 K (by decide) (by omega)
            (by simpa [wa_zero2] using h))
      rw [hwa0, hmem_vc]
      obtain ⟨vG, hkvG, hvtG, -⟩ := invG.core.obj vc hvc
      by_cases hnz : v_tcb = 0#u64
      · have hnz_f : (v_tcb != 0#u64) = false := by simp [hnz]
        rw [if_neg (by simp [hnz_f]), WP.spec_ok]
        refine ⟨σG, ?_, invG⟩
        unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkvG)]
        have hv_n : vG.vcpuTcb = none := by rw [hvtG, hmem_vc, hnz]; rfl
        rw [hv_n]; rfl
      · have hnz_b : (v_tcb != 0#u64) = true := bne_iff_ne.2 hnz
        rw [if_pos hnz_b]
        have hvtT : v_tcb ∈ Z.T := (J.vcRun.vtcb vc hvc).resolve_left hnz
        have hmul512 : (⟨BitVec.ofNat 64 (64#u64.val * 8#u64.val)⟩ : U64) = 512#u64 := rfl
        rw [hmul512]
        refine WP.spec_mono (wfInv_write_gprs invG hvc hvtT hnz hVcP hU J.j5.2.1 hWin hfr_al hAg hfr_dt hDisjTcb) ?_
        rintro s' ⟨σ', hsp', inv'⟩
        refine ⟨σ', ?_, inv'⟩
        unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkvG)]
        have hv_s : vG.vcpuTcb = some (specPtr v_tcb) := by rw [hvtG, hmem_vc]; unfold optRefA; rw [if_neg hnz]
        rw [hv_s]; exact hsp'
    · have hgb : ¬ (mask.bv &&& smGprs ≠ 0) := fun h => hg (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
      rw [if_neg hg, WP.spec_ok]
      exact ⟨σG, by unfold NonDet.when; rw [if_neg hgb]; rfl, invG⟩
  -- Helper: single frame-word read + reg_set step on `WfInv`
  have hReg1 : ∀ (sc : S) (σc : Fl4SpecA64.State Unit), WfInv st Z H s σ vc v_tcb sc σc →
      ∀ (r : U64) (hr : r.val < 64) (hnh : r.val ≠ vrVgicHcr),
      (do
        let off ← r * 8#u64
        let addr ← lift (wa frame off)
        let w ← st.read sc addr
        vcpu.reg_set st sc vc r w) ⦃ sn =>
        ∃ σn, copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [r.val] σc = ({((), σn)}, False) ∧
          WfInv st Z H s σ vc v_tcb sn σn ⦄ := by
    intro sc σc invc r hr hnh
    rw [u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
    have hmul : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; exact congrArg (BitVec.ofNat 64) (by change r.val * 8 = 8 * r.val; omega)
    rw [hmul, wfInv_frame_eq invc hvc hVcP hWin hfr_al hfr_dt (by omega)]
    have hset := vcpu_reg_set_eqA (L := L) sc vc hr (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩))
    have hrof : (⟨BitVec.ofNat 64 r.val⟩ : U64) = r := UScalar.eq_of_val_eq (by
      change (BitVec.ofNat 64 r.val).toNat = r.val; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hrof] at hset; rw [hset, WP.spec_ok]
    obtain ⟨vc_o, hkvc, -, -⟩ := invc.core.obj vc hvc
    have hload : loadWordOffs (Z := Unit) (specPtr frame) r.val σc =
        ({((L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * r.val)⟩)).bv, σc)}, False) := by
      rw [Vcpu.loadWordOffs_eqA (specPtr frame) r.val σc (hal3 r.val (by omega)), invc.um, ← hAg r.val (by omega)]
    refine ⟨_, ?_, wfInv_reg_wr invc hvc hVcP J.j5.2.1 hkvc hr _ (fun e => absurd e hnh)⟩
    simp only [copyRegsFromFrame, NonDet.mapMx, NonDet.pure]
    change ((loadWordOffs (specPtr frame) r.val >>= fun w => fl4VcpuSet (specPtr vc) r.val w) >>= fun _ => NonDet.pure ()) σc = _
    rw [nd_bind_assocSc, nd_bind_oneSc hload, nd_bind_oneSc (fl4VcpuSet_eqA r.val _ hkvc)]; rfl
  -- Block 1: EL1_SYSREGS
  rw [sm_el1_ok, bind_ok, lift_ok2, bind_ok]
  have hB1 : (if (mask &&& 1#u64) != 0#u64 then do
        let s2 ← vcpu.copy_reg_range_from_frame st s vc frame 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1
        vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
      else ok s) ⦃ s1 =>
      ∃ σ1, (NonDet.when (mask.bv &&& smEl1 ≠ 0) do
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange 0 vrCsselr)
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrActlr vrMdccint)) σ = ({((), σ1)}, False) ∧
        WfInv st Z H s σ vc v_tcb s1 σ1 ⦄ := by
    by_cases h1 : (mask &&& 1#u64 != 0#u64) = true
    · have h1b : mask.bv &&& smEl1 ≠ 0 := fun e => by
        have : mask &&& 1#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at h1
      rw [if_pos h1]
      refine WP.spec_bind (wfInv_copy_range inv0 hvc hVcP J.j5.2.1 hWin hfr_al hAg hfr_dt
        (by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1; decide)
        (by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1; decide)
        (fun r _ hr => by
          have : fl4_abi.consts.vcpu_reg.CSSELR_EL1.val = 19 := by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1; rfl
          unfold vrVgicHcr; omega)) ?_
      rintro s2 ⟨σ2, hsp2, inv2⟩
      refine WP.spec_mono (wfInv_copy_range inv2 hvc hVcP J.j5.2.1 hWin hfr_al hAg hfr_dt
        (by unfold fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1; decide)
        (by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1; decide)
        (fun r _ hr => by
          have : fl4_abi.consts.vcpu_reg.MDCCINT_EL1.val = 30 := by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1; rfl
          unfold vrVgicHcr; omega)) ?_
      rintro s3 ⟨σ3, hsp3, inv3⟩
      refine ⟨σ3, ?_, inv3⟩
      unfold NonDet.when; rw [if_pos h1b]
      have hsp2' : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange 0 vrCsselr) σ = ({((), σ2)}, False) := by
        have h0 : (0#u64 : U64).val = 0 := rfl
        have hc : fl4_abi.consts.vcpu_reg.CSSELR_EL1.val = vrCsselr := by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1 vrCsselr; rfl
        rwa [h0, hc] at hsp2
      have hsp3' : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrActlr vrMdccint) σ2 = ({((), σ3)}, False) := by
        have ha : fl4_abi.consts.vcpu_reg.ACTLR_EL1.val = vrActlr := by unfold fl4_abi.consts.vcpu_reg.ACTLR_EL1 vrActlr; rfl
        have hm : fl4_abi.consts.vcpu_reg.MDCCINT_EL1.val = vrMdccint := by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1 vrMdccint; rfl
        rwa [ha, hm] at hsp3
      rw [nd_bind_oneSc hsp2']; exact hsp3'
    · have h1b : ¬ (mask.bv &&& smEl1 ≠ 0) := fun h => h1 (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
      rw [if_neg h1, WP.spec_ok]
      exact ⟨σ, by unfold NonDet.when; rw [if_neg h1b]; rfl, inv0⟩
  refine WP.spec_bind hB1 ?_
  rintro s1 ⟨σ1, hsp1, inv1⟩
  -- Block 2: HYP
  rw [sm_hyp_ok, bind_ok, lift_ok2, bind_ok]
  have hB2 : (if (mask &&& 2#u64) != 0#u64 then do
        let i4 ← lift (mask &&& 1#u64)
        let s3 ← if i4 = 0#u64 then do
            let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
            let i6 ← lift (wa frame i5)
            let i7 ← st.read s1 i6
            vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
          else ok s1
        let i5 ← fl4_abi.consts.vcpu_reg.VDISR_EL2 * 8#u64
        let i6 ← lift (wa frame i5)
        let i7 ← st.read s3 i6
        let s4 ← vcpu.reg_set st s3 vc fl4_abi.consts.vcpu_reg.VDISR_EL2 i7
        let i8 ← fl4_abi.consts.vcpu_reg.VPIDR_EL2 * 8#u64
        let i9 ← lift (wa frame i8)
        let i10 ← st.read s4 i9
        let s5 ← vcpu.reg_set st s4 vc fl4_abi.consts.vcpu_reg.VPIDR_EL2 i10
        let i11 ← fl4_abi.consts.vcpu_reg.HCR_EL2 * 8#u64
        let i12 ← lift (wa frame i11)
        let i13 ← st.read s5 i12
        let i14 ← vcpu.sanitize_hcr i13
        let s6 ← vcpu.reg_set st s5 vc fl4_abi.consts.vcpu_reg.HCR_EL2 i14
        let i15 ← fl4_abi.consts.vcpu_reg.VSESR_EL2 * 8#u64
        let i16 ← lift (wa frame i15)
        let i17 ← st.read s6 i16
        vcpu.reg_set st s6 vc fl4_abi.consts.vcpu_reg.VSESR_EL2 i17
      else ok s1) ⦃ s2 =>
      ∃ σ2, (NonDet.when (mask.bv &&& smHyp ≠ 0) do
          NonDet.when (mask.bv &&& smEl1 = 0) <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVmpidr]
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVdisr, vrVpidr]
          let hcr ← loadWordOffs (specPtr frame) vrHcr
          fl4VcpuSet (specPtr vc) vrHcr (sanitizeHcr hcr)
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVsesr]) σ1 = ({((), σ2)}, False) ∧
        WfInv st Z H s σ vc v_tcb s2 σ2 ⦄ := by
    by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
    · have h2b : mask.bv &&& smHyp ≠ 0 := fun e => by
        have : mask &&& 2#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at h2
      rw [if_pos h2, lift_ok2, bind_ok]
      have hB2a : (if (mask &&& 1#u64) = 0#u64 then do
            let i5 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
            let i6 ← lift (wa frame i5)
            let i7 ← st.read s1 i6
            vcpu.reg_set st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2 i7
          else ok s1) ⦃ s3 =>
          ∃ σ3, (NonDet.when (mask.bv &&& smEl1 = 0) <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVmpidr]) σ1 = ({((), σ3)}, False) ∧
            WfInv st Z H s σ vc v_tcb s3 σ3 ⦄ := by
        by_cases h2e : mask &&& 1#u64 = 0#u64
        · have h2eb : mask.bv &&& smEl1 = 0 := congrArg UScalar.bv h2e
          rw [if_pos h2e]
          refine WP.spec_mono (hReg1 s1 σ1 inv1 fl4_abi.consts.vcpu_reg.VMPIDR_EL2
            (by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2; decide)
            (by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVgicHcr; decide)) ?_
          rintro s3 ⟨σ3, hsp3, inv3⟩
          have hvmp : fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val = vrVmpidr := by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVmpidr; rfl
          exact ⟨σ3, by unfold NonDet.when; rw [if_pos h2eb, ← hvmp]; exact hsp3, inv3⟩
        · have h2eb : mask.bv &&& smEl1 ≠ 0 := fun e => h2e (u64_eq_of_bv_eq2 e)
          rw [if_neg h2e, WP.spec_ok]
          exact ⟨σ1, by unfold NonDet.when; rw [if_neg h2eb]; rfl, inv1⟩
      refine WP.spec_bind hB2a ?_
      rintro s3 ⟨σ3, hsp3, inv3⟩
      -- VDISR_EL2
      rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2; decide), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
      have hmul_vd : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VDISR_EL2.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩ := by
        unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
      rw [hmul_vd, wfInv_frame_eq inv3 hvc hVcP hWin hfr_al hfr_dt (by unfold vrVdisr; omega)]
      have hset_vd := vcpu_reg_set_eqA (L := L) s3 vc (i := vrVdisr) (by unfold vrVdisr; omega)
        (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩))
      rw [show (⟨BitVec.ofNat 64 vrVdisr⟩ : U64) = fl4_abi.consts.vcpu_reg.VDISR_EL2 from by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl] at hset_vd
      rw [hset_vd, bind_ok]
      set s4 := L.wr s3 (vcpuRegWA vc vrVdisr) (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩))
      obtain ⟨v3, hkv3, -, -⟩ := inv3.core.obj vc hvc
      have inv4 := wfInv_reg_wr inv3 hvc hVcP J.j5.2.1 hkv3 (r := vrVdisr) (by unfold vrVdisr; omega)
        (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩)) (fun h => by unfold vrVdisr vrVgicHcr at h; omega)
      set σ4 := updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVdisr (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩)).bv v3)))
      have hsp4 : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVdisr] σ3 = ({((), σ4)}, False) := by
        unfold copyRegsFromFrame NonDet.mapMx
        have hld : loadWordOffs (Z := Unit) (specPtr frame) vrVdisr σ3 =
            ({((L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩)).bv, σ3)}, False) := by
          rw [Vcpu.loadWordOffs_eqA (specPtr frame) vrVdisr σ3 (hal3 vrVdisr (by unfold vrVdisr; omega)), inv3.um, ← hAg vrVdisr (by unfold vrVdisr; omega)]
        change (((loadWordOffs (specPtr frame) vrVdisr >>= fun w => fl4VcpuSet (specPtr vc) vrVdisr w) >>= fun _ => pure ()) σ3) = _
        rw [nd_bind_assocSc, nd_bind_oneSc hld, nd_bind_oneSc (fl4VcpuSet_eqA vrVdisr _ hkv3)]; rfl
      -- VPIDR_EL2
      rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2; decide), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
      have hmul_vp : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VPIDR_EL2.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩ := by
        unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl
      rw [hmul_vp, wfInv_frame_eq inv4 hvc hVcP hWin hfr_al hfr_dt (k := vrVpidr) (by unfold vrVpidr; omega)]
      have hset_vp := vcpu_reg_set_eqA (L := L) s4 vc (i := vrVpidr) (by unfold vrVpidr; omega)
        (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩))
      rw [show (⟨BitVec.ofNat 64 vrVpidr⟩ : U64) = fl4_abi.consts.vcpu_reg.VPIDR_EL2 from by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl] at hset_vp
      rw [hset_vp, bind_ok]
      set s5 := L.wr s4 (vcpuRegWA vc vrVpidr) (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩))
      obtain ⟨v4, hkv4, -, -⟩ := inv4.core.obj vc hvc
      have inv5 := wfInv_reg_wr inv4 hvc hVcP J.j5.2.1 hkv4 (r := vrVpidr) (by unfold vrVpidr; omega)
        (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩)) (fun h => by unfold vrVpidr vrVgicHcr at h; omega)
      set σ5 := updKSc σ4 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVpidr (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩)).bv v4)))
      have hsp5 : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVpidr] σ4 = ({((), σ5)}, False) := by
        unfold copyRegsFromFrame NonDet.mapMx
        have hld : loadWordOffs (Z := Unit) (specPtr frame) vrVpidr σ4 =
            ({((L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrVpidr)⟩)).bv, σ4)}, False) := by
          rw [Vcpu.loadWordOffs_eqA (specPtr frame) vrVpidr σ4 (hal3 vrVpidr (by unfold vrVpidr; omega)), inv4.um, ← hAg vrVpidr (by unfold vrVpidr; omega)]
        change (((loadWordOffs (specPtr frame) vrVpidr >>= fun w => fl4VcpuSet (specPtr vc) vrVpidr w) >>= fun _ => pure ()) σ4) = _
        rw [nd_bind_assocSc, nd_bind_oneSc hld, nd_bind_oneSc (fl4VcpuSet_eqA vrVpidr _ hkv4)]; rfl
      -- HCR_EL2 (sanitized)
      rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.HCR_EL2; decide), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok,
          vcpu_sanitize_hcr_eqA, bind_ok]
      have hmul_hcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.HCR_EL2.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * vrHcr)⟩ := by
        unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl
      rw [hmul_hcr, wfInv_frame_eq inv5 hvc hVcP hWin hfr_al hfr_dt (k := vrHcr) (by unfold vrHcr; omega)]
      have hset_hcr := vcpu_reg_set_eqA (L := L) s5 vc (i := vrHcr) (by unfold vrHcr; omega)
        ⟨sanitizeHcr (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrHcr)⟩)).bv⟩
      rw [show (⟨BitVec.ofNat 64 vrHcr⟩ : U64) = fl4_abi.consts.vcpu_reg.HCR_EL2 from by unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl] at hset_hcr
      rw [hset_hcr, bind_ok]
      obtain ⟨v5, hkv5, -, -⟩ := inv5.core.obj vc hvc
      have inv6 := wfInv_reg_wr inv5 hvc hVcP J.j5.2.1 hkv5 (r := vrHcr) (by unfold vrHcr; omega)
        ⟨sanitizeHcr (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrHcr)⟩)).bv⟩ (fun h => by unfold vrHcr vrVgicHcr at h; omega)
      refine WP.spec_mono (hReg1 _ _ inv6 fl4_abi.consts.vcpu_reg.VSESR_EL2
        (by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2; decide)
        (by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2 vrVgicHcr; decide)) ?_
      rintro s7 ⟨σ7, hsp7, inv7⟩
      refine ⟨σ7, ?_, inv7⟩
      rw [NonDet.when, ite_eq_left h2b, nd_bind_oneSc hsp3]
      have hvdisr : fl4_abi.consts.vcpu_reg.VDISR_EL2.val = vrVdisr := by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
      have hvpidr : fl4_abi.consts.vcpu_reg.VPIDR_EL2.val = vrVpidr := by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl
      have hvsesr : fl4_abi.consts.vcpu_reg.VSESR_EL2.val = vrVsesr := by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2 vrVsesr; rfl
      have h2pair : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVdisr, vrVpidr] σ3 = ({((), σ5)}, False) := by
        unfold copyRegsFromFrame at hsp4 hsp5 ⊢
        rw [show ([vrVdisr, vrVpidr] : List Nat) = [vrVdisr] ++ [vrVpidr] from rfl, mapMx_appendA, nd_bind_oneSc hsp4]
        exact hsp5
      rw [nd_bind_oneSc h2pair]
      have hload_hcr : loadWordOffs (Z := Unit) (specPtr frame) vrHcr σ5 =
          ({((L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vrHcr)⟩)).bv, σ5)}, False) := by
        rw [Vcpu.loadWordOffs_eqA (specPtr frame) vrHcr σ5 (hal3 vrHcr (by unfold vrHcr; omega)), inv5.um, ← hAg vrHcr (by unfold vrHcr; omega)]
      rw [nd_bind_oneSc hload_hcr, nd_bind_oneSc (fl4VcpuSet_eqA vrHcr _ hkv5)]; exact hvsesr ▸ hsp7
    · have h2b : ¬ (mask.bv &&& smHyp ≠ 0) := fun h => h2 (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
      rw [if_neg h2, WP.spec_ok]
      exact ⟨σ1, by unfold NonDet.when; rw [if_neg h2b]; rfl, inv1⟩
  refine WP.spec_bind hB2 ?_
  rintro s2 ⟨σ2, hsp2, inv2⟩
  -- Block 3: TIMER
  rw [sm_timer_ok, bind_ok, lift_ok2, bind_ok]
  have hB3 : (if (mask &&& 4#u64) != 0#u64 then do
        let s4 ← vcpu.copy_reg_range_from_frame st s2 vc frame fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
        let i6 ← 64#u64 + 37#u64
        let i7 ← i6 * 8#u64
        let vppi_addr ← lift (wa frame i7)
        let i8 ← st.read s4 vppi_addr
        let m ← lift (i8 &&& 1#u64)
        let i9 ← lift (wa vc vcpu.VPPI_MASKED)
        st.write s4 i9 m
      else ok s2) ⦃ s3 =>
      ∃ σ3, (NonDet.when (mask.bv &&& smTimer ≠ 0) do
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrCntvCtl vrCntkctl)
          let w ← loadWordOffs (specPtr frame) vppiWord
          let v ← getVcpu (specPtr vc)
          let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (w &&& 1 ≠ 0))
          setVcpu (specPtr vc) { v with vcpuVppiMasked := mk }) σ2 = ({((), σ3)}, False) ∧
        WfInv st Z H s σ vc v_tcb s3 σ3 ⦄ := by
    by_cases h3 : (mask &&& 4#u64 != 0#u64) = true
    · have h3b : mask.bv &&& smTimer ≠ 0 := fun e => by
        have : mask &&& 4#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at h3
      rw [if_pos h3]
      refine WP.spec_bind (wfInv_copy_range inv2 hvc hVcP J.j5.2.1 hWin hfr_al hAg hfr_dt
        (by unfold fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; decide)
        (by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; decide)
        (fun r _ hr => by
          have : fl4_abi.consts.vcpu_reg.CNTKCTL_EL1.val = 24 := by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; rfl
          unfold vrVgicHcr; omega)) ?_
      rintro s4 ⟨σ4, hsp4, inv4⟩
      rw [u64_add_ok (by decide), bind_ok, u64_mul_ok (by decide), bind_ok, lift_ok2, bind_ok,
          L.read_eq, bind_ok, lift_ok2, bind_ok, lift_ok2, bind_ok, L.write_eq, WP.spec_ok]
      have hvp_off : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (64#u64.val + 37#u64.val)⟩ : U64).val * 8#u64.val)⟩ : U64) =
          ⟨BitVec.ofNat 64 (8 * vppiWord)⟩ := rfl
      rw [hvp_off, wfInv_frame_eq inv4 hvc hVcP hWin hfr_al hfr_dt (by unfold vppiWord; omega)]
      set wv := L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * vppiWord)⟩)
      obtain ⟨v4, hkv4, -, -⟩ := inv4.core.obj vc hvc
      set mk := Function.update v4.vcpuVppiMasked .vppiEventIRQ_VTimer (decide (wv.bv &&& 1 ≠ 0))
      have hba16 : Aligned (wa vc 16#u64) := aligned_wa (hVcP.vc_al hvc) 16#u64 (by decide)
      have hw45 : WritesIn st s4 (L.wr s4 (wa vc 16#u64) (wv &&& 1#u64)) (WfSet vc v_tcb) :=
        wf_wr1 hba16 (Or.inl rfl)
      have hne_off16 : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → (v = vc → o.val ≠ 16) → wa vc 16#u64 ≠ wa v o := fun v hv o ho hne => by
        by_cases hvv : v = vc
        · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by omega) (fun e => hne rfl (by have := congrArg UScalar.val e; change 16 = o.val at this; omega))
        · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by omega)
      have hC5 : VcpuCoreA (L := L) Z (L.wr s4 (wa vc 16#u64) (wv &&& 1#u64))
          (updKSc σ4 (specPtr vc) (.archObj (.vcpu { v4 with vcpuVppiMasked := mk }))) := by
        refine ⟨fun v hv => ?_, fun p x hkp => ?_, fun t ht => ?_, fun y hy => ?_⟩
        · obtain ⟨x, hkx, hxt, hxr⟩ := inv4.core.obj v hv
          rw [mem_wr_neA hba16 (hVcP.vc_al hv) (by simpa [wa_zero2] using hne_off16 v hv 0#u64 (by decide) (fun _ => by decide)),
              mem_wr_neA hba16 (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide)) (hne_off16 v hv 24#u64 (by decide) (fun _ => by decide))]
          by_cases hvv : v = vc
          · subst hvv; rw [hkv4] at hkx; cases hkx; exact ⟨_, updKSc_same _ _ _, hxt, hxr⟩
          · exact ⟨x, by rw [updKSc_other _ (fun e => hvv (specPtr_inj e))]; exact hkx, hxt, hxr⟩
        · by_cases hp : p = specPtr vc
          · subst hp; exact ⟨vc, hvc, rfl⟩
          · exact inv4.core.back p x (by rwa [updKSc_other _ hp] at hkp)
        · obtain ⟨xt, hkt, htv, htr⟩ := inv4.core.tcb t ht
          have hne_s : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv4] at hkt; cases hkt
          exact ⟨xt, by rw [updKSc_other _ hne_s]; exact hkt,
            by rw [mem_wr_neA hba16 (aligned_wa (hVcP.al_t t ht) 3664#u64 (by decide)) (hVcP.disj_tcb vc hvc t ht 16#u64 3664#u64 (by decide) (by decide))]; exact htv,
            by unfold runVcpuA; rw [mem_wr_neA hba16 (aligned_wa (hVcP.al_t t ht) 3672#u64 (by decide)) (hVcP.disj_tcb vc hvc t ht 16#u64 3672#u64 (by decide) (by decide))]; exact htr⟩
        · have hos := hVcP.disj_os _ (vcpuHdr_in_vcPage hvc (o := 16#u64) (by decide) (by decide)) y (J.j5.2.1 y hy)
          have haly := hVcP.al_os y (J.j5.2.1 y hy)
          have hcap : capAtA (L.mem (L.wr s4 (wa vc 16#u64) (wv &&& 1#u64))) y = capAtA (L.mem s4) y := by
            unfold capAtA
            rw [mem_wr_neA hba16 haly hos.1, mem_wr_neA hba16 (aligned_wa haly 8#u64 (by decide)) hos.2.1]
          rw [hcap]; exact inv4.core.cap y hy
      have hS5 : VcpuStateSnapA Z.V (L.mem (L.wr s4 (wa vc 16#u64) (wv &&& 1#u64)))
          (updKSc σ4 (specPtr vc) (.archObj (.vcpu { v4 with vcpuVppiMasked := mk }))) := by
        refine ⟨fun v hv x hkx => ?_, fun v hv x hkx => ?_⟩
        · have halv := hVcP.vc_al hv
          have hne_r : ∀ i < 64, wa vc 16#u64 ≠ vcpuRegWA v i := fun i hi => by
            by_cases hvv : v = vc
            · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by rw [vcpuRegOffA_val hi]; omega)
                (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 16 = _ at this; omega)
            · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
          rw [mem_wr_neA hba16 (aligned_wa halv 32#u64 (by decide)) (hne_off16 v hv 32#u64 (by decide) (fun _ => by decide)),
              mem_wr_neA hba16 (aligned_wa halv 40#u64 (by decide)) (hne_off16 v hv 40#u64 (by decide) (fun _ => by decide)),
              mem_wr_neA hba16 (aligned_wa halv 8#u64 (by decide)) (hne_off16 v hv 8#u64 (by decide) (fun _ => by decide))]
          by_cases hvv : v = vc
          · subst hvv; rw [updKSc_same] at hkx; cases hkx
            obtain ⟨hr0, -, hro0, hrm0, how0⟩ := inv4.snap.snap v hv v4 hkv4
            refine ⟨fun i hi => by
                rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                    mem_wr_neA hba16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
                exact hr0 i hi,
              by rw [L.mem_wr_same hba16]; simp only [mk, Function.update_self]
                 by_cases hb : wv.bv &&& 1 = 0
                 · have h0 : wv &&& 1#u64 = 0#u64 := u64_eq_of_bv_eq2 hb
                   rw [h0]; simp only [hb, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                 · have h1 : wv &&& 1#u64 = 1#u64 := by
                     apply UScalar.eq_of_val_eq
                     have hle : (wv.bv &&& 1).toNat ≤ 1 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
                     have hne : (wv.bv &&& 1).toNat ≠ 0 := fun e => hb (BitVec.eq_of_toNat_eq e)
                     change (wv.bv &&& 1).toNat = 1; omega
                   rw [h1]; simp only [hb, ne_eq, not_false_eq_true, decide_true, ↓reduceIte],
              hro0, hrm0, how0⟩
          · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx
            obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := inv4.snap.snap v hv x hkx
            refine ⟨fun i hi => by
                rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                    mem_wr_neA hba16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
                exact hr0 i hi,
              by rw [mem_wr_neA hba16 (aligned_wa halv 16#u64 (by decide)) (hne_off16 v hv 16#u64 (by decide) (fun e => absurd e hvv))]; exact hvp0,
              hro0, hrm0, how0⟩
        · by_cases hvv : v = vc
          · subst hvv; rw [updKSc_same] at hkx; cases hkx; exact inv4.snap.mask v hv v4 hkv4
          · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx; exact inv4.snap.mask v hv x hkx
      have inv5 := wfInv_step_vcpu (v2 := { v4 with vcpuVppiMasked := mk }) inv4 hkv4 rfl rfl rfl rfl rfl hw45 hC5 hS5 (fun t ht reg => by
        obtain ⟨hK, hwa_r⟩ := regA_eq_wa_KA t reg; have hlt := regIdxA_lt reg; rw [hwa_r]
        exact mem_wr_neA hba16 (aligned_wa (hVcP.al_t t ht) _ (by rw [hK]; omega))
          (hVcP.disj_tcb vc hvc t ht 16#u64 _ (by decide) (by rw [hK]; omega)))
      unfold vcpu.VPPI_MASKED; refine ⟨_, ?_, inv5⟩
      unfold NonDet.when
      have hlo : fl4_abi.consts.vcpu_reg.CNTV_CTL.val = vrCntvCtl := by unfold fl4_abi.consts.vcpu_reg.CNTV_CTL vrCntvCtl; rfl
      have hhi : fl4_abi.consts.vcpu_reg.CNTKCTL_EL1.val = vrCntkctl := by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1 vrCntkctl; rfl
      rw [if_pos h3b, ← hlo, ← hhi, nd_bind_oneSc hsp4]
      have hload_vp : loadWordOffs (Z := Unit) (specPtr frame) vppiWord σ4 = ({(wv.bv, σ4)}, False) := by
        rw [Vcpu.loadWordOffs_eqA (specPtr frame) vppiWord σ4 (hal3 vppiWord (by unfold vppiWord; omega)), inv4.um, ← hAg vppiWord (by unfold vppiWord; omega)]
      rw [nd_bind_oneSc hload_vp, nd_bind_oneSc (getVcpu_eqA hkv4)]
      exact setVcpu_eqA hkv4
    · have h3b : ¬ (mask.bv &&& smTimer ≠ 0) := fun h => h3 (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
      rw [if_neg h3, WP.spec_ok]
      exact ⟨σ2, by unfold NonDet.when; rw [if_neg h3b]; rfl, inv2⟩
  refine WP.spec_bind hB3 ?_
  rintro s3 ⟨σ3, hsp3, inv3⟩
  -- Helper for `sync_vgic_status` on `WfInv`
  have hSync : ∀ (sc : S) (σc : Fl4SpecA64.State Unit) (invc : WfInv st Z H s σ vc v_tcb sc σc)
      {vc_o : Fl4SpecA64.Vcpu} (hkv : σc.kheap (specPtr vc) = some (.archObj (.vcpu vc_o))),
      vcpu.sync_vgic_status st sc vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3 ⦃ sn =>
        WfInv st Z H s σ vc v_tcb sn
          (updKSc σc (specPtr vc) (.archObj (.vcpu (syncVgicStatus vc_o fl4NumLrs fl4GicV3)))) ⦄ := by
    intro sc σc invc vc_o hkv
    obtain ⟨Jf_c, -, R6_c, -⟩ := hFin sc σc invc
    have hV_c : VcpuRelA (L := L) Z OS Ub sc σc :=
      ⟨invc.core, fun v hv => by obtain ⟨x, hkx, -, -⟩ := invc.core.obj v hv; exact (invc.snap.snap v hv x hkx).2.2.2.2,
       fun v hv x hkx => (invc.snap.snap v hv x hkx).2.1,
       fun v hv x hkx => (invc.snap.snap v hv x hkx).2.2.1,
       fun v hv x hkx => ⟨(invc.snap.snap v hv x hkx).2.2.2.1, invc.snap.mask v hv x hkx⟩,
       fun v hv x hkx i hi => (invc.snap.snap v hv x hkx).1 i hi,
       fun v hv _ ht hne => ⟨(Jf_c.vcRun.vtcb v hv).resolve_left (ht ▸ hne) |> fun h => ht ▸ h, ht ▸ R6_c.vcBack v hv (ht ▸ hne)⟩,
       fun t ht _ hv hne => ⟨(Jf_c.vcRun.tcb t ht).resolve_left (hv ▸ hne) |> fun h => hv ▸ h, hv ▸ R6_c.vcSym1 t ht (hv ▸ hne)⟩,
       fun v hv _ hc hne => ⟨(Jf_c.vcRun.vcpu v hv).resolve_left (hc ▸ hne) |> fun h => hc ▸ h, hc ▸ R6_c.vcSym2 v hv (hc ▸ hne)⟩,
       fun c hc _ hv hne => ⟨(Jf_c.vcRun.run c hc).resolve_left (hv ▸ hne) |> fun h => hv ▸ h, hv ▸ R6_c.runBack c hc (hv ▸ hne)⟩,
       Jf_c.runVcpu, Jf_c.vcRun.disj,
       fun c hc => by
         set it := L.mem sc (L.nodeAt sc c layout.node.IDLE_THREAD)
         have hit : it ∈ Z.T := Jf_c.j.1.idleT c hc
         have hspec : m.idleThreadOf c.val = specPtr it := Jf_c.j.1.sch.idleOf c hc
         have hcn : c.val < n := hCsN c hc
         constructor
         · by_contra hne
           obtain ⟨xt, hxt, -⟩ := Jf_c.ep.tcb it hit
           have hbd := Jf_c.sidle.idleBound c.val hcn
           rw [hspec] at hbd; unfold vcpuOfA at hbd; rw [hxt] at hbd; dsimp only at hbd
           obtain ⟨xt', hxt', htv, -⟩ := invc.core.tcb it hit
           rw [hxt] at hxt'; cases hxt'; rw [hbd] at htv; unfold optRefA at htv
           rw [if_neg hne] at htv; cases htv
         · by_contra hne
           have hst : L.mem sc (stA it) = sched.TS_RUNNING_VM := Jf_c.runVcpu it hit hne
           obtain ⟨x, hx, hts⟩ := Jf_c.sidle.f3 c.val hcn
           rw [hspec] at hx
           obtain ⟨x0, hx0, hrel⟩ := Jf_c.ep.tcb it hit
           rw [hx] at hx0; cases hx0
           have h1 := hrel.st; rw [hst, hts] at h1; exact absurd h1 (by unfold sched.TS_RUNNING_VM tsCode; decide),
       fun v hv hlive => by
         by_contra hnone
         have hdead : DeadA st OS .vcpu sc v := fun y hy hyc => hnone ⟨y, hy, by rw [capAtA_eq]; exact hyc⟩
         rcases hlive with h1 | h2
         · obtain ⟨x, hkx, hvt, -⟩ := invc.core.obj v hv
           have hx := Jf_c.deadExt.vcpu v hv hdead x hkx
           rw [hx] at hvt; unfold optRefA at hvt; rw [if_neg h1] at hvt; cases hvt
         · exact h2 (Jf_c.deadExt.vcDeadRun v hv hdead),
       invc.hHS.vcur ▸ J.curVcpuNone, invc.hw.1 ▸ hVcP⟩
    have hksFit : (L.ksb sc).val + ksSizeA ≤ 2 ^ 64 := by rw [invc.hw.1]; exact J.j.1.ksFit
    have hIdleT : ∀ c ∈ Z.Cs, L.mem sc (L.nodeAt sc c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => Jf_c.j.1.idleT c hc
    refine WP.spec_mono (sync_vgic_status_refinesA hV_c hksFit hCs128 hIdleT hvc hkv) ?_
    rintro sn ⟨hVn, hwn⟩
    have hw_sub : WritesIn st sc sn (WfSet vc v_tcb) :=
      ⟨hwn.1, hwn.2.1, fun q hqa hnf => hwn.2.2 q hqa (fun h => hnf (by
        rcases h with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨vrVgicElrsr, by unfold vrVgicElrsr; decide, rfl⟩)
        · exact Or.inr (Or.inl ⟨vrVgicEisr, by unfold vrVgicEisr; decide, rfl⟩)
        · exact Or.inr (Or.inl ⟨vrVgicMisr, by unfold vrVgicMisr; decide, rfl⟩)))⟩
    have hSn : VcpuStateSnapA Z.V (L.mem sn) (updKSc σc (specPtr vc) (.archObj (.vcpu (syncVgicStatus vc_o fl4NumLrs fl4GicV3)))) :=
      ⟨fun v hv x hkx => ⟨fun i hi => hVn.regs v hv x hkx i hi, hVn.vppi v hv x hkx, hVn.runOff v hv x hkx,
        (hVn.runOut v hv x hkx).1, hVn.owner v hv⟩, fun v hv x hkx => (hVn.runOut v hv x hkx).2⟩
    exact wfInv_step_vcpu invc hkv rfl rfl rfl rfl rfl hw_sub hVn.core hSn (fun t ht reg => by
      obtain ⟨hK, hwa_r⟩ := regA_eq_wa_KA t reg; have hlt := regIdxA_lt reg; rw [hwa_r]
      exact hwn.mem_eq (aligned_wa (hVcP.al_t t ht) _ (by rw [hK]; omega)) (fun h => by
        have hdisj : ∀ r < 64, wa t _ ≠ vcpuRegWA vc r := fun r hr e => by
          rcases vcpuRegWA_in_vcPage hvc hr with ⟨v', hv', ov, hov, -, heq2⟩
          exact hVcP.disj_tcb v' hv' t ht ov _ hov (by rw [hK]; omega) (heq2.symm.trans e.symm)
        rcases h with h | h | h
        · exact hdisj vrVgicElrsr (by unfold vrVgicElrsr; decide) h
        · exact hdisj vrVgicEisr (by unfold vrVgicEisr; decide) h
        · exact hdisj vrVgicMisr (by unfold vrVgicMisr; decide) h))
  -- Block 4: VGIC / VGIC_LR + Block 5: GPRS
  rw [sm_vgic_ok, bind_ok, lift_ok2, bind_ok]
  by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
  · have h4b : mask.bv &&& smVgic ≠ 0 := fun e => by
      have : mask &&& 8#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at h4
    have h4or : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => h4b (by
      have := congrArg (· &&& smVgic) e
      simpa [BitVec.and_or_distrib_left, BitVec.and_assoc, smVgic, smVgicLr] using this)
    obtain ⟨hvg1, hvg_u32, hvg_len, hvg_arr⟩ := hVgic h4or
    obtain ⟨g, hga, hgv⟩ := hP.gic a
    rw [if_pos h4, vcpu_num_lrs_eqA hP a, bind_ok, hga, bind_ok]
    have hgic_b : decide (g = 3#u64) = fl4GicV3 := hgv
    rcases vgic with ⟨vgHcr, vgArr⟩; dsimp only at hvg1 hvg_arr
    change (Std.bind (vcpu.reg_set st s3 vc fl4_abi.consts.vcpu_reg.VGIC_HCR vgHcr) _) ⦃ _ ⦄
    have hset_hcr := vcpu_reg_set_eqA (L := L) s3 vc (i := vrVgicHcr) (by unfold vrVgicHcr; decide) vgHcr
    rw [show (⟨BitVec.ofNat 64 vrVgicHcr⟩ : U64) = fl4_abi.consts.vcpu_reg.VGIC_HCR from by
      unfold vrVgicHcr fl4_abi.consts.vcpu_reg.VGIC_HCR; rfl] at hset_hcr
    rw [hset_hcr, bind_ok]
    obtain ⟨v3, hkv3, -, -⟩ := inv3.core.obj vc hvc
    have inv4 := wfInv_reg_wr inv3 hvc hVcP J.j5.2.1 hkv3 (r := vrVgicHcr) (by unfold vrVgicHcr; decide) vgHcr
      (fun _ => by rw [hvg1]; exact hvg_u32)
    rw [u64_mul_ok (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide), bind_ok, lift_ok2, bind_ok, L.read_eq, bind_ok]
    have hmul_vmcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_VMCR.val * 8#u64.val)⟩ : U64) =
        ⟨BitVec.ofNat 64 (8 * fl4_abi.consts.vcpu_reg.VGIC_VMCR.val)⟩ := by
      congr 1; exact congrArg (BitVec.ofNat 64) (by change _ * 8 = 8 * _; omega)
    rw [hmul_vmcr, wfInv_frame_eq inv4 hvc hVcP hWin hfr_al hfr_dt (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide)]
    have hvmcr_lt : fl4_abi.consts.vcpu_reg.VGIC_VMCR.val < 64 := by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide
    have hset_vmcr := vcpu_reg_set_eqA (L := L) (L.wr s3 (vcpuRegWA vc vrVgicHcr) vgHcr) vc hvmcr_lt
      (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * fl4_abi.consts.vcpu_reg.VGIC_VMCR.val)⟩))
    rw [show (⟨BitVec.ofNat 64 fl4_abi.consts.vcpu_reg.VGIC_VMCR.val⟩ : U64) = fl4_abi.consts.vcpu_reg.VGIC_VMCR from by
      unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; rfl] at hset_vmcr
    rw [hset_vmcr, bind_ok]
    obtain ⟨v4, hkv4, -, -⟩ := inv4.core.obj vc hvc
    have inv5 := wfInv_reg_wr inv4 hvc hVcP J.j5.2.1 hkv4 hvmcr_lt
      (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * fl4_abi.consts.vcpu_reg.VGIC_VMCR.val)⟩))
      (fun e => absurd e (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR vrVgicHcr; decide))
    have hsp5 : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [fl4_abi.consts.vcpu_reg.VGIC_VMCR.val]
        (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgHcr.bv v3)))) =
        ({((), updKSc (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgHcr.bv v3))))
          (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet fl4_abi.consts.vcpu_reg.VGIC_VMCR.val
            (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * fl4_abi.consts.vcpu_reg.VGIC_VMCR.val)⟩)).bv v4))))}, False) := by
      have hload_v : loadWordOffs (Z := Unit) (specPtr frame) fl4_abi.consts.vcpu_reg.VGIC_VMCR.val
          (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgHcr.bv v3)))) =
          ({((L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * fl4_abi.consts.vcpu_reg.VGIC_VMCR.val)⟩)).bv,
            updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgHcr.bv v3))))}, False) := by
        rw [Vcpu.loadWordOffs_eqA (specPtr frame) _ _ (hal3 _ (by omega)), inv4.um, ← hAg _ (by omega)]
      simp only [copyRegsFromFrame, NonDet.mapMx]
      change ((loadWordOffs (specPtr frame) _ >>= fun w => fl4VcpuSet (specPtr vc) _ w) >>= fun _ => NonDet.pure ()) _ = _
      rw [nd_bind_assocSc, nd_bind_oneSc hload_v, nd_bind_oneSc (fl4VcpuSet_eqA _ _ hkv4)]; rfl
    refine WP.spec_bind (wfInv_copy_range inv5 hvc hVcP J.j5.2.1 hWin hfr_al hAg hfr_dt
      (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R0 fl4_abi.consts.vcpu_reg.VGIC_AP0R3; decide)
      (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3; decide)
      (fun r hr1 _ => by
        have : fl4_abi.consts.vcpu_reg.VGIC_AP0R0.val = 40 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R0; rfl
        unfold vrVgicHcr; omega)) ?_
    rintro s6 ⟨σ6, hsp6, inv6⟩
    have hAp1 : (if g = 3#u64 then
          vcpu.copy_reg_range_from_frame st s6 vc frame fl4_abi.consts.vcpu_reg.VGIC_AP1R0 fl4_abi.consts.vcpu_reg.VGIC_AP1R3
        else ok s6) ⦃ s7 =>
        ∃ σ7, (NonDet.when fl4GicV3 <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) σ6 = ({((), σ7)}, False) ∧
          WfInv st Z H s σ vc v_tcb s7 σ7 ⦄ := by
      by_cases hg3 : g = 3#u64
      · have hgv3 : fl4GicV3 = true := by rw [← hgic_b]; simp [hg3]
        rw [if_pos hg3]
        refine WP.spec_mono (wfInv_copy_range inv6 hvc hVcP J.j5.2.1 hWin hfr_al hAg hfr_dt
          (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 fl4_abi.consts.vcpu_reg.VGIC_AP1R3; decide)
          (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3; decide)
          (fun r hr1 _ => by
            have : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = 44 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0; rfl
            unfold vrVgicHcr; omega)) ?_
        rintro s7 ⟨σ7, hsp7, inv7⟩
        have hlo : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = vrVgicAp1r0 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 vrVgicAp1r0; rfl
        have hhi : fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val = vrVgicAp1r3 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3 vrVgicAp1r3; rfl
        exact ⟨σ7, by unfold NonDet.when; rw [if_pos hgv3, ← hlo, ← hhi]; exact hsp7, inv7⟩
      · have hgv3 : fl4GicV3 = false := by rw [← hgic_b]; simp [hg3]
        rw [if_neg hg3, WP.spec_ok]; exact ⟨σ6, by unfold NonDet.when; rw [if_neg (by simp [hgv3])]; rfl, inv6⟩
    refine WP.spec_bind hAp1 ?_
    rintro s7 ⟨σ7, hsp7, inv7⟩
    refine WP.spec_bind (wfInv_write_lrs inv7 hvc hVcP J.j5.2.1 hvg_len hvg_arr) ?_
    rintro s8 ⟨σ8, hsp8, inv8⟩
    rw [hgic_b]
    obtain ⟨v8, hkv8, -, -⟩ := inv8.core.obj vc hvc
    refine WP.spec_bind (hSync s8 σ8 inv8 hkv8) ?_
    intro s9 inv9
    refine WP.spec_mono (hGprs s9 _ inv9) ?_
    rintro s10 ⟨σ10, hsp10, inv10⟩
    refine ⟨σ10, ?_, hFin s10 σ10 inv10⟩
    unfold fl4WriteStateFromFrame
    rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_pos h4b, nd_bind_assocSc,
        nd_bind_oneSc (fl4VcpuSet_eqA vrVgicHcr vgicSpec.1 hkv3)]
    have hcomm_all : (do
        NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2)
        copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr]
        copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
        NonDet.when fl4GicV3 <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3))
        (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3)))) = ({((), σ8)}, False) := by
      have hlrs_b : ∀ p ∈ (List.range fl4NumLrs).zip vgicSpec.2, p.1 < 16 := fun p hp => by
        have := (List.of_mem_zip hp).1; simp only [List.mem_range] at this; have := fl4NumLrs_le_16; omega
      have hreg_list : ∃ rs : List Nat, (∀ r ∈ rs, r < 48) ∧
          (∀ σx, (do copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr]
                     copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
                     NonDet.when fl4GicV3 <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) σx =
                 copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) rs σx) := by
        cases fl4GicV3
        · refine ⟨[vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3, fun r hr => by
              simp [vrVgicVmcr, idxRange, vrVgicAp0r0, vrVgicAp0r3] at hr; omega, fun σx => ?_⟩
          unfold copyRegsFromFrame NonDet.when; rw [if_neg (by decide), mapMx_appendA]
          change _ = (copyRegsFromFrame (specPtr vc) (specPtr frame) [vrVgicVmcr] >>= fun _ =>
            copyRegsFromFrame (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)) σx
          have hpr : (fun _ : Unit => copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3) >>= fun _ => NonDet.pure ()) =
              (fun _ : Unit => copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)) :=
            funext fun _ => funext fun σy => nd_bind_pure_r _ σy
          unfold copyRegsFromFrame at hpr; rw [hpr]; rfl
        · refine ⟨[vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3 ++ idxRange vrVgicAp1r0 vrVgicAp1r3, fun r hr => by
              simp [vrVgicVmcr, idxRange, vrVgicAp0r0, vrVgicAp0r3, vrVgicAp1r0, vrVgicAp1r3] at hr; omega, fun σx => ?_⟩
          unfold copyRegsFromFrame NonDet.when; rw [ite_eq_left rfl, mapMx_appendA]
          have h1 : NonDet.mapMx (fun r => loadWordOffs (Z := Unit) (specPtr frame) r >>= fun w => fl4VcpuSet (specPtr vc) r w)
              ([vrVgicVmcr] ++ idxRange vrVgicAp0r0 vrVgicAp0r3) =
              (NonDet.mapMx (fun r => loadWordOffs (Z := Unit) (specPtr frame) r >>= fun w => fl4VcpuSet (specPtr vc) r w) [vrVgicVmcr] >>= fun _ =>
               NonDet.mapMx (fun r => loadWordOffs (Z := Unit) (specPtr frame) r >>= fun w => fl4VcpuSet (specPtr vc) r w) (idxRange vrVgicAp0r0 vrVgicAp0r3)) :=
            funext fun τ => mapMx_appendA _ _ _ τ
          rw [h1, nd_bind_assocSc]
      obtain ⟨rs, hrs48, hrs_eq⟩ := hreg_list
      have hcomm := copyRegsFromFrame_lrs_comm2 (vc := specPtr vc) (frame := specPtr frame)
        (updKSc_same σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3))))
        hal3 ((List.range fl4NumLrs).zip vgicSpec.2) hlrs_b rs hrs48
      have hrun : (copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) rs >>= fun _ =>
          NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2))
          (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3)))) = ({((), σ8)}, False) := by
        have hstep4 : copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) rs
            (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3)))) = ({((), σ7)}, False) := by
          have hvmcr_eq : fl4_abi.consts.vcpu_reg.VGIC_VMCR.val = vrVgicVmcr := by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR vrVgicVmcr; rfl
          have hap00 : fl4_abi.consts.vcpu_reg.VGIC_AP0R0.val = vrVgicAp0r0 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R0 vrVgicAp0r0; rfl
          have hap03 : fl4_abi.consts.vcpu_reg.VGIC_AP0R3.val = vrVgicAp0r3 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3 vrVgicAp0r3; rfl
          rw [hvmcr_eq] at hsp5 hsp6; rw [hap00, hap03] at hsp6
          rw [← hrs_eq, ← hvg1, nd_bind_oneSc hsp5, nd_bind_oneSc hsp6]; exact hsp7
        rw [nd_bind_oneSc hstep4]; exact hsp8
      rw [← hrun, ← hcomm]
      have hfn : (fun _ : Unit => copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) rs) =
          (fun _ : Unit => do copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr]
                              copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
                              NonDet.when fl4GicV3 <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) :=
        funext fun _ => funext fun σx => (hrs_eq σx).symm
      rw [hfn]
    have hcomm_k : ∀ (k : Unit → SMonad Unit Unit),
        (NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2) >>= fun _ =>
         copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr] >>= fun _ =>
         copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3) >>= fun _ =>
         NonDet.when fl4GicV3 (copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) >>= k)
        (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3)))) = k () σ8 := fun k => by
      have ha : ((do
          NonDet.mapMx (fun (i, w) => fl4VcpuSet (Z := Unit) (specPtr vc) (vrVgicLr0 + i) w) ((List.range fl4NumLrs).zip vgicSpec.2)
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) [vrVgicVmcr]
          copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp0r0 vrVgicAp0r3)
          NonDet.when fl4GicV3 <| copyRegsFromFrame (Z := Unit) (specPtr vc) (specPtr frame) (idxRange vrVgicAp1r0 vrVgicAp1r3)) >>= k)
          (updKSc σ3 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet vrVgicHcr vgicSpec.1 v3)))) = k () σ8 :=
        nd_bind_oneSc hcomm_all k
      have hbind_fn : ∀ (m1 m2 : SMonad Unit Unit) (f : Unit → SMonad Unit Unit),
          ((m1 >>= fun _ => m2) >>= f) = (m1 >>= fun _ => m2 >>= f) := fun _ _ _ => funext fun τ => nd_bind_assocSc _ _ _ τ
      simpa only [nd_bind_assocSc, hbind_fn] using ha
    rw [hcomm_k, nd_bind_oneSc (getVcpu_eqA hkv8), nd_bind_oneSc (setVcpu_eqA hkv8)]
    exact hsp10
  · have h4b : ¬ (mask.bv &&& smVgic ≠ 0) := fun h => h4 (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
    rw [if_neg h4, sm_vgic_lr_ok, bind_ok, lift_ok2, bind_ok]
    by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
    · have h5b : mask.bv &&& smVgicLr ≠ 0 := fun e => by
        have : mask &&& 32#u64 = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at h5
      have h5or : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => h5b (by
        have := congrArg (· &&& smVgicLr) e
        simpa [BitVec.and_or_distrib_left, BitVec.and_assoc, smVgic, smVgicLr] using this)
      obtain ⟨hvg1, hvg_u32, hvg_len, hvg_arr⟩ := hVgic h5or
      obtain ⟨g, hga, hgv⟩ := hP.gic a
      rw [if_pos h5, vcpu_num_lrs_eqA hP a, bind_ok, hga, bind_ok]
      have hgic_b : decide (g = 3#u64) = fl4GicV3 := hgv
      rcases vgic with ⟨vgHcr, vgArr⟩; dsimp only at hvg1 hvg_arr
      change (Std.bind (vcpu.reg_set st s3 vc fl4_abi.consts.vcpu_reg.VGIC_HCR vgHcr) _) ⦃ _ ⦄
      have hset_hcr := vcpu_reg_set_eqA (L := L) s3 vc (i := vrVgicHcr) (by unfold vrVgicHcr; decide) vgHcr
      rw [show (⟨BitVec.ofNat 64 vrVgicHcr⟩ : U64) = fl4_abi.consts.vcpu_reg.VGIC_HCR from by
        unfold vrVgicHcr fl4_abi.consts.vcpu_reg.VGIC_HCR; rfl] at hset_hcr
      rw [hset_hcr, bind_ok]
      obtain ⟨v3, hkv3, -, -⟩ := inv3.core.obj vc hvc
      have inv4 := wfInv_reg_wr inv3 hvc hVcP J.j5.2.1 hkv3 (r := vrVgicHcr) (by unfold vrVgicHcr; decide) vgHcr
        (fun _ => by rw [hvg1]; exact hvg_u32)
      refine WP.spec_bind (wfInv_write_lrs inv4 hvc hVcP J.j5.2.1 hvg_len hvg_arr) ?_
      rintro s5 ⟨σ5, hsp5, inv5⟩
      rw [hgic_b]
      obtain ⟨v5, hkv5, -, -⟩ := inv5.core.obj vc hvc
      refine WP.spec_bind (hSync s5 σ5 inv5 hkv5) ?_
      intro s6 inv6
      refine WP.spec_mono (hGprs s6 _ inv6) ?_
      rintro s7 ⟨σ7, hsp7, inv7⟩
      refine ⟨σ7, ?_, hFin s7 σ7 inv7⟩
      unfold fl4WriteStateFromFrame
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
      unfold NonDet.when; rw [if_pos h5b, nd_bind_assocSc, nd_bind_assocSc,
          nd_bind_oneSc (fl4VcpuSet_eqA vrVgicHcr vgicSpec.1 hkv3), ← hvg1, nd_bind_oneSc hsp5,
          nd_bind_assocSc, nd_bind_oneSc (getVcpu_eqA hkv5), nd_bind_oneSc (setVcpu_eqA hkv5)]; exact hsp7
    · have h5b : ¬ (mask.bv &&& smVgicLr ≠ 0) := fun h => h5 (bne_iff_ne.2 (fun e => h (congrArg UScalar.bv e)))
      rw [if_neg h5]
      refine WP.spec_mono (hGprs s3 σ3 inv3) ?_
      rintro s4 ⟨σ4, hsp4, inv4⟩
      refine ⟨σ4, ?_, hFin s4 σ4 inv4⟩
      unfold fl4WriteStateFromFrame
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
      unfold NonDet.when; rw [if_neg h5b, nd_bind_oneSc (m := NonDet.pure ()) rfl]; exact hsp4

/-! ### Label 68 (`ARMVCPUWriteState`) on `JSyscallA → JStage3A` -/

/-- Local `read_vgic_frame` refinement from slice-local `FrameInputAgreeA` (zero global `FrameMemRelA`). -/
theorem read_vgic_frame_localA {Z : XSetsA} {s : S} {σ : Fl4SpecA64.State Unit} {frame : U64}
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hfr_al : Aligned frame)
    (hAgree : FrameInputAgreeA st s σ frame)
    (hKsOff : ∀ k < 128, ¬ ((L.ksb s).val ≤ (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val ∧
      (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val < (L.ksb s).val + ksSizeA)) :
    vcpu.read_vgic_frame st s frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3 ⦃ res =>
      match res with
      | none => readVgicFrame (specPtr frame) σ = ({(none, σ)}, False)
      | some (hcr, arr) =>
        ∃ lrsList : List Word,
          lrsList.length = fl4NumLrs ∧
          (∀ j (hj : j < fl4NumLrs), (arr.val[j]!).bv = lrsList[j]!) ∧
          readVgicFrame (specPtr frame) σ = ({(some (hcr.bv, lrsList), σ)}, False) ⦄ := by
  let UbW : Set U64 := { b | ∃ k < 128, b = wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ }
  let Z0 : XSetsA := { Z with th := fun _ => none, T := ∅, C := ∅ }
  have hF0 : FrameMemRelA Z0 ∅ UbW (L.ksb s) (L.mem s) σ.machineState.underlyingMemory :=
    ⟨fun b ⟨k, hk, heq⟩ => heq ▸ aligned_wa hfr_al _ (by
        change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega),
     fun b ⟨k, hk, heq⟩ => by
       rw [heq, specPtr_wa_wordA (by omega), loadWordAtA_eq_loadWordAt]
       exact hAgree k hk,
     fun _ h => absurd h (Set.notMem_empty _),
     fun _ _ _ h => absurd h (Set.notMem_empty _),
     fun _ _ _ h => by rcases h with ⟨_, ⟨_, h, -⟩ | ⟨h, -⟩⟩ <;> simp [Z0] at h,
     fun _ _ _ h => absurd h (Set.notMem_empty _),
     fun _ _ _ h => absurd h (Set.notMem_empty _),
     fun _ ⟨k, hk, heq⟩ => heq ▸ hKsOff k hk⟩
  exact read_vgic_frame_refinesA hF0 ⟨hfit, fun k hk => ⟨k, hk, rfl⟩⟩

/-- **Label 68 (`ARMVCPUWriteState`)** on `JSyscallA → JStage3A` (zero global `FrameMemRelA`;
slice-local `FrameInputAgreeA` `[scope limit]` when `mask ≠ 0`). -/
theorem JSyscallA.vcpuWriteStateA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {slot vc length buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Vcpu vc) (hvc : vc ∈ Z.V)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {mi : MessageInfo} {sl : CslotPtr} {excaps : List (Fl4SpecA64.Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List U64}
    (hfp : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer (args.map UScalar.bv))
    (hlbl : fl4LabelOf mi.miLabel = .ext .armVCPUWriteState)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hex0 : ∀ s1, Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      ∃ c0 sl0, excaps[0]? = some (c0, sl0) ∧ CapRelA (capA st s s1) c0)
    (hNoS2 : ∀ s1 p sz r d mp ept asid va, Array.index_usize extra 0#usize = ok s1 →
      capA st s s1 = .Frame p sz r d mp ept asid va → ept = false)
    -- `[scope limit]` slice-local input-frame agreement on the 1 KiB window when `mask ≠ 0`.
    (hAgree : ∀ s1 p sz r mp ept asid va offset mask,
      Array.index_usize extra 0#usize = ok s1 → s1 ≠ 0#u64 →
      capA st s s1 = .Frame p sz r false mp ept asid va →
      args[0]? = some offset → args[1]? = some mask → mask ≠ 0#u64 →
      FrameInputAgreeA st s σ (wa p offset))
    {s3 : S} {a3 : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUWriteState length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (frame mask : U64) (vgicSpec : Word × List Word) (σ3 : Fl4SpecA64.State Unit),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have hU := J3.ubFootDisjA W
  have C := J.vcpuDecCtxA W hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by
    have := hCs c hc; rw [h1] at this; omega
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUWriteState, fl4_abi.label.ARMVCPUReadState, fl4_abi.label.ARMVCPUSetTCB,
    fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUWriteReg,
    fl4_abi.label.ARMVCPUAckVPPI] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_state_transfer at hdec
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen2] at hdec
  have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge2
  | cons offset rest1 =>
    cases hrest_eq : rest1 with
    | nil => simp [hargs_eq, hrest_eq] at hge2
    | cons mask rest2 =>
      have hlt0 : 0 < extra.val.length := by rw [extra.property]; decide
      have hs1_idx : Array.index_usize extra 0#usize = ok (extra.val[0]'hlt0) :=
        eq_of_spec_fd (Array.index_usize_spec extra 0#usize hlt0)
      set s1 := extra.val[0]'hlt0
      rw [hs1_idx, bind_ok] at hdec
      have hisn : obj.Slot.is_null s1 = ok (decide (s1 = 0#u64)) := by unfold obj.Slot.is_null; rfl
      rw [hisn, bind_ok] at hdec
      by_cases hs1_0 : s1 = 0#u64
      · simp [hs1_0, error.truncated, bind_ok] at hdec
      simp only [hs1_0, decide_false, Bool.false_eq_true, ↓reduceIte] at hdec
      have hs1_mem : s1 ∈ extra.val := List.getElem_mem hlt0
      have hs1_OS : s1 ∈ OS := hext s1 hs1_mem hs1_0
      obtain ⟨c0, sl0, hex0_eq, hcapRel0⟩ := hex0 s1 hs1_idx hs1_0
      rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok,
          hargs 0#u64 offset (by simp [hargs_eq]), bind_ok,
          hargs 1#u64 mask (by simp [hargs_eq, hrest_eq]), bind_ok] at hdec
      have hall : fl4_abi.consts.vcpu_state_mask.ALL = ok 63#u64 :=
        eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.ALL.spec
      rw [hall, bind_ok, lift_ok2, bind_ok, lift_ok2, bind_ok] at hdec
      by_cases hmask_bad : (mask &&& ~~~63#u64 != 0#u64) = true
      · rw [if_pos hmask_bad] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hmask_bad] at hdec
      have hmask_ok : mask.bv &&& ~~~smAll = 0 := by
        have h0 : mask &&& ~~~63#u64 = 0#u64 := by
          by_contra hne; exact hmask_bad (bne_iff_ne.2 hne)
        exact congrArg UScalar.bv h0
      have hcap_s1 : obj.Slot.cap st s1 s = ok (capA st s s1) := Fl4ProofsA64.P1.W7.R.ST.capA_eq s s1
      rw [hcap_s1, bind_ok] at hdec
      have hfr_ex : ∃ ptr sz rights is_dev mp ept asid va,
          capA st s s1 = .Frame ptr sz rights is_dev mp ept asid va := by
        cases hc : capA st s s1 <;> rw [hc] at hdec <;>
          first | (simp [error.invalid_cap, bind_ok] at hdec; done) | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      obtain ⟨ptr, sz, rights, is_dev, mp, ept, asid, va, hc_s1⟩ := hfr_ex
      rw [hc_s1] at hdec hcapRel0; dsimp only at hdec
      by_cases hdev : is_dev = true
      · rw [if_pos hdev] at hdec; simp [error.invalid_cap, bind_ok] at hdec
      have hdevF : is_dev = false := by cases is_dev <;> simp_all
      subst hdevF
      rw [if_neg (by decide)] at hdec
      by_cases hko : rights = capability.VM_KERNEL_ONLY
      · rw [if_pos hko] at hdec; simp [error.invalid_cap, bind_ok] at hdec
      rw [if_neg hko] at hdec
      have hbits_ex : ∃ bits, capability.FrameSize.bits sz = ok bits := by
        cases sz <;> exact ⟨_, rfl⟩
      obtain ⟨bits, hbits⟩ := hbits_ex
      obtain ⟨hbits_sp, hbits_lt, hbits_and, hshl⟩ := frameSize_bits_spec2 hbits
      rw [hbits, bind_ok, lift_ok2, bind_ok, hshl, bind_ok, lift_ok2, bind_ok] at hdec
      by_cases hoff64 : (offset &&& 63#u64 != 0#u64) = true
      · rw [if_pos hoff64] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hoff64] at hdec
      have hoff64_eq : offset &&& 63#u64 = 0#u64 := by
        by_contra hne; exact hoff64 (bne_iff_ne.2 hne)
      set size1 : U64 := ⟨BitVec.ofNat 64 (2 ^ bits.val)⟩
      have hsize1_val : size1.val = 2 ^ bits.val := by
        show (BitVec.ofNat 64 (2 ^ bits.val)).toNat = 2 ^ bits.val
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbits_lt)
      by_cases hoff_ge : size1 ≤ offset
      · rw [if_pos hoff_ge] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hoff_ge] at hdec
      have hoff_lt : offset.val < 2 ^ bits.val := by
        have : ¬ size1.val ≤ offset.val := hoff_ge; omega
      have hsub : size1 - offset = ok ⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ := by
        change UScalar.sub size1 offset = _; unfold UScalar.sub
        rw [if_neg (Nat.not_lt.mpr (by omega : offset.val ≤ size1.val))]
        congr 1; apply UScalar.eq_of_val_eq; rw [hsize1_val]; rfl
      rw [hsub, bind_ok] at hdec
      have hsz_c : fl4_abi.consts.vcpu_state_mask.SIZE = 1024#u64 := by
        unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
      rw [hsz_c] at hdec
      by_cases hrem_lt : (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64) < 1024#u64
      · rw [if_pos hrem_lt] at hdec; simp [error.invalid_arg, bind_ok] at hdec
      rw [if_neg hrem_lt] at hdec
      have hoff_sz : 2 ^ bits.val - offset.val ≥ 1024 := by
        have : ¬ (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64).val < 1024 := hrem_lt
        have hv : (⟨BitVec.ofNat 64 (2 ^ bits.val - offset.val)⟩ : U64).val = 2 ^ bits.val - offset.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by omega) hbits_lt; omega)
        omega
      rw [lift_ok2, bind_ok, vcpu_num_lrs_eqA hP a, bind_ok] at hdec
      obtain ⟨g, hga, hgv⟩ := hP.gic a
      rw [hga, bind_ok] at hdec
      rw [sm_vgic_ok, bind_ok, sm_vgic_lr_ok, bind_ok, lift_ok2, bind_ok, lift_ok2, bind_ok] at hdec
      -- Frame window properties from `J7A` (`W.cc`)
      set frame := wa ptr offset
      have hptrH : H ptr = some (.other bits.val) :=
        W.cc.fo s1 hs1_OS ptr sz rights mp ept asid va hc_s1 bits hbits
      have hptrFit : ptr.val + 2 ^ bits.val ≤ 2 ^ 64 := by
        have := J3.sys.ent.heap.fits ptr _ hptrH; simpa [HKind.bits] using this
      have hptrAl : ptr.val % 2 ^ bits.val = 0 := by
        have := J3.sys.ent.heap.align ptr _ hptrH; simpa [HKind.bits] using this
      have hbits12 : 12 ≤ bits.val := by cases sz <;> simp [capability.FrameSize.bits] at hbits <;> subst hbits <;> decide
      have hptr_al8 : ptr.val % 8 = 0 := by
        have h8 : 8 ∣ 2 ^ bits.val := ⟨2 ^ (bits.val - 3), by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega⟩
        exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h8 (Nat.dvd_iff_mod_eq_zero.mpr hptrAl))
      have hoff_al8 : offset.val % 8 = 0 := by
        have h63 := congrArg UScalar.val hoff64_eq
        change (offset.val &&& 63) = 0 at h63
        have h64 : offset.val % 64 = 0 := by
          have := Nat.and_two_pow_sub_one_eq_mod offset.val 6; simpa using this.symm.trans h63
        omega
      have hfr_val : frame.val = ptr.val + offset.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hfr_fit : frame.val + 1024 ≤ 2 ^ 64 := by omega
      have hfr_al : Aligned frame := by show frame.val % 8 = 0; rw [hfr_val]; omega
      have hWin : FrameWinA Ub frame := by
        refine ⟨hfr_fit, fun k hk => ?_⟩
        have hw_val : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = frame.val + 8 * k := by
          rw [wa_valP]
          have hk8 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
            change (BitVec.ofNat 64 (8 * k)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hk8]; exact Nat.mod_eq_of_lt (by omega)
        have hwal : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) := by
          show (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val % 8 = 0; rw [hw_val, hfr_val]; omega
        exact W.fu s1 hs1_OS ptr sz rights mp ept asid va hc_s1 bits hbits _ hwal (by omega) (by omega)
      have hfr_disj_tcb : ∀ t ∈ Z.T, ∀ k < 128, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
          wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ≠ wa t K := fun t ht k hk K _ hK2 e => by
        have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J3.tcbs]; exact ht
        have hne : ptr ≠ t := fun h => by rw [h, htH] at hptrH; cases hptrH
        have hd := J3.sys.ent.heap.disj ptr (.other bits.val) t .tcb hptrH htH hne
        have hft := (hU.tcb_al t ht).fits
        have hw1 : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = frame.val + 8 * k := by
          rw [wa_valP]
          have hk8 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
            change (BitVec.ofNat 64 (8 * k)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hk8]; exact Nat.mod_eq_of_lt (by omega)
        have hw2 : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        have hev := congrArg UScalar.val e; rw [hw1, hw2] at hev
        change ptr.val + 2 ^ bits.val ≤ t.val ∨ t.val + 4096 ≤ ptr.val at hd; omega
      have hAg_m : mask ≠ 0#u64 → FrameInputAgreeA st s σ frame := fun hm =>
        hAgree s1 ptr sz rights mp ept asid va offset mask hs1_idx hs1_0 hc_s1
          (by simp [hargs_eq]) (by simp [hargs_eq, hrest_eq]) hm
      -- Step A: read VGIC frame if `(mask &&& (8 ||| 32)) != 0`
      have hvg_step : ∃ (vgic : U64 × Array U64 16#usize) (vgicSpec : Word × List Word),
          (do let (s1, a1) ← vcpu.stall_vcpu st ar s a vc
              let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
              let s3 ← vcpu.write_state_from_frame st ar s2 a1 vc frame mask vgic
              ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) =
            ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) ∧
          (mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 →
            vgic.1.bv = vgicSpec.1 ∧ vgicSpec.1 >>> 32 = 0 ∧
            vgicSpec.2.length = fl4NumLrs ∧
            (∀ j, j < fl4NumLrs → (vgic.2.val[j]!).bv = vgicSpec.2[j]!) ∧
            readVgicFrame (specPtr frame) σ = ({(some vgicSpec, σ)}, False)) ∧
          (mask.bv &&& (smVgic ||| smVgicLr) = 0 → vgicSpec = (0, [])) := by
        by_cases hvg_m : (mask &&& (8#u64 ||| 32#u64) != 0#u64) = true
        · have hvg_mb : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0 := fun e => by
            have : mask &&& (8#u64 ||| 32#u64) = 0#u64 := u64_eq_of_bv_eq2 e; simp [this] at hvg_m
          have hmnz : mask ≠ 0#u64 := fun e => by subst e; exact hvg_mb (by decide)
          rw [if_pos hvg_m] at hdec
          have hread_vg := read_vgic_frame_localA (st := st) (Z := Z) hfr_fit hfr_al (hAg_m hmnz)
            (fun k hk => by rcases W.col.kb.ksU _ (hWin.2 k hk) with h | h <;> (unfold ksSizeA; omega))
          unfold fl4GicV3 at hread_vg; rw [← hgv] at hread_vg
          obtain ⟨res, hres_eq, hres_sp⟩ := spec_ex_fd hread_vg
          rw [hres_eq, bind_ok] at hdec
          cases res with
          | none => simp [error.invalid_arg, bind_ok] at hdec
          | some vg =>
            rcases vg with ⟨vgHcr, vgArr⟩
            obtain ⟨lrsList, hlrs_len, hlrs_arr, hread_spec⟩ := hres_sp
            have hal3 : ∀ k < 128, bufAddr (specPtr frame) k &&& Fl4SpecA64.mask 3 = 0 := fun k hk => by
              rw [← specPtr_wa_wordA (by omega)]
              exact specPtr_al3 (aligned_wa hfr_al _ (by
                change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]; omega))
            have hvg_u32 : vgHcr.bv >>> 32 = 0 := by
              rw [readVgicFrame_eqA _ _ hal3] at hread_spec
              split_ifs at hread_spec with h_ok
              · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_spec).1)).1
                obtain ⟨hvg_eq, -⟩ := Prod.mk.inj (Option.some.inj heq)
                rw [← hvg_eq]
                have hlt : (sanitizeVgicHcr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)) fl4GicV3).toNat < 2 ^ 32 := by
                  unfold sanitizeVgicHcr
                  cases fl4GicV3
                  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
                    exact lt_of_le_of_lt Nat.and_le_right (by decide)
                  · simp only [↓reduceIte, BitVec.toNat_and]
                    exact lt_of_le_of_lt Nat.and_le_right (by decide)
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                exact Nat.div_eq_of_lt hlt
              · have heq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj hread_spec).1)).1
                cases heq
            exact ⟨(vgHcr, vgArr), (vgHcr.bv, lrsList), hdec,
              fun _ => ⟨rfl, hvg_u32, hlrs_len, hlrs_arr, hread_spec⟩,
              fun h0 => absurd h0 hvg_mb⟩
        · have hvg_m0 : mask.bv &&& (smVgic ||| smVgicLr) = 0 := by
            have h0 : mask &&& (8#u64 ||| 32#u64) = 0#u64 := by
              by_contra hne; exact hvg_m (bne_iff_ne.2 hne)
            exact congrArg UScalar.bv h0
          rw [if_neg hvg_m] at hdec
          exact ⟨(0#u64, Array.repeat 16#usize 0#u64), (0, []), hdec,
            fun hne => absurd hvg_m0 hne,
            fun _ => rfl⟩
      obtain ⟨vgic, vgicSpec, hdec_vg, hvg_pos, hvg_zero⟩ := hvg_step
      -- Step B: `stall_vcpu_local` + `set_thread_state TS_RESTART`
      obtain ⟨⟨s1', a1⟩, hst_eq, hs1'_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
      dsimp only at hs1'_eq hAR1; rw [hs1'_eq] at hst_eq
      rw [hst_eq, bind_ok] at hdec_vg
      have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv =>
        ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb v hv _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
            rw [wa_zero2] at this; exact this.symm,
         by rw [stA_eq_wa]; exact (hpl.disj_tcb v hv _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
      obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
      obtain ⟨x, hkx, hst_ok, hsts_spec, J1, -, osk1, -⟩ :=
        J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
      change Std.bind (sched.set_thread_state st s (L.curW s) sched.TS_RESTART) (fun s2 =>
        Std.bind (vcpu.write_state_from_frame st ar s2 a1 vc frame mask vgic) (fun s3 =>
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1))) = _ at hdec_vg
      rw [hst_ok, bind_ok] at hdec_vg
      set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
      set σ1 := stUpdA σ σ.curThread x .restart
      have J1a : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s2 a1 σ1 m :=
        { J1 with j := ⟨{ J1.j.1 with ar := hAR1 }, J1.j.2⟩ }
      have hSAct1 : SActA σ1 :=
        ⟨fun u hu => J.sact.f1 u hu,
         ⟨{ x with tcbState := .restart }, by unfold σ1 stUpdA setObjA; simp [Function.update], Or.inr (Or.inl rfl)⟩⟩
      have hNoSw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := J.noSwitch
      have hAg_s2 : mask ≠ 0#u64 → FrameInputAgreeA st s2 σ1 frame := fun hm k hk => by
        have hst_al : Aligned (stA (L.curW s)) := by
          rw [stA_eq_wa]; exact aligned_wa (hpl.al_t _ J3.sr.curT) 3328#u64 (by decide)
        have hwal : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) := aligned_wa hfr_al _ (by
          change (BitVec.ofNat 64 (8 * k)).toNat % 8 = 0
          have h8k_lt : 8 * k < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8k_lt]; omega)
        have hne : stA (L.curW s) ≠ wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ := fun e => by
          rw [stA_eq_wa] at e
          have htH : H (L.curW s) = some .tcb := show L.curW s ∈ H.tcbs by rw [J3.tcbs]; exact J3.sr.curT
          have hne_pt : ptr ≠ L.curW s := fun h => by rw [h, htH] at hptrH; cases hptrH
          have hd := J3.sys.ent.heap.disj ptr (.other bits.val) (L.curW s) .tcb hptrH htH hne_pt
          have hft := (hU.tcb_al _ J3.sr.curT).fits
          have hw1 : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = frame.val + 8 * k := by
            rw [wa_valP]
            have hk8 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
              change (BitVec.ofNat 64 (8 * k)).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hk8]; exact Nat.mod_eq_of_lt (by omega)
          have hw2 : (wa (L.curW s) 3328#u64).val = (L.curW s).val + 3328 := by
            have h3328 : (3328#u64 : U64).val = 3328 := rfl
            rw [wa_valP, h3328]; exact Nat.mod_eq_of_lt (by omega)
          have hev := congrArg UScalar.val e; rw [hw1, hw2] at hev
          change ptr.val + 2 ^ bits.val ≤ (L.curW s).val ∨ (L.curW s).val + 4096 ≤ ptr.val at hd; omega
        rw [mem_wr_neA hst_al hwal hne]; exact hAg_m hm k hk
      -- Step C: `vcpu_write_state_from_frame_stage3TA`
      have hwrite := vcpu_write_state_from_frame_stage3TA
        (J1a.toTA hSAct1 hNoSw1) J1a.schedValid J1a.vcpuRec6A
        hP (by rw [show L.ksb s2 = L.ksb s from L.ksb_wr _ _ _]; exact hpl)
        (by rw [show L.ksb s2 = L.ksb s from L.ksb_wr _ _ _]; exact hU)
        hCs128 hCsN hvc hWin hfr_al hAg_s2 hfr_disj_tcb
        (vgic := vgic) (vgicSpec := vgicSpec)
        (fun hm => by obtain ⟨h1, h2, h3, h4, -⟩ := hvg_pos hm; exact ⟨h1, h2, h3, h4⟩)
      obtain ⟨s4, hwr_eq, σ3, hsp3, J3T, hSV3, R6_3, hwf3⟩ := spec_ex_fd hwrite
      rw [hwr_eq, bind_ok] at hdec_vg
      obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj2 hdec_vg)
      have hw_no3 : WritesIn st s2 s3 (VcpuWrFootA st true Z OS s2) :=
        ⟨hwf3.1, hwf3.2.1, fun q hqa hnf => hwf3.2.2 q hqa (fun h => hnf (by
          rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨hnz, K, hK8, hK1, hK2, rfl⟩
          · exact Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩
          · exact Or.inl ⟨vc, hvc, vcpuRegOffA i, by rw [vcpuRegOffA_val hi]; omega, by rw [vcpuRegOffA_val hi]; omega, rfl⟩
          · exact Or.inr (Or.inl ⟨L.mem s2 vc, (J1a.vcRun.vtcb vc hvc).resolve_left hnz, K, hK8, Or.inl ⟨hK1, hK2⟩, rfl⟩)))⟩
      have osk3 : OSKeep st OS s2 s3 := osKeep_of_vcpuWrA (J1a.toTA hSAct1 hNoSw1) J1a.vcpuRec6A.vcOS J1a.vcpuRec6A.frOff hw_no3
      obtain ⟨-, _, sysl3, symL3, -, -, -⟩ :=
        J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
          (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
          hdec0 σ3 m
      have J3_fin : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
        have hZ_eq : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
        have h := J3T.toJA_vcpuA J1a hSV3 R6_3 osk3 sysl3 symL3
        rwa [hZ_eq] at h
      -- Spec decode pin for `ARMVCPUWriteState`
      have heptF : ept = false := hNoS2 s1 ptr sz rights false mp ept asid va hs1_idx hc_s1
      subst heptF
      have hc0_eq : c0 = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights) (frameSizeOfA sz) false (mapDataA mp asid va)) := by
        have h1 := hcapRel0.2.symm
        simpa [absCapA, absFrameE] using h1
      have hframe_eq : stateWindow c0 offset.bv = some (some (specPtr frame)) := by
        rw [hc0_eq]; unfold stateWindow; dsimp only
        have h63 : (offset.bv &&& 63) = 0 := congrArg UScalar.bv hoff64_eq
        have hsp_add : specPtr frame = specPtr ptr + offset.bv := by
          unfold frame specPtr; change (ptr.bv + offset.bv) + pptrShiftA = (ptr.bv + pptrShiftA) + offset.bv
          rw [BitVec.add_assoc, BitVec.add_comm offset.bv pptrShiftA, ← BitVec.add_assoc]
        have hsz_bv : ((1 : Word) <<< pageBitsForSize (frameSizeOfA sz)) = size1.bv := by
          rw [← hbits_sp]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, show (1 : Word).toNat = 1 from rfl, Nat.one_shiftLeft,
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbits_lt), ← hsize1_val]; rfl
        rw [hsz_bv]
        have hcond : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ size1.bv ∨ size1.bv - offset.bv < smSize) := by
          rintro (h | h | h)
          · exact h h63
          · exact hoff_ge h
          · have hsub_toNat : (size1.bv - offset.bv).toNat = 2 ^ bits.val - offset.val := by
              have hle : offset.bv.toNat ≤ size1.bv.toNat := by show offset.val ≤ size1.val; omega
              rw [BitVec.toNat_sub_of_le hle]; show size1.val - offset.val = _; omega
            have hlt : (size1.bv - offset.bv).toNat < (smSize : Word).toNat := h
            have hsm : (smSize : Word).toNat = 1024 := by unfold smSize; decide
            omega
        rw [if_neg hcond, ← hsp_add]
      have hfrd_eq : frameRightsDev c0 = some (vmRightsOfA rights, false) := by rw [hc0_eq]; rfl
      have hne_ko : vmRightsOfA rights ≠ vmKernelOnly := by
        obtain ⟨hr1, hr3, -, -⟩ : 1 ≤ rights.val ∧ rights.val ≤ 3 ∧ _ ∧ _ := hcapRel0.1
        have hrne1 : rights.val ≠ 1 := fun e => hko (UScalar.eq_of_val_eq (by unfold capability.VM_KERNEL_ONLY; exact e))
        intro h
        have hmem : Fl4SpecA64.Rights.allowRead ∈ vmRightsOfA rights := by
          unfold vmRightsOfA
          by_cases h3 : rights.val = 3
          · rw [ite_eq_left h3]; simp [vmReadWrite]
          · have h2 : rights.val = 2 := by omega
            rw [ite_eq_right h3, ite_eq_left h2]; simp [vmReadOnly]
        rw [h] at hmem; simp [vmKernelOnly] at hmem
      have hargs2 : args = offset :: mask :: rest2 := by rw [hargs_eq, hrest_eq]
      have hfp2 : VcpuFrontPinA Z.th σ slot mi sl (.archObjectCap (.vcpuCap (specPtr vc))) excaps buffer
          ((offset :: mask :: rest2).map UScalar.bv) := hargs2 ▸ hfp
      have hpin : VcpuDecPinA call Z.th σ slot
          (.invokeArchObject (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec))) := by
        refine ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer,
          (offset :: mask :: rest2).map UScalar.bv, hfp2, fun cptr => fl4DecodeInvocation_vcpu_of_archA ?_⟩
        rw [hlbl]; unfold fl4ArchDecodeInvocation
        simp only [↓reduceIte, decodeVcpuStateTransfer, NonDetE.whenE, the]
        have hex_ne : excaps ≠ [] := fun h => by rw [h] at hex0_eq; cases hex0_eq
        simp only [List.map_cons, hex_ne, or_false,
          List.getElem?_cons_zero, List.getElem?_cons_succ, hmask_ok, ne_eq, not_true_eq_false]
        rw [if_neg (by simp), if_neg (by simp), hex0_eq]
        dsimp only; rw [hfrd_eq, hframe_eq]
        simp only [Bool.false_eq_true, or_false, false_and, hne_ko, not_false_eq_true, ↓reduceIte,
          NonDetE.liftME, NonDetE.returnOk]
        have hpure_b : ∀ {α β : Type} (x : α) (f : α → SEMonad Unit β) (τ : State Unit),
            (pure x >>= f).run τ = (f x).run τ := fun x f τ => by
          change ((NonDet.pure (Except.ok x) >>= ExceptT.bindCont f) τ) = (f x).run τ
          rw [nd_bind_oneSc (m := NonDet.pure (Except.ok x)) rfl]; rfl
        have hlift_b : ∀ {α : Type} (m : SEMonad Unit α) (f : α → SEMonad Unit Fl4ArchInvocation)
            (v : α) (τ : State Unit),
            m.run τ = ({(.ok v, τ)}, False) → (m >>= f).run τ = (f v).run τ := fun m f v τ hm => by
          change ((m.run >>= ExceptT.bindCont f) τ) = (f v).run τ
          rw [nd_bind_oneSc hm]; rfl
        refine (hlift_b _ _ (Fl4VcpuInvocation.stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec) σ ?_).trans rfl
        rw [hpure_b, hpure_b, hpure_b]
        by_cases hvg_mb : mask.bv &&& (smVgic ||| smVgicLr) ≠ 0
        · rw [ite_eq_left ⟨by decide, hvg_mb⟩]
          have hread_s := (hvg_pos hvg_mb).2.2.2.2
          rw [ndE_liftE_bind _ _ _ _ (some vgicSpec) hread_s]; rfl
        · push_neg at hvg_mb
          rw [ite_eq_right (fun h => h.2 hvg_mb), hvg_zero hvg_mb]; rfl
      have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
          (.vcpu (.stateTransfer (specPtr vc) (specPtr frame) mask.bv false vgicSpec))).run σ1).1 := by
        unfold fl4ArchPerformInvocation fl4PerformVcpuInv
        simp only [Bool.false_eq_true, ↓reduceIte, NonDetE.liftE]
        have hfl : fl4VcpuFlush (Z := Unit) (specPtr vc) σ1 = ({((), σ1)}, False) := by
          unfold fl4VcpuFlush NonDet.when
          rw [nd_bind_oneSc (m := NonDet.gets _) rfl, J1a.curVcpuNone]; simp; rfl
        change (Except.ok [], σ3) ∈ (((fl4VcpuFlush (specPtr vc) >>=
          fun _ => fl4WriteStateFromFrame (specPtr vc) (specPtr frame) mask.bv vgicSpec >>=
            fun _ => pure ([] : List Data)) >>= fun r => pure (Except.ok r)) σ1).1
        rw [nd_bind_oneSc (by rw [nd_bind_oneSc hfl, nd_bind_oneSc hsp3]; rfl)]
        exact Set.mem_singleton _
      exact ⟨x, frame, mask, vgicSpec, σ3, hkx, hpin, hsts_spec, hperf, J3_fin⟩

end arms2

end
end Fl4ProofsA64.P3
