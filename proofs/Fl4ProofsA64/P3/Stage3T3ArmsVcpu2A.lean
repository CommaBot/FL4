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

end arms2

end
end Fl4ProofsA64.P3
