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
        obtain ⟨res_c, -, hw_c, σe, hcr_eq, Je, -, -, -, -, -, -, -, hvc_eq, -, -, -, -, -, -, ht_pres⟩ := spec_ex_fd hcr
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
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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
    have hUserFr'' : UserFrSpecA st OS s' σ'' :=
      R6'.userFr.keepA (fun _ _ => rfl) fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
    have hR6'' : VcpuRec6A st { Z with hw := hw' } OS Bf s' σ'' :=
      ⟨hSnap'', R6'.vcSym1, R6'.vcSym2, R6'.vcBack, R6'.runBack, R6'.vcOS, R6'.frOff, hUserFr'', R6'.bfSpec⟩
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
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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
  have hUserFr' : UserFrSpecA st OS s' σ' :=
    R6.userFr.keepA capE fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
  have hR6' : VcpuRec6A st Z OS Bf s' σ' := by
    refine ⟨hSnap', fun u hu hne => ?_, fun v hv hne => ?_, fun v hv hne => ?_, fun u hu hne => ?_,
      R6.vcOS, hFrOff', hUserFr', R6.bfSpec⟩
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
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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

end arms2

end
end Fl4ProofsA64.P3
