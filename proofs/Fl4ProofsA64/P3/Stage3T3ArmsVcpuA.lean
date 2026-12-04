/-
P3 (aarch64, A64-P3 S4 VCPU, Phase 1): **the 4 VCPU reg/IRQ invocation arms at a syscall entry**
(`JSyscallA → JStage3A`), with Plan B `hpin`-compatible `VcpuFrontPinA` / `VcpuDecPinA` pinning:

* **`JSyscallA.vcpuAckVppiA`** (label 64 `ARMVCPUAckVPPI`)
* **`JSyscallA.vcpuReadRegA`** (label 62 `ARMVCPUReadReg`)
* **`JSyscallA.vcpuWriteRegA`** (label 63 `ARMVCPUWriteReg`)
* **`JSyscallA.vcpuInjectIrqA`** (label 61 `ARMVCPUInjectIRQ`)

Shared lifters:
* `vcpu_reg_sync_wrA`: `VcpuStateSnapA` + non-link `VcPage` `WritesIn` across `vcpu.reg_set` +
  optional `vcpu.sync_vgic_status`.
* `JStage3A.of_reply1A`: lifts `vspace.reply1` (used by `ReadReg`) from `J1` (post-`of_restartCurA`)
  + `decodeFinA` to `JStage3A` via `JStage3A.of_schedWrN`.

Named premises: `[P]` `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `VcpuArchKeepsA`,
`VcpuPlatAgreeA` (ReadReg/WriteReg/InjectIRQ); `[S]` `numNodes = 1` (stall); `#8b-C` `Vcpu8bCA`
(3 fields). New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuBridgeA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3TcbF0A
import Fl4ProofsA64.P3.EpXferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section arms
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s s3 : S} {a a3 : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-! ### Small private helpers -/

private theorem lift_okA {α : Type} (x : α) : (lift x : Result α) = ok x := rfl

private theorem u64_sub_okA {x y : U64} (hle : y.val ≤ x.val) :
    x - y = ok ⟨BitVec.ofNat 64 (x.val - y.val)⟩ := by
  obtain ⟨r, hr, hval⟩ := spec_ex_fd (UScalar.sub_spec (x := x) (y := y) (by omega))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq
  rw [hval.1]
  change _ = (BitVec.ofNat 64 (x.val - y.val)).toNat
  rw [BitVec.toNat_ofNat]
  have hx := x.hBounds
  simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits] at hx
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem u64_shl_okA (x : U64) (y : I32) (hy0 : 0 ≤ y.val) (hy64 : y.val < 64) :
    (x <<< y) = ok ⟨x.bv <<< y.val.toNat⟩ := by
  obtain ⟨r, hr, hbv⟩ := spec_ex_fd (U64.ShiftLeft_IScalar_spec (x := x) (y := y) hy0 hy64)
  rw [hr]; exact congrArg ok (u64_eq_of_bv_eq hbv.2)

private theorem u64_shr_okA (x : U64) (y : I32) (hy0 : 0 ≤ y.val) (hy64 : y.val < 64) :
    (x >>> y) = ok ⟨x.bv >>> y.val.toNat⟩ := by
  obtain ⟨r, hr, hbv⟩ := spec_ex_fd (U64.ShiftRight_IScalar_spec (x := x) (y := y) hy0 hy64)
  rw [hr]; exact congrArg ok (u64_eq_of_bv_eq hbv.2)

private theorem ndE_whenE_falseA {β : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (e : SEMonad Unit Unit) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.whenE P e >>= f).run σ = (f ()).run σ := by
  unfold NonDetE.whenE; rw [if_neg h]
  exact nd_bind_oneSc (f := ExceptT.bindCont f)
    (show (pure () : SEMonad Unit Unit).run σ = ({(Except.ok (), σ)}, False) from rfl)

private theorem ndE_unlessE_trueA {β : Type} {P : Prop} [Decidable P] (h : P)
    (e : SEMonad Unit Unit) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.unlessE P e >>= f).run σ = (f ()).run σ := by
  unfold NonDetE.unlessE; rw [if_pos h]
  exact nd_bind_oneSc (f := ExceptT.bindCont f)
    (show (pure () : SEMonad Unit Unit).run σ = ({(Except.ok (), σ)}, False) from rfl)

private theorem ndE_liftE_bindA {α β : Type} (m : SMonad Unit α) (f : α → SEMonad Unit β)
    (σ : State Unit) (x : α) (hm : m σ = ({(x, σ)}, False)) :
    (NonDetE.liftE m >>= f).run σ = (f x).run σ := by
  have h1 : (NonDetE.liftE m : SEMonad Unit α).run σ = ({(Except.ok x, σ)}, False) := by
    unfold NonDetE.liftE ExceptT.lift ExceptT.mk
    exact nd_bind_oneSc (f := fun a => NonDet.pure (Except.ok a)) hm
  exact nd_bind_oneSc (f := ExceptT.bindCont f) h1

private theorem vcpuRelA_toSnapA {Ub : Set U64} {s' : S} {σ' : State Unit}
    (hV : VcpuRelA (L := L) Z OS Ub s' σ') : VcpuStateSnapA Z.V (L.mem s') σ' :=
  ⟨fun v hv x hkx => ⟨hV.regs v hv x hkx, hV.vppi v hv x hkx, hV.runOff v hv x hkx, (hV.runOut v hv x hkx).1⟩⟩

private theorem vcPage_nonLink_of_regA {Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {vc : U64} (hvc : vc ∈ Z.V) {i : Nat} (hi : i < 64) :
    ∀ b, b = vcpuRegWA vc i → VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64 := by
  rintro _ rfl
  refine ⟨vcpuRegWA_in_vcPage hvc hi, fun u hu => ?_⟩
  have hwa0 : wa u 0#u64 = u := by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hoff_lt : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val < 4096 := by
    change (BitVec.ofNat 64 (64 + 8 * i)).toNat < 4096
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hoff_ne0 : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64) ≠ 0#u64 := fun h => by
    have hv := congrArg UScalar.val h
    change (BitVec.ofNat 64 (64 + 8 * i)).toNat = 0 at hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hoff_ne24 : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64) ≠ 24#u64 := fun h => by
    have hv := congrArg UScalar.val h
    change (BitVec.ofNat 64 (64 + 8 * i)).toNat = 24 at hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; omega
  by_cases heq : u = vc
  · subst heq
    have h1 := hP.same_vcpu_ne (o₁ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) (o₂ := 0#u64) hu hoff_lt (by decide) hoff_ne0
    rw [hwa0] at h1
    exact ⟨h1, hP.same_vcpu_ne (o₁ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) (o₂ := 24#u64) hu hoff_lt (by decide) hoff_ne24⟩
  · have h1 := hP.disj_vcpu (ov₁ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) (ov₂ := 0#u64) hvc hu (Ne.symm heq) hoff_lt (by decide)
    rw [hwa0] at h1
    exact ⟨h1, hP.disj_vcpu (ov₁ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) (ov₂ := 24#u64) hvc hu (Ne.symm heq) hoff_lt (by decide)⟩

private theorem vcpu_reg_sync_wrA {Ub : Set U64} {s2 : S} {σ1 : State Unit} {vc : U64} {v : Fl4SpecA64.Vcpu}
    (hV2 : VcpuRelA (L := L) Z OS Ub s2 σ1)
    (hksFit2 : (L.ksb s2).val + ksSizeA ≤ 2 ^ 64)
    (hCs128 : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT2 : ∀ c ∈ Z.Cs, L.mem s2 (L.nodeAt s2 c layout.node.IDLE_THREAD) ∈ Z.T)
    (hvc : vc ∈ Z.V) (hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (reg : U64) (hreg : reg.val < 64) (val : U64)
    (hhcr32 : reg.val = vrVgicHcr → ucast 64 (ucast 32 val.bv) = val.bv) (doSync : Bool) :
    (do
      let s3 ← vcpu.reg_set st s2 vc reg val
      if doSync then vcpu.sync_vgic_status st s3 vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3
      else ok s3) ⦃ s' =>
      let v1 := fl4VcpuRegSet reg.val val.bv v
      let v2 := if doSync then syncVgicStatus v1 fl4NumLrs fl4GicV3 else v1
      let σ2 := updKSc σ1 (specPtr vc) (.archObj (.vcpu v2))
      VcpuStateSnapA Z.V (L.mem s') σ2 ∧
      WritesIn st s2 s' (fun b => VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64) ∧
      v2.vcpuTcb = v.vcpuTcb ∧ v2.vcpuExt.runCaller = v.vcpuExt.runCaller ⦄ := by
  have hreg_eq : reg = ⟨BitVec.ofNat 64 reg.val⟩ := by
    apply UScalar.eq_of_val_eq
    change reg.val = (BitVec.ofNat 64 reg.val).toNat
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hset : vcpu.reg_set st s2 vc reg val = ok (L.wr s2 (vcpuRegWA vc reg.val) val) := by
    conv_lhs => rw [hreg_eq]
    exact vcpu_reg_set_eqA s2 vc hreg val
  rw [hset, bind_ok]
  set s3 := L.wr s2 (vcpuRegWA vc reg.val) val
  have hreg_al : Aligned (vcpuRegWA vc reg.val) := hV2.place.vcPage_al (vcpuRegWA_in_vcPage hvc hreg)
  have hV3 := hV2.upd_regA hksFit2 hCs128 hIdleT2 hvc hkv1 hreg val hhcr32
  have hmeta1 := fl4VcpuRegSet_pres_metaA reg.val val.bv v
  have hw3 : WritesIn st s2 s3 (fun b => b = vcpuRegWA vc reg.val) := writesIn_wr hreg_al
  cases doSync with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨vcpuRelA_toSnapA hV3, hw3.mono (vcPage_nonLink_of_regA hV2.place hvc hreg), hmeta1.1, hmeta1.2.2.1⟩
  | true =>
    simp only [↓reduceIte]
    have hksFit3 : (L.ksb s3).val + ksSizeA ≤ 2 ^ 64 := by rw [L.ksb_wr]; exact hksFit2
    have hIdleT3 : ∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => by
      have hni : L.nodeAt s3 c layout.node.IDLE_THREAD = L.nodeAt s2 c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [L.ksb_wr]
      have hal_ni := hV2.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
      have hne_ni : vcpuRegWA vc reg.val ≠ L.nodeAt s2 c layout.node.IDLE_THREAD :=
        fun heq => hV2.place.disj_node hksFit2 (vcpuRegWA_in_vcPage hvc hreg) (hCs128 c hc)
          (by unfold layout.node.IDLE_THREAD; decide) heq
      rw [hni, mem_wr_neA hreg_al hal_ni hne_ni]; exact hIdleT2 c hc
    refine WP.spec_mono (sync_vgic_status_refinesA hV3 hksFit3 hCs128 hIdleT3 hvc (updKSc_same σ1 _ _)) ?_
    rintro s4 ⟨hV4, hwr4⟩
    have hmeta2 := syncVgicStatus_pres_metaA (fl4VcpuRegSet reg.val val.bv v) fl4NumLrs fl4GicV3
    have hsnap4 : VcpuStateSnapA Z.V (L.mem s4)
        (updKSc σ1 (specPtr vc) (.archObj (.vcpu (syncVgicStatus (fl4VcpuRegSet reg.val val.bv v) fl4NumLrs fl4GicV3)))) := by
      have hid : updKSc (updKSc σ1 (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet reg.val val.bv v))))
          (specPtr vc) (.archObj (.vcpu (syncVgicStatus (fl4VcpuRegSet reg.val val.bv v) fl4NumLrs fl4GicV3))) =
          updKSc σ1 (specPtr vc) (.archObj (.vcpu (syncVgicStatus (fl4VcpuRegSet reg.val val.bv v) fl4NumLrs fl4GicV3))) := by
        unfold updKSc; simp [Function.update_idem]
      rw [← hid]; exact vcpuRelA_toSnapA hV4
    refine ⟨hsnap4, (hw3.trans hwr4).mono ?_, hmeta2.1.trans hmeta1.1, hmeta2.2.2.1.trans hmeta1.2.2.1⟩
    intro b hb
    rcases hb with rfl | (rfl | rfl | rfl)
    · exact vcPage_nonLink_of_regA hV2.place hvc hreg _ rfl
    · exact vcPage_nonLink_of_regA hV2.place hvc (by unfold vrVgicElrsr; omega) _ rfl
    · exact vcPage_nonLink_of_regA hV2.place hvc (by unfold vrVgicEisr; omega) _ rfl
    · exact vcPage_nonLink_of_regA hV2.place hvc (by unfold vrVgicMisr; omega) _ rfl

private theorem vcpu8bCA_of_restartA {xct : Fl4SpecA64.Tcb} {J7 : JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {Ub : Set U64} (hpl : VcPlacedA Z OS Ub (L.ksb s))
    (C8 : Vcpu8bCA st Z s σ) (hkct : σ.kheap σ.curThread = some (.tcb xct)) :
    Vcpu8bCA st Z (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread xct .restart) := by
  have hcurT : L.curW s ∈ Z.T := J.sr.curT
  have hst_al : Aligned (stA (L.curW s)) := by
    rw [stA_eq_wa]; exact aligned_wa (hpl.al_t _ hcurT) 3328#u64 (by decide)
  refine ⟨fun v hv => ?_, fun v hv x hkx => ?_, fun t ht hne => ?_⟩
  · have hne : stA (L.curW s) ≠ wa v 8#u64 := by
      rw [stA_eq_wa]; exact (hpl.disj_tcb v hv _ hcurT 8#u64 3328#u64 (by decide) (by decide)).symm
    rw [mem_wr_neA hst_al (aligned_wa (hpl.vc_al hv) 8#u64 (by decide)) hne]
    exact C8.vcOwner v hv
  · have hne_ct : specPtr v ≠ σ.curThread := fun h => by
      rw [h] at hkx; unfold stUpdA setObjA at hkx; simp [Function.update] at hkx
    unfold stUpdA setObjA at hkx; simp [Function.update, hne_ct] at hkx
    exact C8.runOutMask v hv x hkx
  · have hne1 : stA (L.curW s) ≠ wa t 3664#u64 := by
      rw [stA_eq_wa]; intro h
      have h1 := J.sr.core.tcbs _ hcurT; have h2 := J.sr.core.tcbs t ht
      have he := congrArg UScalar.val h
      rw [Notif.tfield_val h1 (by decide), Notif.tfield_val h2 (by decide)] at he
      have := h1.align; have := h2.align; simp at he; omega
    have hne2 : stA (L.curW s) ≠ runVcpuA t := by
      rw [stA_eq_wa, runVcpuA]; intro h
      have h1 := J.sr.core.tcbs _ hcurT; have h2 := J.sr.core.tcbs t ht
      have he := congrArg UScalar.val h
      rw [Notif.tfield_val h1 (by decide), Notif.tfield_val h2 (by decide)] at he
      have := h1.align; have := h2.align; simp at he; omega
    rw [mem_wr_neA hst_al (aligned_wa (hpl.al_t t ht) 3664#u64 (by decide)) hne1] at hne
    rw [mem_wr_neA hst_al (by unfold runVcpuA; exact aligned_wa (hpl.al_t t ht) 3672#u64 (by decide)) hne2]
    exact C8.bind_run_disj t ht hne

private theorem sanitizeVgicHcr_u32A (v : Fl4SpecA64.Word) (gicV3 : Bool) :
    ucast 64 (ucast 32 (sanitizeVgicHcr v gicV3)) = sanitizeVgicHcr v gicV3 := by
  have hlt : (sanitizeVgicHcr v gicV3).toNat < 2 ^ 32 := by
    unfold sanitizeVgicHcr
    cases gicV3
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · simp only [↓reduceIte, BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  apply BitVec.eq_of_toNat_eq
  simp [ucast]; omega

private theorem vcpu_inject_lr_eqA (virq priority group : U64) (g : U64)
    (hgb : (decide (g = 3#u64)) = fl4GicV3) :
    (if g = 3#u64 then do
      let i4 ← 1#u64 <<< 62#i32
      let i5 ← lift (group &&& 1#u64)
      let i6 ← i5 <<< 60#i32
      let i7 ← lift (i4 ||| i6)
      let i8 ← lift (priority &&& 255#u64)
      let i9 ← i8 <<< 48#i32
      let i10 ← lift (i7 ||| i9)
      let i11 ← 1#u64 <<< 41#i32
      let i12 ← lift (i10 ||| i11)
      ok (i12 ||| virq)
    else do
      let i4 ← lift (group &&& 1#u64)
      let i5 ← i4 <<< 30#i32
      let i6 ← 1#u64 <<< 28#i32
      let i7 ← lift (i5 ||| i6)
      let i8 ← lift (priority &&& 31#u64)
      let i9 ← i8 <<< 23#i32
      let i10 ← lift (i7 ||| i9)
      let i11 ← 1#u64 <<< 19#i32
      let i12 ← lift (i10 ||| i11)
      let i13 ← lift (virq &&& 1023#u64)
      ok (i12 ||| i13)) = ok ⟨fl4InjectLr virq.bv priority.bv group.bv fl4GicV3⟩ := by
  unfold fl4InjectLr
  by_cases hg3 : g = 3#u64
  · have hfl : fl4GicV3 = true := by rw [← hgb, decide_eq_true hg3]
    rw [if_pos hg3, if_pos hfl]
    simp only [lift_okA, bind_ok,
      u64_shl_okA 1#u64 62#i32 (by decide) (by decide),
      u64_shl_okA (group &&& 1#u64) 60#i32 (by decide) (by decide),
      u64_shl_okA (priority &&& 255#u64) 48#i32 (by decide) (by decide),
      u64_shl_okA 1#u64 41#i32 (by decide) (by decide)]
    exact congrArg ok (u64_eq_of_bv_eq rfl)
  · have hfl : fl4GicV3 = false := by rw [← hgb, decide_eq_false hg3]
    rw [if_neg hg3, if_neg (by rw [hfl]; decide)]
    simp only [lift_okA, bind_ok,
      u64_shl_okA (group &&& 1#u64) 30#i32 (by decide) (by decide),
      u64_shl_okA 1#u64 28#i32 (by decide) (by decide),
      u64_shl_okA (priority &&& 31#u64) 23#i32 (by decide) (by decide),
      u64_shl_okA 1#u64 19#i32 (by decide) (by decide)]
    exact congrArg ok (u64_eq_of_bv_eq rfl)

private theorem bind_ok_pairA {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); f a b) = f x y := by
  rw [bind_ok]; rfl

/-! ### `JStage3A.of_reply1A`: record-level lifter for `vspace.reply1` (`ReadReg`) -/

private theorem reply1_regs_eqA {s1 : S} {t v : U64} (hta : TcbAddr t) (call : Bool) :
    (if call then do
      let buf ← msg.lookup_ipc_buffer st s1 true t
      let s2 ← obj.Tcb.set_reg st t s1 layout.reg.BADGE 0#u64
      let (n, s3) ← msg.set_mr st s2 t buf 0#u64 v
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
      msg.set_msg_info st s3 t mi
    else ok s1) ⦃ s2 =>
      WritesIn st s1 s2 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) ∧
      (call = true →
        L.mem s2 (Endp.regA t layout.reg.BADGE) = 0#u64 ∧
        L.mem s2 (Endp.regA t layout.reg.X2) = v ∧
        (L.mem s2 (Endp.regA t layout.reg.MSG_INFO)).bv = Fl4SpecA64.messageInfoToData ⟨Fl4SpecA64.natToLen 1, 0, 0, 0⟩ ∧
        ∀ r : U64, r.val < 37 → r ≠ layout.reg.BADGE → r ≠ layout.reg.X2 → r ≠ layout.reg.MSG_INFO →
          L.mem s2 (Endp.regA t r) = L.mem s1 (Endp.regA t r)) ∧
      (call = false → s2 = s1) ⦄ := by
  cases call with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨WritesIn.refl s1 _, fun h => absurd h (by decide), fun _ => rfl⟩
  | true =>
    have hreg : ∀ (s0 : S) (r val : U64), r.val < 37 →
        obj.Tcb.set_reg st t s0 r val ⦃ s' =>
          s' = L.wr s0 (Endp.regA t r) val ∧
          WritesIn st s0 s' (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) ⦄ := fun s0 r val hr => by
      rw [set_reg_eqA, WP.spec_ok]
      refine ⟨rfl, ?_⟩
      have hK := Endp.regA_val hta hr
      have hal := hta.align; have hfit := hta.fits
      have hA : Aligned (Endp.regA t r) := by unfold Aligned; omega
      refine (writesIn_wr hA).mono fun b hb => ?_
      subst hb
      refine ⟨⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩, ?_, ?_, ?_⟩
      · change 256 ≤ (BitVec.ofNat 64 (256 + 8 * r.val)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · change (BitVec.ofNat 64 (256 + 8 * r.val)).toNat < 3328
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · apply UScalar.eq_of_val_eq
        rw [wa_valP, hK]
        change _ = (t.val + (BitVec.ofNat 64 (256 + 8 * r.val)).toNat) % 2 ^ 64
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have htr : ∀ {s0 s' s'' : S},
        WritesIn st s0 s' (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) →
        WritesIn st s' s'' (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) →
        WritesIn st s0 s'' (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) :=
      fun h1 h2 => (h1.trans h2).mono fun _ h => h.elim id id
    have hreg_ne : ∀ r1 r2 : U64, r1.val < 37 → r2.val < 37 → r1 ≠ r2 → Endp.regA t r1 ≠ Endp.regA t r2 := by
      intro r1 r2 h1 h2 hne e
      have hv := congrArg UScalar.val e
      rw [Endp.regA_val hta h1, Endp.regA_val hta h2] at hv
      exact hne (UScalar.eq_of_val_eq (by omega))
    have hal_r : ∀ r : U64, r.val < 37 → Aligned (Endp.regA t r) := fun r hr => by
      have := Endp.regA_val hta hr; have := hta.align; unfold Aligned; omega
    simp only [↓reduceIte]
    refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s1 true t L.total) fun buf _ => ?_
    refine WP.spec_bind (hreg s1 layout.reg.BADGE 0#u64 (by simp [layout.reg.BADGE, layout.reg.X0])) ?_
    rintro s2 ⟨rfl, w2⟩
    unfold msg.set_mr
    simp only [show (0#u64 < msg.N_MSG_REGISTERS) = True from by simp [msg.N_MSG_REGISTERS], if_true,
      msg.msg_register, Aeneas.Std.bind_ok]
    refine WP.spec_bind (Pₘ := fun r : U64 × S => r.1 = 1#u64 ∧ r.2 = L.wr (L.wr s1 (Endp.regA t layout.reg.BADGE) 0#u64) (Endp.regA t layout.reg.X2) v ∧
        WritesIn st (L.wr s1 (Endp.regA t layout.reg.BADGE) 0#u64) r.2 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K)) ?_ ?_
    · refine WP.spec_bind (hreg _ layout.reg.X2 v (by simp [layout.reg.X2])) ?_
      rintro s3 ⟨rfl, w3⟩
      have h01 : core.num.U64.wrapping_add 0#u64 1#u64 = 1#u64 := by
        apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
      simp only [h01, lift_okA, Aeneas.Std.bind_ok]
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, w3⟩
    rintro ⟨n, s3⟩ ⟨rfl, rfl, w3⟩
    unfold msginfo.MessageInfo.new
    simp only [Aeneas.Std.bind_ok]
    refine WP.spec_mono (set_msg_info_specA (L.wr (L.wr s1 (Endp.regA t layout.reg.BADGE) 0#u64) (Endp.regA t layout.reg.X2) v) t 0#u64 1#u64 (by decide)) ?_
    rintro s4 ⟨wmi, rfl, hwmi⟩
    have w4 : WritesIn st (L.wr (L.wr s1 (Endp.regA t layout.reg.BADGE) 0#u64) (Endp.regA t layout.reg.X2) v)
        (L.wr (L.wr (L.wr s1 (Endp.regA t layout.reg.BADGE) 0#u64) (Endp.regA t layout.reg.X2) v) (Endp.regA t layout.reg.MSG_INFO) wmi)
        (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) := by
      have hK := Endp.regA_val hta (by simp [layout.reg.MSG_INFO, layout.reg.X1] : layout.reg.MSG_INFO.val < 37)
      have hA : Aligned (Endp.regA t layout.reg.MSG_INFO) := hal_r _ (by simp [layout.reg.MSG_INFO, layout.reg.X1])
      refine (writesIn_wr hA).mono fun b hb => ?_
      subst hb
      refine ⟨264#u64, by decide, by decide, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [wa_valm, hK]
      have h1 : layout.reg.MSG_INFO.val = 1 := by unfold layout.reg.MSG_INFO layout.reg.X1; rfl
      rw [h1, Nat.mod_eq_of_lt (by have := hta.fits; change t.val + 264 < 2 ^ 64; omega)]; change _ = t.val + 264; omega
    refine ⟨htr w2 (htr w3 w4), fun _ => ?_, fun h => by cases h⟩
    have h0a := hal_r layout.reg.BADGE (by simp [layout.reg.BADGE, layout.reg.X0])
    have h1a := hal_r layout.reg.MSG_INFO (by simp [layout.reg.MSG_INFO, layout.reg.X1])
    have h2a := hal_r layout.reg.X2 (by simp [layout.reg.X2])
    have h10 : Endp.regA t layout.reg.MSG_INFO ≠ Endp.regA t layout.reg.BADGE :=
      hreg_ne _ _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (by simp [layout.reg.BADGE, layout.reg.X0])
        (by simp [layout.reg.MSG_INFO, layout.reg.X1, layout.reg.BADGE, layout.reg.X0])
    have h12 : Endp.regA t layout.reg.MSG_INFO ≠ Endp.regA t layout.reg.X2 :=
      hreg_ne _ _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) (by simp [layout.reg.X2])
        (by simp [layout.reg.MSG_INFO, layout.reg.X1, layout.reg.X2])
    have h20 : Endp.regA t layout.reg.X2 ≠ Endp.regA t layout.reg.BADGE :=
      hreg_ne _ _ (by simp [layout.reg.X2]) (by simp [layout.reg.BADGE, layout.reg.X0])
        (by simp [layout.reg.X2, layout.reg.BADGE, layout.reg.X0])
    refine ⟨?_, ?_, ?_, fun r hr hne0 hne2 hne1 => ?_⟩
    · rw [mem_wr_neA h1a h0a h10, mem_wr_neA h2a h0a h20, L.mem_wr_same h0a]
    · rw [mem_wr_neA h1a h2a h12, L.mem_wr_same h2a]
    · rw [L.mem_wr_same h1a, hwmi]
      have h0 : ((0#u64 : U64).bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits) = 0 := by simp
      rw [h0]; rfl
    · have hra := hal_r r hr
      rw [mem_wr_neA h1a hra (hreg_ne _ _ (by simp [layout.reg.MSG_INFO, layout.reg.X1]) hr hne1.symm),
          mem_wr_neA h2a hra (hreg_ne _ _ (by simp [layout.reg.X2]) hr hne2.symm),
          mem_wr_neA h0a hra (hreg_ne _ _ (by simp [layout.reg.BADGE, layout.reg.X0]) hr hne0.symm)]

private theorem replyCtxA_regsA (x1 : Fl4SpecA64.Tcb) (v : Fl4SpecA64.Word) :
    (replyCtxA x1 v).userRegs .x0 = 0 ∧
    (replyCtxA x1 v).userRegs .x1 = Fl4SpecA64.messageInfoToData ⟨Fl4SpecA64.natToLen 1, 0, 0, 0⟩ ∧
    (replyCtxA x1 v).userRegs .x2 = v ∧
    ∀ r : Fl4SpecA64.Register, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 →
      (replyCtxA x1 v).userRegs r = x1.tcbArch.tcbContext.userRegs r := by
  have hmin1 : min 1 msgMaxLength = 1 := by unfold msgMaxLength; decide
  have hmin2 : min msg_registers.length 1 = 1 := by unfold msg_registers; decide
  have hlen1 : (match x1.tcbIpcframe with
    | .archObjectCap (.frameCap _ R _ false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
      then natToLen (min [v].length msgMaxLength)
      else natToLen (min msg_registers.length [v].length)
    | _ => natToLen (min msg_registers.length [v].length)) = natToLen 1 := by
    simp only [List.length_singleton, hmin1, hmin2]
    cases x1.tcbIpcframe with
    | archObjectCap ac =>
      cases ac with
      | frameCap p R sz dev mp =>
        cases dev with
        | true => rfl
        | false => by_cases h : vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true <;> simp [h]
      | _ => rfl
    | _ => rfl
  refine ⟨?_, ?_, ?_, fun r h0 h1 h2 => ?_⟩
  · unfold replyCtxA
    simp only [msg_info_register, badge_register, msg_registers, List.length_singleton, List.take,
      Function.update, show (Fl4SpecA64.Register.x0 ≠ .x1) from by decide,
      show (Fl4SpecA64.Register.x0 ≠ .x2) from by decide, List.mem_singleton, ↓reduceDIte, ↓reduceIte]
    rfl
  · unfold replyCtxA
    simp only [msg_info_register, msgInfoRegister, Function.update, ↓reduceDIte, List.length_singleton, hmin1, hmin2]
    cases x1.tcbIpcframe with
    | archObjectCap ac => cases ac with
      | frameCap p R sz dev mp => cases dev with
        | true => rfl
        | false => simp only [ite_self]
      | _ => rfl
    | _ => rfl
  · unfold replyCtxA
    simp only [msg_info_register, msgInfoRegister, badge_register, badgeRegister, msg_registers, msgRegisters,
      List.length_singleton, List.take, Function.update, show (Fl4SpecA64.Register.x2 ≠ .x1) from by decide,
      List.mem_singleton, ↓reduceDIte, ↓reduceIte, theIndex, the]
    rfl
  · unfold replyCtxA msg_info_register msgInfoRegister badge_register badgeRegister msg_registers msgRegisters
    dsimp only
    rw [Function.update_of_ne h1, if_neg (by intro hm; simp [Fl4SpecA64.Register.x2ToX5, List.take] at hm; exact h2 hm), Function.update_of_ne h0]

private theorem regIdxA_ne_x0 {r : Fl4SpecA64.Register} (h : r ≠ .x0) : regIdxA r ≠ layout.reg.BADGE := by
  unfold layout.reg.BADGE layout.reg.X0; cases r <;> first | exact absurd rfl h | (unfold regIdxA; decide)

private theorem regIdxA_ne_x1 {r : Fl4SpecA64.Register} (h : r ≠ .x1) : regIdxA r ≠ layout.reg.MSG_INFO := by
  unfold layout.reg.MSG_INFO layout.reg.X1; cases r <;> first | exact absurd rfl h | (unfold regIdxA; decide)

private theorem regIdxA_ne_x2 {r : Fl4SpecA64.Register} (h : r ≠ .x2) : regIdxA r ≠ layout.reg.X2 := by
  unfold layout.reg.X2; cases r <;> first | exact absurd rfl h | (unfold regIdxA; decide)

private theorem JStage3A.of_reply1A {ar : machine.Arch A} {nA : U64}
    {s1 s' : S} {a1 : A} {Ac' : Set U64} {σ1 : State Unit} {x1 : Fl4SpecA64.Tcb}
    (J1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a1 σ1 m)
    (hk1 : σ1.kheap σ1.curThread = some (.tcb x1))
    (hcur : (L.mem s1 (inqA (L.curW s1)) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.mem s1 (scA (L.curW s1)) ≠ 0#u64 ∧ L.mem s1 (scA (L.curW s1)) ∈ Ac)
    (hrun1 : Runnable (L.mem s1 (stA (L.curW s1))))
    (hnvm1 : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM)
    (call : Bool) (v : U64)
    (hrep : vspace.reply1 st s1 (L.curW s1) call v = ok s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (bxi' : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (us' : UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7' : ∀ σ3, J7A st (J7R2A st ar nA) Z H OS s' σ3 m) :
    ∃ σ3, ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ1.curThread (0, [v.bv]))
        Fl4SpecA64.setThreadState (Z := Unit) σ1.curThread .running) σ1).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s' a1 σ3 m := by
  set t := L.curW s1
  have htZ : t ∈ Z.T := J1.sr.curT
  have hta : TcbAddr t := J1.sr.core.tcbs t htZ
  have hct : σ1.curThread = specPtr t := J1.j.1.sch.curThread
  have hx1 : σ1.kheap (specPtr t) = some (.tcb x1) := hct ▸ hk1
  have hscC : L.mem s1 (scA t) ∈ Z.C := J1.j.1.rest.scMem t htZ hcur.2.1
  obtain ⟨ysc, nsc, hysc, -⟩ := J1.j.1.sch.sc _ hscC
  obtain ⟨ysc', _, hysc', hrm_eq⟩ := J1.j.1.rest.refillMax _ hscC
  rw [hysc] at hysc'; cases hysc'
  have hrm_nz : L.rmax s1 (L.mem s1 (scA t)) ≠ 0#u64 :=
    (J1.sys.ent.bxi.2.2.2.2.act _ (J1.scs ▸ hscC)).1 hcur.2.2
  have hpos_rm : 0 < ysc.scRefillMax := by
    rw [hrm_eq]
    have e2 : L.rmax s1 (L.mem s1 (scA t)) = L.mem s1 (wa (L.mem s1 (scA t)) 72#u64) := by
      unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e2] at hrm_nz
    exact Nat.pos_of_ne_zero (fun e => hrm_nz (UScalar.eq_of_val_eq (by simpa using e)))
  have hsc_some : x1.tcbSchedContext = some (scRenA m (L.mem s1 (scA t))) := by
    obtain ⟨x0, hk0, -, hsc0⟩ := J1.j.1.sch.tcb t htZ
    rw [hx1] at hk0; cases hk0
    rw [hsc0, optScA, if_neg hcur.2.1]
  have hrq1 : σ1.curThread ∉ σ1.releaseQueue := hct ▸ J1.sr.relCur.1 hcur.1
  set uc' := if call then replyCtxA x1 v.bv else x1.tcbArch.tcbContext
  set x3 : Fl4SpecA64.Tcb := { x1 with tcbArch := { x1.tcbArch with tcbContext := uc' }, tcbState := .running }
  set σ3 := setObjA σ1 σ1.curThread (.tcb x3)
  have hspec : ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ1.curThread (0, [v.bv]))
      Fl4SpecA64.setThreadState (Z := Unit) σ1.curThread .running) σ1).1 := by
    have hsp := replyRun_oneA hk1 call v.bv fun uc'' _ _ => by
      refine schedulable_ofA (x := { x1 with tcbArch := { x1.tcbArch with tcbContext := uc'' }, tcbState := .running })
        (n := nsc) (by simp [setObjA]) rfl hsc_some ?_ hpos_rm hrq1
      have hne : scRenA m (L.mem s1 (scA t)) ≠ σ1.curThread := fun e => by rw [e, hk1] at hysc; cases hysc
      simpa [setObjA, Function.update_of_ne hne] using hysc
    have hσ3_eq : stUpdA (ctxUpdA σ1 σ1.curThread x1 uc') σ1.curThread
        { x1 with tcbArch := { x1.tcbArch with tcbContext := uc' } } .running = σ3 := by
      unfold σ3 stUpdA ctxUpdA setObjA; simp [x3, Function.update_idem]
    rw [hsp, hσ3_eq]; exact Set.mem_singleton _
  unfold vspace.reply1 at hrep
  obtain ⟨s2, hs2, hw2, hcallT, hcallF⟩ := spec_ex_fd (reply1_regs_eqA (st := st) (s1 := s1) (t := t) (v := v) hta call)
  rw [hs2, bind_ok] at hrep
  have hF0 : ∀ b, (∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) → TcbF0WA Z.T b := by
    rintro b ⟨K, hK1, hK2, rfl⟩
    have hv := Notif.tfield_val hta (by omega : K.val < 4096)
    refine ⟨t, htZ, by omega, by omega, fun k hk => ?_⟩
    rw [hv]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hst_al : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have hmΩ := J1.sys.ent.bxi.2.2.2.2.sub _ (J1.sys.ent.bxi.2.2.2.2.all _ (J1.scs ▸ hscC)).2.1
  have hma : Aligned (maxA (L.mem s1 (scA t))) := (J1.sq.omega _ hmΩ).1
  have hmx : stA t ≠ maxA (L.mem s1 (scA t)) := fun e => by
    have hdis := (J1.sq.omega _ hmΩ).2.1 _ (J1.tcbs ▸ htZ)
    rw [← e, stA_eq, Notif.tfield_val hta (by decide)] at hdis; simp at hdis
  have hsc2_eq : L.mem s2 (scA t) = L.mem s1 (scA t) := by
    refine hw2.mem_eq (by rw [scA]; exact field_aligned hta (by decide) (by decide)) ?_
    rintro ⟨K, _, hK2, he⟩; have hv := congrArg UScalar.val he
    rw [scA, Notif.tfield_val hta (by decide), Notif.tfield_val hta (by omega)] at hv; simp at hv; omega
  have hiq2_eq : L.mem s2 (inqA t) = L.mem s1 (inqA t) := by
    refine hw2.mem_eq (by rw [inqA]; exact field_aligned hta (by decide) (by decide)) ?_
    rintro ⟨K, _, hK2, he⟩; have hv := congrArg UScalar.val he
    rw [inqA, Notif.tfield_val hta (by decide), Notif.tfield_val hta (by omega)] at hv; simp at hv; omega
  have hrm2_eq : L.rmax s2 (L.mem s1 (scA t)) = L.rmax s1 (L.mem s1 (scA t)) := by
    refine hw2.mem_eq hma ?_
    rintro ⟨K, _, hK2, he⟩
    have hdis := (J1.sq.omega _ hmΩ).2.1 _ (J1.tcbs ▸ htZ)
    rw [he, Notif.tfield_val hta (by omega)] at hdis; omega
  have hst_wr := set_thread_state_run_wrA (st := st) (s := s2) hta
    (by rw [hsc2_eq]; exact hcur.2.1)
    (by rw [hsc2_eq, hrm2_eq]; exact hrm_nz)
    (by rw [hiq2_eq]; exact hcur.1)
    (by rw [hsc2_eq]; exact hma)
    (by rw [hsc2_eq]; exact hmx)
  rw [hst_wr] at hrep
  have hs3_eq : L.wr s2 (stA t) sched.TS_RUNNING = s' := okinj hrep
  subst hs3_eq
  set s3 := L.wr s2 (stA t) sched.TS_RUNNING
  have wAll : WritesIn st s1 s3 (SchedStepNWA (st := st) N E Rp Z m σ1 s1) :=
    (hw2.trans (writesIn_wr hst_al)).mono fun b hb =>
      hb.elim (fun h => TcbF0WA.stepN J1.sr.core.tcbs (hF0 b h))
        (fun h => h ▸ Or.inl (Or.inr (stA_tcbStepWA J1.sr.core.tcbs htZ)))
  have wBand : WritesIn st s1 s3 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val ≤ 3328 ∧ b = wa t K) :=
    (hw2.trans (writesIn_wr hst_al)).mono fun b hb =>
      hb.elim (fun ⟨K, h1, h2, e⟩ => ⟨K, h1, by omega, e⟩)
        (fun e => ⟨3328#u64, by decide, by decide, e.trans (stA_eq t)⟩)
  have hmem_tcb : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ t ∨ K.val < 256 ∨ 3328 < K.val) → L.mem s3 (wa u K) = L.mem s1 (wa u K) := by
    intro u hu K hK4 hK8 hdisj
    refine wBand.mem_eq (field_aligned (J1.sr.core.tcbs u hu) hK4 hK8) ?_
    rintro ⟨K', hK'1, hK'2, he⟩
    have h1 := J1.sr.core.tcbs u hu
    have hv := congrArg UScalar.val he
    rw [Notif.tfield_val h1 hK4, Notif.tfield_val hta (by omega)] at hv
    rcases hdisj with hne | hlo | hhi
    · have := h1.align; have := hta.align
      exact hne (UScalar.eq_of_val_eq (by omega))
    · have := h1.align; have := hta.align; omega
    · have := h1.align; have := hta.align; omega
  have hmem_nonTcb : ∀ b, Aligned b → (∀ K : U64, 256 ≤ K.val → K.val ≤ 3328 → b ≠ wa t K) →
      L.mem s3 b = L.mem s1 b := fun b hb hne =>
    wBand.mem_eq hb fun ⟨K, h1, h2, e⟩ => hne K h1 h2 e
  have hks3 : L.ksb s3 = L.ksb s1 := wAll.1
  have hcpu3 : L.cpu s3 = L.cpu s1 := wAll.2.1
  have hne_ct_other : ∀ p, p ≠ σ1.curThread → σ3.kheap p = σ1.kheap p := fun p hp => by
    unfold σ3 setObjA; simp [Function.update, hp]
  have hkh_ct : σ3.kheap σ1.curThread = some (.tcb x3) := by
    unfold σ3 setObjA; simp [Function.update]
  have hHS : SpecSchedA σ1 σ3 :=
    { kh := fun p => by
        by_cases e : p = σ1.curThread
        · right; left; subst e; exact ⟨x1, x3, hk1, hkh_ct, ⟨rfl, rfl, rfl⟩⟩
        · left; exact hne_ct_other p e
      irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }
  have hSSz : SSzA σ1 σ3 := fun p y k h => by
    by_cases e : p = σ1.curThread
    · subst e; rw [hkh_ct] at h; cases h
    · rw [hne_ct_other p e] at h; exact ⟨y, h⟩
  have hQk : QKeepA σ1 σ3 :=
    { prio := fun p x hx => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at hx; cases hx; exact ⟨x1, hk1, rfl⟩
        · rw [hne_ct_other p e] at hx; exact ⟨x, hx, rfl⟩
      ep := fun p ep h => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at h; cases h
        · rw [hne_ct_other p e] at h; exact ⟨ep, h, List.Sublist.refl _⟩
      ntfn := fun p nt h => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at h; cases h
        · rw [hne_ct_other p e] at h; exact ⟨nt, h, List.Sublist.refl _⟩
      sc := fun p y k h => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at h; cases h
        · rw [hne_ct_other p e] at h; exact ⟨y, k, h, fun hne => ⟨hne, id⟩⟩
      rt := fun p r h => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at h; cases h
        · rw [hne_ct_other p e] at h; exact ⟨r, h, id⟩ }
  have hK : IpcKeepA σ1 σ3 :=
    { tcb := fun p x hx => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hk1] at hx; cases hx; exact ⟨x3, hkh_ct, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨x, by rw [hne_ct_other p e]; exact hx, rfl, rfl, rfl, rfl, rfl⟩
      scF := fun p y k h => by
        have hne : p ≠ σ1.curThread := fun e => by rw [e, hk1] at h; cases h
        exact ⟨y, k, by rw [hne_ct_other p hne]; exact h, rfl⟩
      scB := fun p y k h => by
        have hne : p ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
        exact ⟨y, k, by rwa [hne_ct_other p hne] at h, rfl⟩ }
  have hsr2 : SchedSRA st Z m κ s2 σ1 := Sched.SchedSRA.f0A J1.sr hw2 hF0
  have hst2 : StEqA Z.T (L.mem s2) σ1 :=
    stEqA_f0A (fun u hu y hy => (J1.ep.at_tcb hu hy).st) J1.sr.core.tcbs hw2 hF0
  have hrun_sp : runnable x1.tcbState = true := (runnable_iffA ((J1.ep.at_tcb htZ hx1).st)).1 hrun1
  have hcode : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
  have hsc_step := sc_set_runnable_stateA hsr2 hst2 htZ hx1 hrun_sp (ts := .running) rfl hcode
  rw [hst_wr, WP.spec_ok] at hsc_step
  obtain ⟨τ, hτ_step, hsr3_τ, -, -, -⟩ := hsc_step
  have hτ_eq : τ = stUpdA σ1 σ1.curThread x1 .running := by
    have hsp := setThreadState_stsActExA hx1 .running
    rw [hsp] at hτ_step
    have hns : schedulable (specPtr t) (updKSc σ1 (specPtr t) (.tcb { x1 with tcbState := .running })) = true := by
      refine schedulable_ofA (x := { x1 with tcbState := .running }) (n := nsc)
        (by simp [updKSc]) rfl hsc_some ?_ hpos_rm (hct ▸ hrq1)
      have hne : scRenA m (L.mem s1 (scA t)) ≠ specPtr t := fun e => by rw [e, hx1] at hysc; cases hysc
      simpa [updKSc, Function.update_of_ne hne] using hysc
    have he := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hτ_step))).2.symm
    rw [stsActA_eq_self (fun h => h.2.2 hns)] at he; simpa [hct, stUpdA, setObjA, updKSc] using he
  subst hτ_eq
  have hsr3 : SchedSRA st Z m κ s3 σ3 := by
    have hτ_kh_eq : ∀ p, p ≠ σ1.curThread → (stUpdA σ1 σ1.curThread x1 .running).kheap p = σ1.kheap p := fun p hp => by
      unfold stUpdA setObjA; simp [Function.update, hp]
    have hτ_kh_ct : (stUpdA σ1 σ1.curThread x1 .running).kheap σ1.curThread = some (.tcb { x1 with tcbState := .running }) := by
      unfold stUpdA setObjA; simp [Function.update]
    have hkc : ∀ c ∈ Z.C, σ3.kheap (scNameA m c) = (stUpdA σ1 σ1.curThread x1 .running).kheap (scNameA m c) := fun c hc => by
      obtain ⟨y, k, hy, -⟩ := J1.j.1.sch.sc c hc
      have hne : scNameA m c ≠ σ1.curThread := fun e => by
        have e' : scRenA m c = σ1.curThread := e
        rw [e'] at hy; rw [hk1] at hy; cases hy
      rw [hne_ct_other _ hne, hτ_kh_eq _ hne]
    have htcb : ∀ u ∈ Z.T, ∀ x, (stUpdA σ1 σ1.curThread x1 .running).kheap (specPtr u) = some (.tcb x) →
        ∃ y, σ3.kheap (specPtr u) = some (.tcb y) ∧
          y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority := by
      intro u hu x hx
      by_cases e : specPtr u = σ1.curThread
      · rw [e] at hx; rw [hτ_kh_ct] at hx; cases hx
        exact ⟨x3, by rw [e]; exact hkh_ct, rfl, rfl, rfl⟩
      · rw [hτ_kh_eq _ e] at hx
        exact ⟨x, by rw [hne_ct_other _ e]; exact hx, rfl, rfl, rfl⟩
    have hfix : SFixA (stUpdA σ1 σ1.curThread x1 .running) σ3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hrt_mem : ∀ u ∈ (stUpdA σ1 σ1.curThread x1 .running).releaseQueue,
        specRtA σ3 u = specRtA (stUpdA σ1 σ1.curThread x1 .running) u := fun u hu => by
      obtain ⟨x, p, y, k, hx, hsc, hp, ha⟩ := hsr3_τ.inv.relSc u hu
      have hne_p : p ≠ σ1.curThread := fun e => by rw [e, hτ_kh_ct] at hp; cases hp
      have hp1 : σ1.kheap p = some (.schedContext y k) := by rwa [hτ_kh_eq _ hne_p] at hp
      have hp3 : σ3.kheap p = some (.schedContext y k) := by rw [hne_ct_other _ hne_p]; exact hp1
      have hne_ref : y.scRefills ≠ [] := hsr3_τ.inv.ne hp ha
      have hτ_rt : specRtA (stUpdA σ1 σ1.curThread x1 .running) u = (refillHd y).rTime := by
        unfold specRtA; rw [readTcbReadyTime_eqA hx hsc hp hne_ref]; rfl
      have h3_rt : specRtA σ3 u = (refillHd y).rTime := by
        by_cases e : u = σ1.curThread
        · subst e; rw [hτ_kh_ct] at hx; cases hx
          unfold specRtA; rw [readTcbReadyTime_eqA hkh_ct hsc hp3 hne_ref]; rfl
        · rw [hτ_kh_eq _ e] at hx
          unfold specRtA; rw [readTcbReadyTime_eqA (by rw [hne_ct_other _ e]; exact hx) hsc hp3 hne_ref]; rfl
      exact h3_rt.trans hτ_rt.symm
    have hscInv3 : ScInvA m σ3 :=
      { refills := fun p y k h ha hp => by
          have hne : p ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
          rw [hne_ct_other _ hne] at h
          exact hsr3_τ.inv.refills p y k (by rw [hτ_kh_eq _ hne]; exact h) ha hp
        rr := fun p y k h ha hp => by
          have hne : p ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
          rw [hne_ct_other _ hne] at h
          exact hsr3_τ.inv.rr p y k (by rw [hτ_kh_eq _ hne]; exact h) ha hp
        ntfnIdle := fun q x h => by
          have hne : q ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
          rw [hne_ct_other _ hne] at h
          exact hsr3_τ.inv.ntfnIdle q x (by rw [hτ_kh_eq _ hne]; exact h)
        ntfnIdleOf := fun q x h => by
          have hne : q ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
          rw [hne_ct_other _ hne] at h
          exact hsr3_τ.inv.ntfnIdleOf q x (by rw [hτ_kh_eq _ hne]; exact h)
        relSc := fun u hu => by
          obtain ⟨x, p, y, k, hx, hsc, hp, ha⟩ := hsr3_τ.inv.relSc u hu
          have hne_p : p ≠ σ1.curThread := fun e => by rw [e, hτ_kh_ct] at hp; cases hp
          rw [hτ_kh_eq _ hne_p] at hp
          by_cases e : u = σ1.curThread
          · subst e; rw [hτ_kh_ct] at hx; cases hx
            exact ⟨x3, p, y, k, hkh_ct, hsc, by rw [hne_ct_other _ hne_p]; exact hp, ha⟩
          · rw [hτ_kh_eq _ e] at hx
            exact ⟨x, p, y, k, by rw [hne_ct_other _ e]; exact hx, hsc, by rw [hne_ct_other _ hne_p]; exact hp, ha⟩
        sorted := by
          have hs := List.pairwise_iff_getElem.1 hsr3_τ.inv.sorted
          refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
          rw [hrt_mem _ (List.getElem_mem hi), hrt_mem _ (List.getElem_mem hj)]
          exact hs i j hi hj hij
        back := fun u x p hx hsc => by
          have h0 : ∃ y k, (stUpdA σ1 σ1.curThread x1 .running).kheap p = some (.schedContext y k) ∧ y.scTcb = some u := by
            by_cases e : u = σ1.curThread
            · subst e; rw [hkh_ct] at hx; cases hx
              exact hsr3_τ.inv.back _ _ p hτ_kh_ct hsc
            · rw [hne_ct_other _ e] at hx
              exact hsr3_τ.inv.back u x p (by rw [hτ_kh_eq _ e]; exact hx) hsc
          obtain ⟨y, k, hp, ht'⟩ := h0
          have hne_p : p ≠ σ1.curThread := fun e => by rw [e, hτ_kh_ct] at hp; cases hp
          rw [hτ_kh_eq _ hne_p] at hp
          exact ⟨y, k, by rw [hne_ct_other _ hne_p]; exact hp, ht'⟩
        tcbScNotIdle := fun u x p hx hsc hni => by
          by_cases e : u = σ1.curThread
          · subst e; rw [hkh_ct] at hx; cases hx
            exact hsr3_τ.inv.tcbScNotIdle _ _ p hτ_kh_ct hsc hni
          · rw [hne_ct_other _ e] at hx
            exact hsr3_τ.inv.tcbScNotIdle u x p (by rw [hτ_kh_eq _ e]; exact hx) hsc hni }
    have hrd3 : RdA σ3 := by
      intro u x hx hc x' scp y k h1 h2 h3 h4 h5
      have hne_p : scp ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h3; cases h3
      rw [hne_ct_other _ hne_p] at h3
      have h3' : (stUpdA σ1 σ1.curThread x1 .running).kheap scp = some (.schedContext y k) := by
        rw [hτ_kh_eq _ hne_p]; exact h3
      by_cases e : u = σ1.curThread
      · subst e; rw [hkh_ct] at hx h1; cases hx; cases h1
        exact hsr3_τ.rd _ { x1 with tcbState := .running } hτ_kh_ct hc
          { x1 with tcbState := .running } scp y k hτ_kh_ct h2 h3' h4 h5
      · rw [hne_ct_other _ e] at hx h1
        exact hsr3_τ.rd u x (by rw [hτ_kh_eq _ e]; exact hx) hc
          x' scp y k (by rw [hτ_kh_eq _ e]; exact h1) h2 h3' h4 h5
    have hrun3 : RunQA σ3 := by
      constructor
      · intro d p u hu
        obtain ⟨y, hy, hr⟩ := hsr3_τ.run.1 d p u hu
        by_cases e : u = σ1.curThread
        · subst e; rw [hτ_kh_ct] at hy; cases hy
          exact ⟨x3, hkh_ct, hr⟩
        · rw [hτ_kh_eq _ e] at hy
          exact ⟨y, by rw [hne_ct_other _ e]; exact hy, hr⟩
      · intro u hu
        obtain ⟨y, hy, hr⟩ := hsr3_τ.run.2 u hu
        by_cases e : u = σ1.curThread
        · subst e; rw [hτ_kh_ct] at hy; cases hy
          exact ⟨x3, hkh_ct, hr⟩
        · rw [hτ_kh_eq _ e] at hy
          exact ⟨y, by rw [hne_ct_other _ e]; exact hy, hr⟩
    exact hsr3_τ.rebuild rfl rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) hkc htcb hfix hsr3_τ.sch.act hsr3_τ.actOn hrd3 hscInv3
      hsr3_τ.core hsr3_τ.rest.rq hsr3_τ.rest.rqDom rfl hrun3
  have hEp3 : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 := by
    have hmem_tcb_ne : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val < 256 ∨ 3328 < K.val) → L.mem s3 (wa u K) = L.mem s1 (wa u K) :=
      fun u hu K h1 h2 h3 => hmem_tcb u hu K h1 h2 (Or.inr h3)
    have hst_ne : ∀ u ∈ Z.T, u ≠ t → L.mem s3 (stA u) = L.mem s1 (stA u) := fun u hu hne => by
      rw [stA_eq]; exact hmem_tcb u hu 3328#u64 (by decide) (by decide) (Or.inl hne)
    refine
      { tcb := fun u hu => by
          obtain ⟨y, hy, htr⟩ := J1.ep.tcb u hu
          by_cases e : u = t
          · subst e
            rw [hx1] at hy; cases hy
            refine ⟨x3, hct ▸ hkh_ct, ?_⟩
            have hregs3 : ∀ r, (L.mem s3 (Endp.regA t (regIdxA r))).bv = x3.tcbArch.tcbContext.userRegs r := by
              intro r
              have hr384 : (regIdxA r).val < 37 := by cases r <;> decide
              have hreg_ne_st : Endp.regA t (regIdxA r) ≠ stA t := by
                intro heq; have hv := congrArg UScalar.val heq
                rw [Endp.regA_val hta hr384, stA_eq, Notif.tfield_val hta (by decide)] at hv
                simp at hv; omega
              have hreg_al : Aligned (Endp.regA t (regIdxA r)) := by
                have := Endp.regA_val hta hr384; have := hta.align; unfold Aligned; omega
              rw [mem_wr_neA hst_al hreg_al hreg_ne_st.symm]
              cases hcall : call with
              | false =>
                rw [hcallF hcall]
                simpa [x3, uc', hcall] using htr.regs r
              | true =>
                obtain ⟨h0, h2, h1, hoth⟩ := hcallT hcall
                obtain ⟨hr0, hr1, hr2, hroth⟩ := replyCtxA_regsA x1 v.bv
                simp only [x3, uc', hcall, ↓reduceIte]
                by_cases r0 : r = .x0
                · subst r0; rw [hr0, show regIdxA .x0 = layout.reg.BADGE from by unfold regIdxA layout.reg.BADGE layout.reg.X0; rfl, h0]; rfl
                · by_cases r1 : r = .x1
                  · subst r1; rw [hr1, show regIdxA .x1 = layout.reg.MSG_INFO from by unfold regIdxA layout.reg.MSG_INFO layout.reg.X1; rfl]; exact h1
                  · by_cases r2 : r = .x2
                    · subst r2; rw [hr2, show regIdxA .x2 = layout.reg.X2 from by unfold regIdxA layout.reg.X2; rfl, h2]
                    · rw [hroth r r0 r1 r2, hoth (regIdxA r) hr384 (regIdxA_ne_x0 r0) (regIdxA_ne_x2 r2) (regIdxA_ne_x1 r1)]
                      exact htr.regs r
            refine
              { st := by rw [L.mem_wr_same hst_al, ts_vals.1]; rfl
                blk := fun _ h => by simp [x3, epBlocked] at h
                send := fun _ _ h => by cases h
                recv := fun _ _ _ h => by cases h
                reply := fun _ h => by cases h
                regs := hregs3
                prio := by
                  have hp : prioA t = wa t 3448#u64 := rfl
                  rw [hp, hmem_tcb_ne t htZ 3448#u64 (by decide) (by decide) (Or.inr (by decide)), ← hp]; exact htr.prio
                fault0 := by
                  have hf : tFaultA t = wa t 3376#u64 := rfl
                  rw [hf, hmem_tcb_ne t htZ 3376#u64 (by decide) (by decide) (Or.inr (by decide)), ← hf]; exact htr.fault0
                faultT := by
                  have hf : tFaultA t = wa t 3376#u64 := rfl
                  rw [hf, hmem_tcb_ne t htZ 3376#u64 (by decide) (by decide) (Or.inr (by decide)), ← hf]; exact htr.faultT
                bound := by
                  have hb : tBoundA t = wa t 3368#u64 := rfl
                  rw [hb, hmem_tcb_ne t htZ 3368#u64 (by decide) (by decide) (Or.inr (by decide)), ← hb]; exact htr.bound
                faultR := by
                  unfold FaultRel at *; have hfr := htr.faultR
                  have h0 : L.mem s3 (tFaultA t) = L.mem s1 (tFaultA t) := hmem_tcb_ne t htZ 3376#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h1 : L.mem s3 (tFw0A t) = L.mem s1 (tFw0A t) := hmem_tcb_ne t htZ 3384#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h2 : L.mem s3 (tFw1A t) = L.mem s1 (tFw1A t) := hmem_tcb_ne t htZ 3392#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h3 : L.mem s3 (tFw2A t) = L.mem s1 (tFw2A t) := hmem_tcb_ne t htZ 3400#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h4 : L.mem s3 (tLfA t) = L.mem s1 (tLfA t) := hmem_tcb_ne t htZ 3408#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h5 : L.mem s3 (tLf0A t) = L.mem s1 (tLf0A t) := hmem_tcb_ne t htZ 3416#u64 (by decide) (by decide) (Or.inr (by decide))
                  have h6 : L.mem s3 (tLf1A t) = L.mem s1 (tLf1A t) := hmem_tcb_ne t htZ 3424#u64 (by decide) (by decide) (Or.inr (by decide))
                  rw [h0, h1, h2, h3, h4, h5, h6]; exact hfr }
          · have hne_p : specPtr u ≠ σ1.curThread := fun h => e (specPtr_inj (h.trans hct))
            have hmu : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s3 (wa u K) = L.mem s1 (wa u K) :=
              fun K h1 h2 => hmem_tcb u hu K h1 h2 (Or.inl e)
            refine ⟨y, by rw [hne_ct_other _ hne_p]; exact hy, ?_⟩
            refine
              { st := by rw [hst_ne u hu e]; exact htr.st
                blk := fun e0 he0 => by
                  have hb : tBlockA u = wa u 3336#u64 := rfl
                  rw [hb, hmu 3336#u64 (by decide) (by decide), ← hb]; exact htr.blk e0 he0
                send := fun e0 d hd => by
                  have h1 : tBadgeA u = wa u 3344#u64 := rfl
                  have h2 : tFlagsA u = wa u 3352#u64 := rfl
                  rw [h1, h2, hmu 3344#u64 (by decide) (by decide), hmu 3352#u64 (by decide) (by decide), ← h1, ← h2]
                  exact htr.send e0 d hd
                recv := fun e0 r d hd => by
                  have hr' : tReplyA u = wa u 3360#u64 := rfl
                  rw [hr', hmu 3360#u64 (by decide) (by decide), ← hr']; exact htr.recv e0 r d hd
                reply := fun r hr => by
                  have hr' : tReplyA u = wa u 3360#u64 := rfl
                  rw [hr', hmu 3360#u64 (by decide) (by decide), ← hr']; exact htr.reply r hr
                regs := fun r => by
                  have hr384 : (regIdxA r).val < 37 := by cases r <;> decide
                  have hlt : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ : U64).val < 4096 := by
                    change (BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)).toNat < 4096
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                  have hal : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ : U64).val % 8 = 0 := by
                    change (BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)).toNat % 8 = 0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 256 + 8 * (regIdxA r).val) (b := 2 ^ 64) (by omega)]; omega
                  have hre : Endp.regA u (regIdxA r) = wa u ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ := by
                    apply UScalar.eq_of_val_eq
                    have hu_a := J1.sr.core.tcbs u hu
                    rw [Endp.regA_val hu_a hr384, Notif.tfield_val hu_a hlt]
                    change _ = u.val + (BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)).toNat
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hre, hmu _ hlt hal, ← hre]
                  exact htr.regs r
                prio := by
                  have hp : prioA u = wa u 3448#u64 := rfl
                  rw [hp, hmu 3448#u64 (by decide) (by decide), ← hp]; exact htr.prio
                fault0 := by
                  have hf : tFaultA u = wa u 3376#u64 := rfl
                  rw [hf, hmu 3376#u64 (by decide) (by decide), ← hf]; exact htr.fault0
                faultT := by
                  have hf : tFaultA u = wa u 3376#u64 := rfl
                  rw [hf, hmu 3376#u64 (by decide) (by decide), ← hf]; exact htr.faultT
                bound := by
                  have hb : tBoundA u = wa u 3368#u64 := rfl
                  rw [hb, hmu 3368#u64 (by decide) (by decide), ← hb]; exact htr.bound
                faultR := by
                  unfold FaultRel at *; have hfr := htr.faultR
                  have h0 : L.mem s3 (tFaultA u) = L.mem s1 (tFaultA u) := hmu 3376#u64 (by decide) (by decide)
                  have h1 : L.mem s3 (tFw0A u) = L.mem s1 (tFw0A u) := hmu 3384#u64 (by decide) (by decide)
                  have h2 : L.mem s3 (tFw1A u) = L.mem s1 (tFw1A u) := hmu 3392#u64 (by decide) (by decide)
                  have h3 : L.mem s3 (tFw2A u) = L.mem s1 (tFw2A u) := hmu 3400#u64 (by decide) (by decide)
                  have h4 : L.mem s3 (tLfA u) = L.mem s1 (tLfA u) := hmu 3408#u64 (by decide) (by decide)
                  have h5 : L.mem s3 (tLf0A u) = L.mem s1 (tLf0A u) := hmu 3416#u64 (by decide) (by decide)
                  have h6 : L.mem s3 (tLf1A u) = L.mem s1 (tLf1A u) := hmu 3424#u64 (by decide) (by decide)
                  rw [h0, h1, h2, h3, h4, h5, h6]; exact hfr }
        ep := fun e he => by
          obtain ⟨ep, hep, hrel⟩ := J1.ep.ep e he
          have hne_p : specPtr e ≠ σ1.curThread := fun h => by rw [h, hk1] at hep; cases hep
          have he3 := J1.iplaced.e.ep e he
          have hdis := J1.iplaced.e.et e he t htZ
          have hword : ∀ o : U64, o.val < 16 → o.val % 8 = 0 → L.mem s3 (wa e o) = L.mem s1 (wa e o) := fun o ho1 ho8 =>
            hmem_nonTcb _ (wa_al (by unfold Aligned; omega) ho8)
              fun K hK1 hK2 heq => by
                have hv := congrArg UScalar.val heq
                rw [wa_valm, Nat.mod_eq_of_lt (by have := he3.2.2; omega), Notif.tfield_val hta (by omega)] at hv; omega
          have hst_e : stOf (L.mem s3) e = stOf (L.mem s1) e := by
            unfold stOf
            have h8 : epTSA e = wa e 8#u64 := by unfold epTSA layout.ep.TAIL_STATE; rfl
            rw [h8, hword 8#u64 (by decide) (by decide)]
          have hq_e : qOf (L.mem s3) e = qOf (L.mem s1) e := by
            unfold qOf
            have h0 : epHeadA e = wa e 0#u64 := by unfold epHeadA layout.ep.HEAD; rfl
            have h8 : epTSA e = wa e 8#u64 := by unfold epTSA layout.ep.TAIL_STATE; rfl
            rw [h0, h8, hword 0#u64 (by decide) (by decide), hword 8#u64 (by decide) (by decide)]
          have hqr : ∀ xs, QueueRel (L.mem s1) Z.T .Ep (qOf (L.mem s1) e) xs →
              QueueRel (L.mem s3) Z.T .Ep (qOf (L.mem s3) e) xs := fun xs hq => by
            rw [hq_e]
            exact ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
              ⟨hmem_tcb_ne y (hq.mem y hy) 3504#u64 (by decide) (by decide) (Or.inr (by decide)),
               hmem_tcb_ne y (hq.mem y hy) 3496#u64 (by decide) (by decide) (Or.inr (by decide))⟩⟩
          refine ⟨ep, by rw [hne_ct_other _ hne_p]; exact hep, ?_⟩
          cases ep with
          | idleEP => exact ⟨by rw [hst_e]; exact hrel.1, hqr [] hrel.2⟩
          | sendEP q =>
            obtain ⟨h1, xs, hne, hmap, hqr1, hqo⟩ := hrel
            refine ⟨by rw [hst_e]; exact h1, xs, hne, hmap, hqr xs hqr1, fun u hu => ?_⟩
            have hqu := hqo u hu
            have hne_ut : u ≠ t := fun h => by
              subst h; have hqs := hqu.1
              rcases hrun1 with hst_r | hst_r | hst_r <;> rw [hst_r] at hqs <;>
                simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hqs
            have huT : u ∈ Z.T := hqr1.mem u hu
            exact ⟨by rw [hst_ne u huT hne_ut]; exact hqu.1,
              by unfold tBlockA; rw [hmem_tcb_ne u huT 3336#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hqu.2⟩
          | recvEP q =>
            obtain ⟨h1, xs, hne, hmap, hqr1, hqo⟩ := hrel
            refine ⟨by rw [hst_e]; exact h1, xs, hne, hmap, hqr xs hqr1, fun u hu => ?_⟩
            have hqu := hqo u hu
            have hne_ut : u ≠ t := fun h => by
              subst h; have hqs := hqu.1
              rcases hrun1 with hst_r | hst_r | hst_r <;> rw [hst_r] at hqs <;>
                simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hqs
            have huT : u ∈ Z.T := hqr1.mem u hu
            exact ⟨by rw [hst_ne u huT hne_ut]; exact hqu.1,
              by unfold tBlockA; rw [hmem_tcb_ne u huT 3336#u64 (by decide) (by decide) (Or.inr (by decide))]; exact hqu.2⟩
        reply := fun r hr => by
          obtain ⟨rp, hrp, hrel⟩ := J1.ep.reply r hr
          have hne_p : specPtr r ≠ σ1.curThread := fun h => by rw [h, hk1] at hrp; cases hrp
          have hr3 := J1.iplaced.e.rep r hr
          have hdis := J1.iplaced.e.rt r hr t htZ
          have h0 : L.mem s3 (Endp.rTcbA r) = L.mem s1 (Endp.rTcbA r) := by
            have hrt_val : (Endp.rTcbA r).val = r.val := by
              unfold Endp.rTcbA layout.reply.TCB; rw [wa_valP]; simp [UScalar.hBounds]
            refine hmem_nonTcb _ (by have := hr3.1; unfold Aligned; rw [hrt_val]; omega) fun K hK1 hK2 heq => by
              have hv := congrArg UScalar.val heq
              rw [hrt_val, Notif.tfield_val hta (by omega)] at hv; omega
          exact ⟨rp, by rw [hne_ct_other _ hne_p]; exact hrp, by rw [h0]; exact hrel⟩
        buf := fun bp hbp k hk' => by
          have hb := J1.ep.buf bp hbp k hk'
          have hbal := J1.iplaced.e.balign _ ⟨bp, hbp, k, hk', rfl⟩
          have hboff := J1.iplaced.e.bt _ ⟨bp, hbp, k, hk', rfl⟩ t htZ
          rw [hmem_nonTcb _ hbal fun K hK1 hK2 heq => by
            rw [heq, Notif.tfield_val hta (by omega)] at hboff; omega]
          exact hb }
  have hNtfn3 : Notif.NtfnStateRel N Z.T (L.mem s3) σ3 := by
    refine
      { tcb := fun u hu => by
          obtain ⟨y, hy, htr⟩ := J1.ntfn.tcb u hu
          by_cases e : u = t
          · subst e; rw [hx1] at hy; cases hy
            refine ⟨x3, hct ▸ hkh_ct, ?_⟩
            have htrE := (hEp3.at_tcb htZ (hct ▸ hkh_ct))
            exact
              { st := by rw [L.mem_wr_same hst_al, ts_vals.1]; rfl
                blk := fun _ h => by cases h
                badge := by
                  have hbr : Notif.badgeRegA t = Endp.regA t (regIdxA .x0) := by
                    unfold Notif.badgeRegA Endp.regA regIdxA layout.reg.BADGE layout.reg.X0; rfl
                  rw [hbr]; exact htrE.regs .x0
                prio := by
                  have hp : prioA t = wa t 3448#u64 := rfl
                  rw [hp, hmem_tcb t htZ 3448#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide))), ← hp]; exact htr.prio }
          · have hne_p : specPtr u ≠ σ1.curThread := fun h => e (specPtr_inj (h.trans hct))
            have hmu : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s3 (wa u K) = L.mem s1 (wa u K) :=
              fun K h1 h2 => hmem_tcb u hu K h1 h2 (Or.inl e)
            refine ⟨y, by rw [hne_ct_other _ hne_p]; exact hy, ?_⟩
            exact
              { st := by rw [stA_eq, hmu 3328#u64 (by decide) (by decide), ← stA_eq]; exact htr.st
                blk := fun n hn => by
                  have hb : tBlockA u = wa u 3336#u64 := rfl
                  rw [hb, hmu 3336#u64 (by decide) (by decide), ← hb]; exact htr.blk n hn
                badge := by
                  have hbr : Notif.badgeRegA u = wa u 256#u64 := by
                    apply UScalar.eq_of_val_eq
                    have hu_a := J1.sr.core.tcbs u hu
                    have h0 : Notif.badgeRegA u = Endp.regA u layout.reg.BADGE := rfl
                    rw [h0, Endp.regA_val hu_a (by simp [layout.reg.BADGE, layout.reg.X0]), Notif.tfield_val hu_a (by decide)]
                    simp [layout.reg.BADGE, layout.reg.X0]
                  rw [hbr, hmu 256#u64 (by decide) (by decide), ← hbr]; exact htr.badge
                prio := by
                  have hp : prioA u = wa u 3448#u64 := rfl
                  rw [hp, hmu 3448#u64 (by decide) (by decide), ← hp]; exact htr.prio }
        ntfn := fun nf hnf => by
          obtain ⟨nv, hnv, hrel⟩ := J1.ntfn.ntfn nf hnf
          have hne_p : specPtr nf ≠ σ1.curThread := fun h => by rw [h, hk1] at hnv; cases hnv
          have hnf3 := J1.iplaced.n.ntfn nf hnf
          have hdis := J1.iplaced.n.disj nf hnf t htZ
          have hword : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s3 (wa nf o) = L.mem s1 (wa nf o) := fun o ho1 ho8 =>
            hmem_nonTcb _ (Notif.nfield_aligned hnf3 ho1 ho8)
              fun K hK1 hK2 heq => by
                have hv := congrArg UScalar.val heq
                rw [Notif.nfield_val hnf3 ho1, Notif.tfield_val hta (by omega)] at hv; omega
          have hst_n : stOf (L.mem s3) nf = stOf (L.mem s1) nf := by
            unfold stOf
            have h8 : epTSA nf = wa nf 8#u64 := by unfold epTSA layout.ep.TAIL_STATE; rfl
            rw [h8, hword 8#u64 (by decide) (by decide)]
          have hq_n : qOf (L.mem s3) nf = qOf (L.mem s1) nf := by
            unfold qOf
            have h0 : epHeadA nf = wa nf 0#u64 := by unfold epHeadA layout.ep.HEAD; rfl
            have h8 : epTSA nf = wa nf 8#u64 := by unfold epTSA layout.ep.TAIL_STATE; rfl
            rw [h0, h8, hword 0#u64 (by decide) (by decide), hword 8#u64 (by decide) (by decide)]
          have hqr : ∀ xs, QueueRel (L.mem s1) Z.T .Ep (qOf (L.mem s1) nf) xs →
              QueueRel (L.mem s3) Z.T .Ep (qOf (L.mem s3) nf) xs := fun xs hq => by
            rw [hq_n]
            exact ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
              ⟨hmem_tcb y (hq.mem y hy) 3504#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide))),
               hmem_tcb y (hq.mem y hy) 3496#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))⟩⟩
          have hnb : L.mem s3 (Notif.nBoundA nf) = L.mem s1 (Notif.nBoundA nf) := by
            have hb : Notif.nBoundA nf = wa nf 24#u64 := by unfold Notif.nBoundA layout.ntfn.BOUND_TCB; rfl
            rw [hb, hword 24#u64 (by decide) (by decide)]
          have hns : L.mem s3 (Notif.nScA nf) = L.mem s1 (Notif.nScA nf) := by
            have hs : Notif.nScA nf = wa nf 32#u64 := by unfold Notif.nScA layout.ntfn.SC; rfl
            rw [hs, hword 32#u64 (by decide) (by decide)]
          refine ⟨nv, by rw [hne_ct_other _ hne_p]; exact hnv, ?_⟩
          refine
            { obj := by
                have hobj := hrel.obj
                cases ho : nv.ntfnObj with
                | idleNtfn => rw [ho] at hobj; exact ⟨by rw [hst_n]; exact hobj.1, hqr [] hobj.2⟩
                | activeNtfn b =>
                  rw [ho] at hobj
                  refine ⟨by rw [hst_n]; exact hobj.1, hqr [] hobj.2.1, ?_⟩
                  have hb : Notif.nBadgeA nf = wa nf 16#u64 := by unfold Notif.nBadgeA layout.ntfn.BADGE; rfl
                  rw [hb, hword 16#u64 (by decide) (by decide), ← hb]; exact hobj.2.2
                | waitingNtfn q =>
                  rw [ho] at hobj
                  obtain ⟨h1, xs, hne, hmap, hqr1, hqo⟩ := hobj
                  refine ⟨by rw [hst_n]; exact h1, xs, hne, hmap, hqr xs hqr1, fun u hu => ?_⟩
                  have hqu := hqo u hu
                  have hne_ut : u ≠ t := fun h => by
                    subst h; have hqs := hqu.1
                    rcases hrun1 with hst_r | hst_r | hst_r <;> rw [hst_r] at hqs <;>
                      simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at hqs
                  have huT : u ∈ Z.T := hqr1.mem u hu
                  exact ⟨by rw [stA_eq, hmem_tcb u huT 3328#u64 (by decide) (by decide) (Or.inl hne_ut), ← stA_eq]; exact hqu.1,
                    by have hb : tBlockA u = wa u 3336#u64 := rfl
                       rw [hb, hmem_tcb u huT 3336#u64 (by decide) (by decide) (Or.inl hne_ut), ← hb]; exact hqu.2⟩
              bound := by rw [hnb]; exact hrel.bound
              bound_mem := by rw [hnb]; exact hrel.bound_mem
              sc := by rw [hns]; exact hrel.sc } }
  have hRep3 : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack :=
    J1.reply.frame
      (fun r hr => by
        have hr3 := J1.iplaced.e.rep r hr; have hdis := J1.iplaced.e.rt r hr t htZ
        have hword : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem s3 (wa r o) = L.mem s1 (wa r o) := fun o ho =>
          hmem_nonTcb _ (wa_al (by unfold Aligned; omega) (by rcases ho with h | h <;> omega))
            fun K hK1 hK2 heq => by
              have hv := congrArg UScalar.val heq
              rw [wa_valm, Nat.mod_eq_of_lt (by have := hr3.2.2; rcases ho with h | h <;> omega), Notif.tfield_val hta (by omega)] at hv
              rcases ho with h | h <;> omega
        exact ⟨hword _ (Or.inr (by simp [layout.reply.NEXT])), hword _ (Or.inl (by simp [layout.reply.PREV]))⟩)
      (fun c _ y k h => by
        have hne : scNameA m c ≠ σ1.curThread := fun e => by rw [e, hk1] at h; cases h
        exact ⟨y, k, by rw [hne_ct_other _ hne]; exact h, rfl⟩)
      (fun r _ x' h => by
        have hne : specPtr r ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at h; cases h
        exact ⟨x', by rwa [hne_ct_other _ hne] at h, rfl⟩)
  have hct_ne_idle : ∀ c < n, m.idleThreadOf c ≠ σ1.curThread := fun c hc e => by
    obtain ⟨xi, hki, hst⟩ := J1.sidle.f3 c hc
    rw [e, hk1] at hki; cases hki; rw [hst] at hrun_sp; cases hrun_sp
  have hct_ne_idleT : σ1.idleThread ≠ σ1.curThread := fun e => by
    obtain ⟨xi, hki, hst⟩ := J1.sinv.idleTcb
    rw [e, hk1] at hki; cases hki; rw [hst] at hrun_sp; cases hrun_sp
  have hcapOf_eq : ∀ b, Fl4SpecA64.capOf (.tcb x3) b = Fl4SpecA64.capOf (.tcb x1) b := fun _ => rfl
  have hSinv3 : SInvXA σ3 m n :=
    { mc := J1.sinv.mc
      view := J1.sinv.view
      curTcb := ⟨x3, hkh_ct⟩
      idleTcb := by
        obtain ⟨xi, hki, hst⟩ := J1.sinv.idleTcb
        exact ⟨xi, by change σ3.kheap σ1.idleThread = _; rw [hne_ct_other _ hct_ne_idleT]; exact hki, hst⟩
      onlyIdle := fun p x hkx hst => by
        by_cases e : p = σ1.curThread
        · subst e; rw [hkh_ct] at hkx; cases hkx; cases hst
        · rw [hne_ct_other _ e] at hkx; exact J1.sinv.onlyIdle p x hkx hst
      idleSc := by
        obtain ⟨xi, y, k, hki, hsc, hky, hst⟩ := J1.sinv.idleSc
        have hne_sc : Fl4SpecA64.idleScPtr ≠ σ1.curThread := fun e => by rw [e, hk1] at hky; cases hky
        exact ⟨xi, y, k, by change σ3.kheap σ1.idleThread = _; rw [hne_ct_other _ hct_ne_idleT]; exact hki, hsc,
          by change σ3.kheap Fl4SpecA64.idleScPtr = _; rw [hne_ct_other _ hne_sc]; exact hky, hst⟩
      curSc := by
        obtain ⟨y, k, hky⟩ := J1.sinv.curSc
        have hne_sc : σ1.curSc ≠ σ1.curThread := fun e => by rw [e, hk1] at hky; cases hky
        exact ⟨y, k, by change σ3.kheap σ1.curSc = _; rw [hne_ct_other _ hne_sc]; exact hky⟩
      ctQ := J1.sinv.ctQ
      idleQ := J1.sinv.idleQ
      rq := fun d p u hu => by
        obtain ⟨x, hx, hr⟩ := J1.sinv.rq d p u hu
        by_cases e : u = σ1.curThread
        · subst e; exact ⟨x3, hkh_ct, rfl⟩
        · exact ⟨x, by rw [hne_ct_other _ e]; exact hx, hr⟩
      rls := fun u hu => by
        obtain ⟨x, hx⟩ := J1.sinv.rls u hu
        by_cases e : u = σ1.curThread
        · subst e; exact ⟨x3, hkh_ct⟩
        · exact ⟨x, by rw [hne_ct_other _ e]; exact hx⟩
      rpos := fun p y k hky ha => by
        have hne : p ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at hky; cases hky
        rw [hne_ct_other _ hne] at hky; exact J1.sinv.rpos p y k hky ha
      irqN :=
        { node := by
            have hct_ct : ∀ k q, capTableAt k q σ3 ↔ capTableAt k q σ1 := fun k q => by
              unfold capTableAt
              by_cases e : q = σ1.curThread
              · subst e; simp [hkh_ct, hk1]
              · simp [hne_ct_other _ e]
            exact ⟨⟨J1.sinv.irqN.node.1.1, fun irq hi => (hct_ct 0 _).2 (J1.sinv.irqN.node.1.2 irq hi)⟩,
              fun irq hi k hc => J1.sinv.irqN.node.2 irq hi k ((hct_ct k _).1 hc)⟩
          slot := fun irq hi o b a ho hcap => by
            by_cases e : σ1.interruptIrqNode irq = σ1.curThread
            · change σ3.kheap (σ1.interruptIrqNode irq) = some o at ho
              rw [e, hkh_ct] at ho; cases ho
              exact J1.sinv.irqN.slot irq hi (.tcb x1) b a (e ▸ hk1) (hcapOf_eq b ▸ hcap)
            · change σ3.kheap (σ1.interruptIrqNode irq) = some o at ho
              rw [hne_ct_other _ e] at ho; exact J1.sinv.irqN.slot irq hi o b a ho hcap
          ref := fun p o b a ho hcap => by
            by_cases e : p = σ1.curThread
            · subst e; rw [hkh_ct] at ho; cases ho
              exact J1.sinv.irqN.ref _ (.tcb x1) b a hk1 (hcapOf_eq b ▸ hcap)
            · rw [hne_ct_other _ e] at ho; exact J1.sinv.irqN.ref p o b a ho hcap } }
  have hSidle3 : SIdleA σ3 m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, hst⟩ := J1.sidle.f3 c hc
        exact ⟨x, by rw [hne_ct_other _ (hct_ne_idle c hc)]; exact hx, hst⟩
      f4 := fun y k hky => by
        have hne : Fl4SpecA64.idleScPtr ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at hky; cases hky
        rw [hne_ct_other _ hne] at hky; exact J1.sidle.f4 y k hky
      f5 := fun p y k hky hst => by
        have hne : p ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at hky; cases hky
        rw [hne_ct_other _ hne] at hky; exact J1.sidle.f5 p y k hky hst
      f6 := fun sl => by
        have h0 := J1.sidle.f6 sl
        have hcap_eq : specCapAtA σ3 sl = specCapAtA σ1 sl := by
          unfold specCapAtA
          by_cases e : sl.1 = σ1.curThread
          · rw [e, hkh_ct, hk1]; exact hcapOf_eq sl.2
          · rw [hne_ct_other _ e]
        rw [hcap_eq]; exact h0
      f7 := fun y k hky => by
        have hne : Fl4SpecA64.idleScPtr ≠ σ1.curThread := fun e => by rw [e, hkh_ct] at hky; cases hky
        rw [hne_ct_other _ hne] at hky; exact J1.sidle.f7 y k hky
      idleSlot := fun c hc => by
        have h0 := J1.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢; rw [hne_ct_other _ (hct_ne_idle c hc)]; exact h0
      idleBound := fun c hc => by
        have h0 := J1.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢; rw [hne_ct_other _ (hct_ne_idle c hc)]; exact h0 }
  have hRunVcpu3 : RunVcpuInv st Z.T s3 := fun u hu hne => by
    have hr := hmem_tcb u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))
    unfold runVcpuA at hne; rw [hr] at hne
    have h0 := J1.runVcpu u hu hne
    by_cases e : u = t
    · subst e; exact absurd h0 hnvm1
    · rw [stA_eq, hmem_tcb u hu 3328#u64 (by decide) (by decide) (Or.inl e), ← stA_eq]; exact h0
  have hBlkQ3 : BlkQueuedA Z.T E N (L.mem s3) σ3 :=
    { ep := fun u hu x hx e hb => by
        by_cases hct_u : specPtr u = σ1.curThread
        · rw [hct_u, hkh_ct] at hx; cases hx; simp [x3, epBlocked] at hb
        · rw [hne_ct_other _ hct_u] at hx
          obtain ⟨hmem, y, hy, hq⟩ := J1.blkQ.ep u hu x hx e hb
          have hne_e : e ≠ σ1.curThread := fun h => by rw [h, hk1] at hy; cases hy
          have hb_eq : L.mem s3 (Notif.tBlockA u) = L.mem s1 (Notif.tBlockA u) := by
            have h0 : Notif.tBlockA u = wa u 3336#u64 := rfl
            rw [h0, hmem_tcb u hu 3336#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
          exact ⟨hb_eq ▸ hmem, y, by rw [hne_ct_other _ hne_e]; exact hy, hq⟩
      ntfn := fun u hu x hx nf hb => by
        by_cases hct_u : specPtr u = σ1.curThread
        · rw [hct_u, hkh_ct] at hx; cases hx; cases hb
        · rw [hne_ct_other _ hct_u] at hx
          obtain ⟨hmem, y, q, hy, hobj, hq⟩ := J1.blkQ.ntfn u hu x hx nf hb
          have hne_n : nf ≠ σ1.curThread := fun h => by rw [h, hk1] at hy; cases hy
          have hb_eq : L.mem s3 (Notif.tBlockA u) = L.mem s1 (Notif.tBlockA u) := by
            have h0 : Notif.tBlockA u = wa u 3336#u64 := rfl
            rw [h0, hmem_tcb u hu 3336#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
          exact ⟨hb_eq ▸ hmem, y, q, by rw [hne_ct_other _ hne_n]; exact hy, hobj, hq⟩ }
  have hScAct3 : ∀ p, ScActiveAtA σ1 p → ScActiveAtA σ3 p := fun p ⟨y, k, hy, ha⟩ =>
    have hne : p ≠ σ1.curThread := fun e => by rw [e, hk1] at hy; cases hy
    ⟨y, k, by rw [hne_ct_other _ hne]; exact hy, ha⟩
  have hValid3 : SchedValidA σ3 :=
    { rq := fun d p u hu => by
        obtain ⟨⟨x, sc, hx, hsc, ha⟩, hnr⟩ := J1.schedValid.rq d p u hu
        refine ⟨?_, hnr⟩
        by_cases e : u = σ1.curThread
        · subst e; rw [hk1] at hx; cases hx; exact ⟨x3, sc, hkh_ct, hsc, hScAct3 sc ha⟩
        · exact ⟨x, sc, by rw [hne_ct_other _ e]; exact hx, hsc, hScAct3 sc ha⟩
      act := fun ha hni => by
        obtain ⟨⟨x, sc, hx, hsc, ha'⟩, hnr⟩ := J1.schedValid.act ha hni
        rw [hk1] at hx; cases hx
        exact ⟨⟨x3, sc, hkh_ct, hsc, hScAct3 sc ha'⟩, hnr⟩
      blk := fun u x sc hx hb hsc => by
        by_cases e : u = σ1.curThread
        · subst e; rw [hkh_ct] at hx; cases hx; cases hb
        · rw [hne_ct_other _ e] at hx
          exact hScAct3 sc (J1.schedValid.blk u x sc hx hb hsc)
      rls := fun u hu => by
        obtain ⟨x, sc, hx, hsc, ha⟩ := J1.schedValid.rls u hu
        by_cases e : u = σ1.curThread
        · subst e; rw [hk1] at hx; cases hx; exact ⟨x3, sc, hkh_ct, hsc, hScAct3 sc ha⟩
        · exact ⟨x, sc, by rw [hne_ct_other _ e]; exact hx, hsc, hScAct3 sc ha⟩ }
  have hAc_iff : ∀ c ∈ H.scs, c ∈ Ac ↔ c ∈ Ac' := fun c hc => by
    have hmΩc := J1.sys.ent.bxi.2.2.2.2.sub _ (J1.sys.ent.bxi.2.2.2.2.all _ hc).2.1
    have hrm_c : L.rmax s3 c = L.rmax s1 c := by
      refine hmem_nonTcb _ (J1.sq.omega _ hmΩc).1 fun K hK1 hK2 he => ?_
      have hdis := (J1.sq.omega _ hmΩc).2.1 _ (J1.tcbs ▸ htZ)
      rw [he, Notif.tfield_val hta (by omega)] at hdis; omega
    rw [J1.sys.ent.bxi.2.2.2.2.act c hc, bxi'.2.2.2.2.act c hc, hrm_c]
  have hbxi_Ac : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 :=
    ⟨bxi'.1,
      { bxi'.2.1 with
        sact := fun u hu hsch hnz => by
          have huZ : u ∈ Z.T := J1.tcbs ▸ hu
          have hsc_eq : L.mem s3 (scA u) = L.mem s1 (scA u) := by
            have h0 : scA u = wa u 3464#u64 := rfl
            rw [h0, hmem_tcb u huZ 3464#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
          have hscC : L.mem s3 (scA u) ∈ H.scs :=
            J1.scs ▸ (hsc_eq ▸ J1.j.1.rest.scMem u huZ (hsc_eq ▸ hnz))
          exact (hAc_iff _ hscC).2 (bxi'.2.1.sact u hu hsch hnz) },
      bxi'.2.2.1, bxi'.2.2.2.1,
      { bxi'.2.2.2.2 with
        act := fun c hc => (hAc_iff c hc).trans (bxi'.2.2.2.2.act c hc)
        spor := fun c hc h => (hAc_iff c hc).2 (bxi'.2.2.2.2.spor c hc h)
        rep := fun c hc h => (hAc_iff c hc).2 (bxi'.2.2.2.2.rep c hc h) }⟩
  refine ⟨σ3, hspec, ?_⟩
  exact JStage3A.of_ipcStepA J1 wAll hHS hSSz hQk rfl (fun _ _ => rfl)
    hbxi_Ac sysl symL us' (j7' σ3) hsr3 hEp3 hNtfn3 hRep3 hK
    (fun u hu O hO hO8 => hmem_tcb u hu O (by rcases hO with h | h | h | h <;> omega) hO8
      (by rcases hO with h | h | h | h <;> [exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))]))
    hSinv3 hSidle3 hRunVcpu3 hBlkQ3 hValid3

/-! ### Phase 1 Arms (4 reg/IRQ labels): `JSyscallA → JStage3A` -/

/-- **Label 64 (`ARMVCPUAckVPPI`)** at a syscall entry (`JSyscallA → JStage3A`, Plan B `hpin`). -/
theorem JSyscallA.vcpuAckVppiA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hAK : VcpuArchKeepsA ar AR)
    (C8 : Vcpu8bCA st Z s σ) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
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
    (hlbl : fl4LabelOf mi.miLabel = archL .armVCPUAckVPPI)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUAckVPPI length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.ackVppi (specPtr vc)))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.ackVppi (specPtr vc)))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have C := J.vcpuDecCtxA W C8 hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  -- Unfold `syscall.decode_invocation` → `vcpu.decode_ack_vppi`
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUAckVPPI, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ,
    fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUWriteReg] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_ack_vppi at hdec
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen1, show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  have hge1 : 1 ≤ args.length := by have : ¬ length.val < 1 := hlen1; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge1
  | cons a0 rest =>
    rw [hargs 0#u64 a0 (by simp [hargs_eq]), bind_ok, show layout.irq.TIMER_ID = 27#u64 from by unfold layout.irq.TIMER_ID; rfl] at hdec
    by_cases h27 : a0 = 27#u64
    · subst h27
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
      obtain ⟨⟨s1, a1⟩, hst_eq, hs1_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
      dsimp only at hs1_eq hAR1; rw [hs1_eq] at hst_eq
      rw [hst_eq, bind_ok_pairA] at hdec
      have hvc_st : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := fun v hv =>
        ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb v hv _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
            have h0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
            rw [h0] at this; exact this.symm,
         by rw [stA_eq_wa]; exact (hpl.disj_tcb v hv _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
      obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
      obtain ⟨x, hkx, hst_ok, hst_spec, J1, -, -, -⟩ :=
        J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
      rw [hst_ok, bind_ok] at hdec
      unfold vcpu.VPPI_MASKED at hdec
      simp only [lift_okA, bind_ok, L.read_eq, L.write_eq] at hdec
      obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hdec)
      obtain ⟨v, hkv, -, -⟩ := J3.j.2.1.obj vc hvc
      have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkx] at hkv; cases hkv
      have hkv1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
        unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
      set v' : Fl4SpecA64.Vcpu := { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer false }
      set σ3 := updKSc (stUpdA σ σ.curThread x .restart) (specPtr vc) (.archObj (.vcpu v'))
      have hd_arch (cptr : CapRef) : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf mi.miLabel)
          ((27#u64 :: rest).map UScalar.bv) cptr sl (.vcpuCap (specPtr vc)) excaps).run σ =
          ({(.ok (.vcpu (.ackVppi (specPtr vc))), σ)}, False) := by
        rw [hlbl]; unfold fl4ArchDecodeInvocation
        simp only [archL, ↓reduceIte, decodeFl4VcpuAckVppi, NonDetE.whenE, the]
        simp [NonDetE.liftME]
      have hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.ackVppi (specPtr vc)))) :=
        ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, (27#u64 :: rest).map UScalar.bv,
          hargs_eq ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA (by simpa [fl4ArchDecodeInvocation, hlbl] using hd_arch cptr)⟩
      have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.ackVppi (specPtr vc)))).run
          (stUpdA σ σ.curThread x .restart)).1 := by
        unfold fl4ArchPerformInvocation NonDetE.liftE
        change (Except.ok [], σ3) ∈ ((fl4PerformVcpuInv (.ackVppi (specPtr vc)) >>= _) _).1
        rw [nd_bind_oneSc (fl4PerformVcpuInv_ackVppi_eqA J1.curVcpuNone hkv1)]
        exact Set.mem_singleton _
      obtain ⟨-, Ac', sysl', symL', bxi', us', j7'⟩ :=
        J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
          (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
          hdec0 σ3 m
      have h16_al : Aligned (wa vc 16#u64) := aligned_wa (hpl.vc_al hvc) 16#u64 (by decide)
      have hWvc : ∀ b, b = wa vc 16#u64 → VcPage Z.V b ∧ ∀ u ∈ Z.V, b ≠ u ∧ b ≠ wa u 24#u64 := by
        rintro _ rfl
        refine ⟨vcpuHdr_in_vcPage hvc (by decide) (by decide), fun u hu => ?_⟩
        have hwa0 : wa u 0#u64 = u := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
        by_cases heq : u = vc
        · subst heq
          have h1' := hpl.same_vcpu_ne (o₁ := 16#u64) (o₂ := 0#u64) hu (by decide) (by decide) (by decide)
          rw [hwa0] at h1'
          exact ⟨h1', hpl.same_vcpu_ne (o₁ := 16#u64) (o₂ := 24#u64) hu (by decide) (by decide) (by decide)⟩
        · have h1' := hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := 0#u64) hvc hu (Ne.symm heq) (by decide) (by decide)
          rw [hwa0] at h1'
          exact ⟨h1', hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := 24#u64) hvc hu (Ne.symm heq) (by decide) (by decide)⟩
      have hsnap3 : VcpuStateSnapA Z.V (L.mem (L.wr (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa vc 16#u64)
          (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (wa vc 16#u64) &&& ~~~1#u64))) σ3 := by
        set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART
        set w16 := L.mem s2 (wa vc 16#u64) &&& ~~~1#u64
        refine ⟨fun u hu xu hkxu => ?_⟩
        by_cases heq : u = vc
        · subst heq
          rw [updKSc_same] at hkxu; cases hkxu
          have h1 := J1.vcSnap.snap u hu v hkv1
          refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
          · have hne : wa u 16#u64 ≠ wa u ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ :=
              hpl.same_vcpu_ne (o₁ := 16#u64) (o₂ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) hu (by decide)
                (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                (fun e => by have hv := congrArg UScalar.val e; change 16 = (BitVec.ofNat 64 _).toNat at hv; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; omega)
            rw [show wa u ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA u i from rfl,
                mem_wr_neA h16_al (hpl.vcPage_al (vcpuRegWA_in_vcPage hu hi)) hne]; exact h1.1 i hi
          · rw [L.mem_wr_same h16_al]
            simp only [v', Function.update_self, Bool.false_eq_true, ↓reduceIte]
            dsimp only [w16]; have hv0 := h1.2.1; rw [hv0]
            cases v.vcpuVppiMasked .vppiEventIRQ_VTimer <;> decide
          · have hne := hpl.same_vcpu_ne (o₁ := 16#u64) (o₂ := 32#u64) hu (by decide) (by decide) (by decide)
            rw [mem_wr_neA h16_al (aligned_wa (hpl.vc_al hu) 32#u64 (by decide)) hne]; exact h1.2.2.1
          · have hne := hpl.same_vcpu_ne (o₁ := 16#u64) (o₂ := 40#u64) hu (by decide) (by decide) (by decide)
            rw [mem_wr_neA h16_al (aligned_wa (hpl.vc_al hu) 40#u64 (by decide)) hne]; exact h1.2.2.2
        · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkxu
          have h1 := J1.vcSnap.snap u hu xu hkxu
          refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
          · have hne := hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩) hvc hu (Ne.symm heq) (by decide)
              (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            rw [show wa u ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA u i from rfl,
                mem_wr_neA h16_al (hpl.vcPage_al (vcpuRegWA_in_vcPage hu hi)) hne]; exact h1.1 i hi
          · have hne := hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := 16#u64) hvc hu (Ne.symm heq) (by decide) (by decide)
            rw [mem_wr_neA h16_al (aligned_wa (hpl.vc_al hu) 16#u64 (by decide)) hne]; exact h1.2.1
          · have hne := hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := 32#u64) hvc hu (Ne.symm heq) (by decide) (by decide)
            rw [mem_wr_neA h16_al (aligned_wa (hpl.vc_al hu) 32#u64 (by decide)) hne]; exact h1.2.2.1
          · have hne := hpl.disj_vcpu (ov₁ := 16#u64) (ov₂ := 40#u64) hvc hu (Ne.symm heq) (by decide) (by decide)
            rw [mem_wr_neA h16_al (aligned_wa (hpl.vc_al hu) 40#u64 (by decide)) hne]; exact h1.2.2.2
      exact ⟨x, σ3, Ac', hkx, hpin, hst_spec, hperf,
        J1.of_vcpuNonLinkWrA hvc hkv1 rfl rfl ((writesIn_wr h16_al).mono hWvc) hAR1 hsnap3 sysl' symL' bxi' us' j7'⟩
    · rw [if_pos (bne_iff_ne.2 h27)] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec

/-- **Label 62 (`ARMVCPUReadReg`)** at a syscall entry (`JSyscallA → JStage3A`, Plan B `hpin`). -/
theorem JSyscallA.vcpuReadRegA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (C8 : Vcpu8bCA st Z s σ) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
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
    (hlbl : fl4LabelOf mi.miLabel = archL .armVCPUReadReg)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUReadReg length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (field : Nat) (σ2 σ3 : Fl4SpecA64.State Unit) (ws : List Fl4SpecA64.Data) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.readReg (specPtr vc) field))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok ws, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.readReg (specPtr vc) field))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, ws))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have C := J.vcpuDecCtxA W C8 hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_read_reg at hdec
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen1, show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  have hge1 : 1 ≤ args.length := by have : ¬ length.val < 1 := hlen1; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge1
  | cons field rest =>
    rw [hargs 0#u64 field (by simp [hargs_eq]), bind_ok] at hdec
    by_cases hge64 : field ≥ fl4_abi.consts.vcpu_reg.NUM
    · rw [if_pos hge64] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
    rw [if_neg hge64, vcpu_num_lrs_eqA hP a, bind_ok] at hdec
    have hf_lt64 : field.val < 64 := by
      have : ¬ (64 ≤ field.val) := by unfold fl4_abi.consts.vcpu_reg.NUM at hge64; exact hge64
      omega
    have hlr0 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
    have hlr_ok : ¬ (field.val ≥ vrVgicLr0 ∧ field.val - vrVgicLr0 ≥ fl4NumLrs) ∧
        (do
          let (s1, a1) ← vcpu.stall_vcpu st ar s a vc
          let i1 ← ar.vcpu_gic_version a1
          let val ←
            if field = fl4_abi.consts.vcpu_reg.VGIC_VTR then do
              let i2 ← ar.vcpu_vgic_vtr a1; vcpu.abi_vgic_vtr i2 (i1 = 3#u64)
            else if i1 = 3#u64 then vcpu.reg_get st s1 vc field
            else do let b ← vcpu.is_vgic_ap1r field; if b then ok 0#u64 else vcpu.reg_get st s1 vc field
          let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
          let s3 ← vcpu.reply1 st s2 (L.curW s) call val
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) =
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) := by
      by_cases hge48 : field ≥ fl4_abi.consts.vcpu_reg.VGIC_LR0
      · rw [if_pos hge48] at hdec
        have hge48' : 48 ≤ field.val := by rw [← hlr0]; exact hge48
        rw [u64_sub_okA (by omega), bind_ok] at hdec
        by_cases hge_lrs : (⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩ : U64) ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
        · rw [if_pos hge_lrs] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
        · rw [if_neg hge_lrs] at hdec
          have hlt_lrs : field.val - vrVgicLr0 < fl4NumLrs := by
            have h1' : ¬ (fl4NumLrs ≤ field.val - 48) := by
              intro hle; apply hge_lrs
              rw [hlr0]
              change (BitVec.ofNat 64 fl4NumLrs).toNat ≤ (BitVec.ofNat 64 (field.val - 48)).toNat
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega),
                Nat.mod_eq_of_lt (by omega)]; exact hle
            unfold vrVgicLr0; omega
          exact ⟨fun h => by omega, hdec⟩
      · rw [if_neg hge48] at hdec
        have hlt48 : field.val < 48 := by
          have : ¬ (48 ≤ field.val) := by rw [← hlr0]; exact hge48
          omega
        exact ⟨fun h => by unfold vrVgicLr0 at h; omega, hdec⟩
    obtain ⟨hlr_ok, hbody⟩ := hlr_ok
    obtain ⟨⟨s1, a1⟩, hst_eq, hs1_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
    dsimp only at hs1_eq hAR1; rw [hs1_eq] at hst_eq
    rw [hst_eq, bind_ok_pairA] at hbody
    obtain ⟨g1, hg1, hgb1⟩ := hP.gic a1
    rw [hg1, bind_ok] at hbody
    obtain ⟨v, hkv, -, -⟩ := J3.j.2.1.obj vc hvc
    have hval_eval : (if field = fl4_abi.consts.vcpu_reg.VGIC_VTR then do
        let i2 ← ar.vcpu_vgic_vtr a1; vcpu.abi_vgic_vtr i2 (g1 = 3#u64)
      else if g1 = 3#u64 then vcpu.reg_get st s vc field
      else do let b ← vcpu.is_vgic_ap1r field; if b then ok 0#u64 else vcpu.reg_get st s vc field) =
      ok ⟨if field.val = vrVgicVtr then abiVgicVtr
          else if ¬fl4GicV3 ∧ fl4IsVgicAp1r field.val then 0
          else fl4VcpuRegGet v field.val⟩ := by
      have hget_f : vcpu.reg_get st s vc field = ok (L.mem s (vcpuRegWA vc field.val)) := by
        have hfeq : field = ⟨BitVec.ofNat 64 field.val⟩ := by
          apply UScalar.eq_of_val_eq; change field.val = (BitVec.ofNat 64 field.val).toNat
          rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
        conv_lhs => rw [hfeq]
        exact vcpu_reg_get_eqA s vc hf_lt64
      by_cases hvtr : field = fl4_abi.consts.vcpu_reg.VGIC_VTR
      · subst hvtr
        have h34 : fl4_abi.consts.vcpu_reg.VGIC_VTR.val = vrVgicVtr := by unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr; rfl
        rw [if_pos rfl, if_pos h34, hP.vtr a1, bind_ok,
            show (decide (g1 = 3#u64)) = fl4GicV3 from hgb1, vcpu_abi_vgic_vtr_eqA hP a1]
      · have hne34 : field.val ≠ vrVgicVtr := fun h => hvtr (UScalar.eq_of_val_eq (h.trans (by unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr; rfl)))
        rw [if_neg hvtr, if_neg hne34]
        by_cases hg3 : g1 = 3#u64
        · have hfl : fl4GicV3 = true := by change Fl4SpecA64.config_ARM_GIC_V3 = true; rw [← hgb1, decide_eq_true hg3]
          rw [if_pos hg3, if_neg (by simp [hfl]), hget_f]
          congr 1; apply u64_eq_of_bv_eq; exact (J3.vcSnap.snap vc hvc v hkv).1 field.val hf_lt64
        · have hfl : fl4GicV3 = false := by change Fl4SpecA64.config_ARM_GIC_V3 = false; rw [← hgb1, decide_eq_false hg3]
          rw [if_neg hg3, vcpu_is_vgic_ap1r_eqA field, bind_ok]
          simp only [hfl, Bool.false_eq_true, not_false_eq_true, true_and]
          by_cases hap : fl4IsVgicAp1r field.val = true
          · rw [if_pos hap, if_pos hap]; rfl
          · rw [if_neg hap, if_neg hap, hget_f]
            congr 1; apply u64_eq_of_bv_eq; exact (J3.vcSnap.snap vc hvc v hkv).1 field.val hf_lt64
    rw [hval_eval, bind_ok] at hbody
    have hvc_st : ∀ u ∈ Z.V, stA (L.curW s) ≠ u ∧ stA (L.curW s) ≠ wa u 24#u64 := fun u hu =>
      ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb u hu _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
          have h0 : wa u 0#u64 = u := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
          rw [h0] at this; exact this.symm,
       by rw [stA_eq_wa]; exact (hpl.disj_tcb u hu _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
    obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
    obtain ⟨x, hkx, hst_ok, hst_spec, J1, -, -, -⟩ :=
      J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
    rw [hst_ok, bind_ok, vcpu_reply1_eq_vspace] at hbody
    set val : U64 := ⟨if field.val = vrVgicVtr then abiVgicVtr
        else if ¬fl4GicV3 ∧ fl4IsVgicAp1r field.val then 0
        else fl4VcpuRegGet v field.val⟩
    obtain ⟨s3', hrep, -⟩ := spec_ex_fd (reply1_regs_eqA (st := st) (s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (t := L.curW s) (v := val) (J3.sr.core.tcbs _ J3.sr.curT) call)
    have hst_al : Aligned (stA (L.curW s)) := by
      rw [stA_eq_wa]; exact aligned_wa (hpl.al_t _ J3.sr.curT) 3328#u64 (by decide)
    have hO0 := J3.toJEntA.stOffA RS.vc
    have hcur1 : L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.curW s := by
      change L.mem _ (L.nodeAt _ (L.cpu _) layout.node.CUR_THREAD) = L.curW s
      rw [L.cpu_wr, nodeAt_ksb (L.ksb_wr _ _ _)]
      exact mem_wr_neA hst_al (hpl.node_al (L.cpu s) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide))
        (hO0.node (L.cpu s) J3.j.1.sch.cpuCs layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide)).symm
    have hcur_inv1 : (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (inqA (L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART))) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scA (L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART))) ≠ 0#u64 ∧
        L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scA (L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART))) ∈ Ac := by
      rw [hcur1]
      have hne_sc : stA (L.curW s) ≠ scA (L.curW s) := by
        rw [scA]; exact (hO0.fld (L.curW s) J3.sr.curT 3464#u64 (by decide) (fun _ => by decide)).symm
      have hne_iq : stA (L.curW s) ≠ inqA (L.curW s) := by
        rw [inqA]; exact (hO0.fld (L.curW s) J3.sr.curT 3592#u64 (by decide) (fun _ => by decide)).symm
      rw [show inqA (L.curW s) = wa (L.curW s) 3592#u64 from rfl,
          show scA (L.curW s) = wa (L.curW s) 3464#u64 from rfl,
          mem_wr_neA hst_al (aligned_wa (hpl.al_t _ J3.sr.curT) 3592#u64 (by decide)) hne_iq,
          mem_wr_neA hst_al (aligned_wa (hpl.al_t _ J3.sr.curT) 3464#u64 (by decide)) hne_sc]
      exact RS.cur
    have hrep_ok : ∃ s3', vspace.reply1 st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (L.curW s) call val = ok s3' := by
      have h1' : vspace.reply1 st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (L.curW s) call val ⦃ _ => True ⦄ := by
        unfold vspace.reply1
        rw [hrep, bind_ok]
        have hst_w := set_thread_state_run_wrA (st := st) (s := s3') (t := L.curW s)
          (J3.sr.core.tcbs _ J3.sr.curT)
        exact WP.spec_mono (P0.sched.set_thread_state.p0 _ _ _ _ L.total) fun _ _ => trivial
      obtain ⟨s3'', h3'', -⟩ := spec_ex_fd h1'
      exact ⟨s3'', h3''⟩
    obtain ⟨s3'', hrep_eq⟩ := hrep_ok
    rw [hrep_eq, bind_ok] at hbody
    obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hbody)
    have hJ1_a1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) (L.wr s (stA (L.curW s)) sched.TS_RESTART) a3
        (stUpdA σ σ.curThread x .restart) m :=
      { J1 with j := ⟨{ J1.j.1 with ar := hAR1 }, J1.j.2⟩ }
    have hrun1 : Runnable (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA (L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART)))) := by
      rw [hcur1, L.mem_wr_same hst_al]; exact Or.inr (Or.inl rfl)
    have hk1_ct : (stUpdA σ σ.curThread x .restart).kheap (stUpdA σ σ.curThread x .restart).curThread =
        some (.tcb { x with tcbState := .restart }) := by
      unfold stUpdA setObjA; simp [Function.update]
    have hfin : ∀ σ3, ∃ Ac', SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m := fun σ3 => by
      obtain ⟨-, Ac', h1, h2, h3, h4, h5⟩ := J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
        (by simp [DecArmS1aEnt, DecArmQZ2, DecArmKQ2, DecArmKQ]) (fun _ h => by cases h) (fun _ h => by cases h)
        hdec0 σ3 m
      exact ⟨Ac', h1, h2, h3, h4, h5⟩
    obtain ⟨Ac', sysl', symL', bxi', us', _⟩ := hfin σ
    have hj7' : ∀ σ3, J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m := fun σ3 => (hfin σ3).choose_spec.2.2.2.2
    obtain ⟨σ3, hrep_spec, hJ3'⟩ := hJ1_a1.of_reply1A hk1_ct hcur_inv1 hrun1
      (by rw [hcur1, L.mem_wr_same hst_al]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM]) call val (by rw [hcur1]; exact hrep_eq)
      sysl' symL' bxi' us' hj7'
    have hd_arch (cptr : CapRef) : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf mi.miLabel)
        ((field :: rest).map UScalar.bv) cptr sl (.vcpuCap (specPtr vc)) excaps).run σ =
        ({(.ok (.vcpu (.readReg (specPtr vc) field.val)), σ)}, False) := by
      rw [hlbl]; unfold fl4ArchDecodeInvocation
      simp only [archL, ↓reduceIte]
      have hd' : (decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run σ =
          ({(.ok (.readReg (specPtr vc) field.val), σ)}, False) := by
        unfold decodeFl4VcpuReadReg
        rw [ndE_whenE_falseA (by simp), ndE_whenE_falseA (by simp [the, vrNum]; omega),
            ndE_whenE_falseA (by simpa [the] using hlr_ok)]
        rfl
      unfold NonDetE.liftME
      change ((decodeFl4VcpuReadReg (Z := Unit) (specPtr vc) ((field :: rest).map UScalar.bv)).run >>= _) σ = _
      rw [nd_bind_oneSc hd']; rfl
    have hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.readReg (specPtr vc) field.val))) :=
      ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, (field :: rest).map UScalar.bv,
        hargs_eq ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA (by simpa [fl4ArchDecodeInvocation, hlbl] using hd_arch cptr)⟩
    have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkx] at hkv; cases hkv
    have hkv1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
      unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
    have hperf : (.ok [val.bv], stUpdA σ σ.curThread x .restart) ∈
        ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.readReg (specPtr vc) field.val))).run
          (stUpdA σ σ.curThread x .restart)).1 := by
      unfold fl4ArchPerformInvocation NonDetE.liftE
      change (Except.ok [val.bv], _) ∈ ((fl4PerformVcpuInv (.readReg (specPtr vc) field.val) >>= _) _).1
      rw [nd_bind_oneSc (fl4PerformVcpuInv_readReg_eqA field.val J1.curVcpuNone hkv1)]
      exact Set.mem_singleton _
    exact ⟨x, field.val, stUpdA σ σ.curThread x .restart, σ3, [val.bv], Ac,
        hkx, hpin, hst_spec, hperf, hrep_spec, hJ3'⟩

/-- **Label 63 (`ARMVCPUWriteReg`)** at a syscall entry (`JSyscallA → JStage3A`, Plan B `hpin`). -/
theorem JSyscallA.vcpuWriteRegA {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (C8 : Vcpu8bCA st Z s σ) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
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
    (hlbl : fl4LabelOf mi.miLabel = archL .armVCPUWriteReg)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUWriteReg length slot (.Vcpu vc)
      blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (field : Nat) (val : Fl4SpecA64.Data) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.writeReg (specPtr vc) field val))) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.writeReg (specPtr vc) field val))).run
        (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have C := J.vcpuDecCtxA W C8 hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
    obtain ⟨n0, -, hn128, hcn⟩ := J3.j.1.csN; intro c hc; have := (hcn c).1 hc; omega
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ,
    fl4_abi.label.ARMVCPUReadReg] at hdec
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_write_reg at hdec
  by_cases hlen2 : length < 2#u64
  · rw [if_pos hlen2] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen2, show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  have hge2 : 2 ≤ args.length := by have : ¬ length.val < 2 := hlen2; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge2
  | cons field rest =>
    cases rest with
    | nil => simp [hargs_eq] at hge2
    | cons val rest2 =>
      rw [hargs 0#u64 field (by simp [hargs_eq]), bind_ok,
          hargs 1#u64 val (by simp [hargs_eq]), bind_ok] at hdec
      by_cases hge64 : field ≥ fl4_abi.consts.vcpu_reg.NUM
      · rw [if_pos hge64] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
      rw [if_neg hge64, vcpu_is_readonly_reg_eqA field, bind_ok] at hdec
      have hf_lt64 : field.val < 64 := by
        have : ¬ (64 ≤ field.val) := by unfold fl4_abi.consts.vcpu_reg.NUM at hge64; exact hge64
        omega
      by_cases hro : fl4VcpuRegReadOnly field.val = true
      · rw [if_pos hro] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
      rw [if_neg hro, vcpu_num_lrs_eqA hP a, bind_ok] at hdec
      obtain ⟨g, hg, hgb⟩ := hP.gic a
      rw [hg, bind_ok] at hdec
      have hvc_st : ∀ u ∈ Z.V, stA (L.curW s) ≠ u ∧ stA (L.curW s) ≠ wa u 24#u64 := fun u hu =>
        ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb u hu _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
            have h0 : wa u 0#u64 = u := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
            rw [h0] at this; exact this.symm,
         by rw [stA_eq_wa]; exact (hpl.disj_tcb u hu _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
      obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
      obtain ⟨x, hkx, hst_ok, hst_spec, J1, -, -, -⟩ :=
        J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
      obtain ⟨Pt1, Ub1, Pp1, Tb1, Hr1, Te1, Kt1, Lv1, Re1, bits1, KLv1, W1⟩ := J7A.unp J1.j7
      have hV1 := J1.vcpuRelA W1 (vcpu8bCA_of_restartA J3 hpl C8 hkx) hCsN
      have hksFit1 : (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)).val + ksSizeA ≤ 2 ^ 64 := J1.j.1.ksFit
      have hIdle1 : ∀ c ∈ Z.Cs, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
          (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc =>
        J1.j.1.idleT c hc
      obtain ⟨v, hkv, -, -⟩ := J3.j.2.1.obj vc hvc
      have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkx] at hkv; cases hkv
      have hkv1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
        unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
      have hfin_mk : ∀ σ3, ∃ Ac', SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
          BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
          J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m := fun σ3 => by
        obtain ⟨-, Ac', h1, h2, h3, h4, h5⟩ := J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
          (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
          hdec0 σ3 m
        exact ⟨Ac', h1, h2, h3, h4, h5⟩
      by_cases hge48 : field ≥ fl4_abi.consts.vcpu_reg.VGIC_LR0
      · -- LR branch (`field ≥ 48`)
        rw [if_pos hge48] at hdec
        have hlr0 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
        have hge48' : 48 ≤ field.val := by rw [← hlr0]; exact hge48
        rw [u64_sub_okA (by omega), bind_ok] at hdec
        by_cases hge_lrs : (⟨BitVec.ofNat 64 (field.val - fl4_abi.consts.vcpu_reg.VGIC_LR0.val)⟩ : U64) ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
        · rw [if_pos hge_lrs] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
        rw [if_neg hge_lrs, show (decide (g = 3#u64)) = fl4GicV3 from hgb,
            vcpu_sanitize_vgic_lr_eqA val fl4GicV3, bind_ok] at hdec
        cases hsan : sanitizeVgicLr val.bv fl4GicV3 with
        | none => rw [hsan] at hdec; unfold error.invalid_arg at hdec; simp [bind_ok] at hdec
        | some san =>
          simp only [hsan, Option.map_some] at hdec
          obtain ⟨⟨s1, a1⟩, hst_eq, hs1_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
          dsimp only at hs1_eq hAR1; rw [hs1_eq] at hst_eq
          rw [hst_eq, bind_ok_pairA] at hdec
          simp only [hst_ok, bind_ok, show (decide (g = 3#u64)) = fl4GicV3 from hgb] at hdec
          have hstep := vcpu_reg_sync_wrA hV1 hksFit1 hCs128 hIdle1 hvc hkv1 field hf_lt64 ⟨san⟩
            (fun h => by unfold vrVgicHcr at h; omega) true
          simp only [↓reduceIte] at hstep
          obtain ⟨s4, hrun_wr, hsnap4, hw4, hvt4, hext4⟩ := spec_ex_fd hstep
          rw [← Aeneas.Std.bind_assoc] at hdec
          rw [hrun_wr, bind_ok] at hdec
          obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hdec)
          set v2 := syncVgicStatus (fl4VcpuRegSet field.val san v) fl4NumLrs fl4GicV3
          set σ3 := updKSc (stUpdA σ σ.curThread x .restart) (specPtr vc) (.archObj (.vcpu v2))
          have hlt_lrs : ¬ (field.val ≥ vrVgicLr0 ∧ field.val - vrVgicLr0 ≥ fl4NumLrs) := by
            intro h; apply hge_lrs
            rw [hlr0]
            change (BitVec.ofNat 64 fl4NumLrs).toNat ≤ (BitVec.ofNat 64 (field.val - 48)).toNat
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega),
              Nat.mod_eq_of_lt (by omega)]; unfold vrVgicLr0 at h; omega
          have hd_arch (cptr : CapRef) : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf mi.miLabel)
              ((field :: val :: rest2).map UScalar.bv) cptr sl (.vcpuCap (specPtr vc)) excaps).run σ =
              ({(.ok (.vcpu (.writeReg (specPtr vc) field.val san)), σ)}, False) := by
            rw [hlbl]; unfold fl4ArchDecodeInvocation; simp only [archL, ↓reduceIte]
            have hd' : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) ((field :: val :: rest2).map UScalar.bv)).run σ =
                ({(.ok (.writeReg (specPtr vc) field.val san), σ)}, False) := by
              unfold decodeFl4VcpuWriteReg
              have hnot_bad : ¬ (field.val ≥ vrNum ∨ fl4VcpuRegReadOnly field.val = true) := by
                rintro (h | h)
                · unfold vrNum at h; omega
                · exact hro h
              have hnot_lr_oob : ¬ (field.bv.toNat - vrVgicLr0 ≥ fl4NumLrs) :=
                fun h => hlt_lrs ⟨hge48', h⟩
              rw [ndE_whenE_falseA (by simp), ndE_whenE_falseA (by simpa [the] using hnot_bad)]
              rw [if_pos (by simpa [the, vrVgicLr0] using hge48')]
              rw [ndE_whenE_falseA (by simpa [the] using hnot_lr_oob)]
              simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hsan]; rfl
            unfold NonDetE.liftME
            change ((decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) _).run >>= _) σ = _
            rw [nd_bind_oneSc hd']; rfl
          have hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.writeReg (specPtr vc) field.val san))) :=
            ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, (field :: val :: rest2).map UScalar.bv,
              hargs_eq ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA (by simpa [fl4ArchDecodeInvocation, hlbl] using hd_arch cptr)⟩
          have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.writeReg (specPtr vc) field.val san))).run
              (stUpdA σ σ.curThread x .restart)).1 := by
            unfold fl4ArchPerformInvocation NonDetE.liftE
            change (Except.ok [], σ3) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val san) >>= _) _).1
            have hpf := fl4PerformVcpuInv_writeReg_eqA field.val san J1.curVcpuNone hkv1
            have hnot_ap : ¬ (¬fl4GicV3 ∧ fl4IsVgicAp1r field.val) := fun h => by
              have h2 := h.2; unfold fl4IsVgicAp1r vrVgicAp1r0 vrVgicAp1r3 at h2; simp at h2; omega
            have hsync : field.val ≥ vrVgicLr0 ∨ field.val = vrVgicHcr ∨ field.val = vrVgicVmcr := Or.inl hge48'
            simp only [hnot_ap, hsync, ↓reduceIte] at hpf
            rw [nd_bind_oneSc hpf]; exact Set.mem_singleton _
          obtain ⟨Ac', sysl', symL', bxi', us', j7'⟩ := hfin_mk σ3
          exact ⟨x, field.val, san, σ3, Ac', hkx, hpin, hst_spec, hperf,
            J1.of_vcpuNonLinkWrA hvc hkv1 hvt4 hext4 hw4 hAR1 hsnap4 sysl' symL' bxi' us' j7'⟩
      · -- Non-LR branch (`field < 48`)
        rw [if_neg hge48] at hdec
        have hlt48 : field.val < 48 := by
          have : ¬ (48 ≤ field.val) := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0 at hge48; exact hge48
          omega
        obtain ⟨⟨s1, a1⟩, hst_eq, hs1_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
        dsimp only at hs1_eq hAR1; rw [hs1_eq] at hst_eq
        rw [hst_eq, bind_ok_pairA] at hdec
        rw [hst_ok, bind_ok] at hdec
        have hlt_lrs : ¬ (field.val ≥ vrVgicLr0 ∧ field.val - vrVgicLr0 ≥ fl4NumLrs) := fun h => by unfold vrVgicLr0 at h; omega
        set hval_san : Fl4SpecA64.Word :=
          if field.val = vrHcr then sanitizeHcr val.bv
          else if field.val = vrVgicHcr then sanitizeVgicHcr val.bv fl4GicV3
          else val.bv
        have hsan_eval : (if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
            else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val (g = 3#u64)
            else ok val) = ok ⟨hval_san⟩ := by
          by_cases hh : field = fl4_abi.consts.vcpu_reg.HCR_EL2
          · subst hh; rw [if_pos rfl, vcpu_sanitize_hcr_eqA]
            have h26 : fl4_abi.consts.vcpu_reg.HCR_EL2.val = vrHcr := by unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl
            simp [hval_san, h26]
          · have hh' : field.val ≠ vrHcr := fun e =>
              hh (UScalar.eq_of_val_eq (e.trans (by unfold fl4_abi.consts.vcpu_reg.HCR_EL2 vrHcr; rfl)))
            rw [if_neg hh]
            by_cases hvg : field = fl4_abi.consts.vcpu_reg.VGIC_HCR
            · subst hvg; rw [if_pos rfl, show (decide (g = 3#u64)) = fl4GicV3 from hgb, vcpu_sanitize_vgic_hcr_eqA]
              have h32 : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
              have hne26 : vrVgicHcr ≠ vrHcr := by unfold vrVgicHcr vrHcr; decide
              simp [hval_san, h32, hne26]
            · have hvg' : field.val ≠ vrVgicHcr := fun e =>
                hvg (UScalar.eq_of_val_eq (e.trans (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl)))
              rw [if_neg hvg]; simp [hval_san, hh', hvg']
        have hhcr32 : field.val = vrVgicHcr → ucast 64 (ucast 32 hval_san) = hval_san := fun h => by
          have hne_hcr : field.val ≠ vrHcr := by unfold vrVgicHcr vrHcr at *; omega
          simp only [hval_san, hne_hcr, ↓reduceIte, h]; exact sanitizeVgicHcr_u32A val.bv fl4GicV3
        have hd_arch (cptr : CapRef) : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf mi.miLabel)
            ((field :: val :: rest2).map UScalar.bv) cptr sl (.vcpuCap (specPtr vc)) excaps).run σ =
            ({(.ok (.vcpu (.writeReg (specPtr vc) field.val hval_san)), σ)}, False) := by
          rw [hlbl]; unfold fl4ArchDecodeInvocation; simp only [archL, ↓reduceIte]
          have hd' : (decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) ((field :: val :: rest2).map UScalar.bv)).run σ =
              ({(.ok (.writeReg (specPtr vc) field.val hval_san), σ)}, False) := by
            unfold decodeFl4VcpuWriteReg
            have hnot_bad : ¬ (field.val ≥ vrNum ∨ fl4VcpuRegReadOnly field.val = true) := by
              rintro (h | h)
              · unfold vrNum at h; omega
              · exact hro h
            rw [ndE_whenE_falseA (by simp), ndE_whenE_falseA (by simpa [the] using hnot_bad)]
            have hlt_bv : ¬ (field.bv.toNat ≥ vrVgicLr0) := by unfold vrVgicLr0; change ¬ (field.val ≥ 48); omega
            simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, the, hlt_bv, ↓reduceIte]
            rfl
          unfold NonDetE.liftME
          change ((decodeFl4VcpuWriteReg (Z := Unit) (specPtr vc) _).run >>= _) σ = _
          rw [nd_bind_oneSc hd']; rfl
        have hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.writeReg (specPtr vc) field.val hval_san))) :=
          ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, (field :: val :: rest2).map UScalar.bv,
            hargs_eq ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA (by simpa [fl4ArchDecodeInvocation, hlbl] using hd_arch cptr)⟩
        -- Helper for the non-AP1R write body (shared by g=3 and g≠3 ∧ ¬ap1r)
        have hwrite_body : ¬ (¬fl4GicV3 ∧ fl4IsVgicAp1r field.val) →
            (do
              let v0 ← if field = fl4_abi.consts.vcpu_reg.HCR_EL2 then vcpu.sanitize_hcr val
                else if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then vcpu.sanitize_vgic_hcr val (g = 3#u64)
                else ok val
              let s3' ← vcpu.reg_set st (L.wr s (stA (L.curW s)) sched.TS_RESTART) vc field v0
              if field = fl4_abi.consts.vcpu_reg.VGIC_HCR then do
                let s4 ← vcpu.sync_vgic_status st s3' vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                ok (core.result.Result.Ok (), s4, a1)
              else if field = fl4_abi.consts.vcpu_reg.VGIC_VMCR then do
                let s4 ← vcpu.sync_vgic_status st s3' vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
                ok (core.result.Result.Ok (), s4, a1)
              else ok (core.result.Result.Ok (), s3', a1)) =
                ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) →
            ∃ (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
              (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.writeReg (specPtr vc) field.val hval_san))).run
                (stUpdA σ σ.curThread x .restart)).1 ∧
              JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
                (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
          intro hnot_ap hb
          rw [hsan_eval, bind_ok] at hb
          set doSync : Bool := decide (field.val = vrVgicHcr ∨ field.val = vrVgicVmcr)
          have hsync_eq : (field = fl4_abi.consts.vcpu_reg.VGIC_HCR ∨ field = fl4_abi.consts.vcpu_reg.VGIC_VMCR) ↔ doSync = true := by
            unfold doSync vrVgicHcr vrVgicVmcr
            constructor
            · rintro (rfl | rfl)
              · unfold fl4_abi.consts.vcpu_reg.VGIC_HCR; decide
              · unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; decide
            · intro h; simp only [decide_eq_true_eq] at h
              rcases h with h | h
              · exact Or.inl (UScalar.eq_of_val_eq (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR; exact h))
              · exact Or.inr (UScalar.eq_of_val_eq (by unfold fl4_abi.consts.vcpu_reg.VGIC_VMCR; exact h))
          have hstep := vcpu_reg_sync_wrA hV1 hksFit1 hCs128 hIdle1 hvc hkv1 field hf_lt64 ⟨hval_san⟩ hhcr32 doSync
          have hbody_eq : (do
              let s3' ← vcpu.reg_set st (L.wr s (stA (L.curW s)) sched.TS_RESTART) vc field ⟨hval_san⟩
              let s4 ← if doSync then vcpu.sync_vgic_status st s3' vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3 else ok s3'
              ok (core.result.Result.Ok (), s4, a1)) =
                ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a3) := by
            rw [show (decide (g = 3#u64)) = fl4GicV3 from hgb] at hb
            by_cases h1' : field = fl4_abi.consts.vcpu_reg.VGIC_HCR
            · have hds : doSync = true := hsync_eq.1 (Or.inl h1')
              subst h1'; simp only [↓reduceIte] at hb; simp only [hds, ↓reduceIte]; exact hb
            · by_cases h2' : field = fl4_abi.consts.vcpu_reg.VGIC_VMCR
              · have hds : doSync = true := hsync_eq.1 (Or.inr h2')
                subst h2'; simp only [h1', ↓reduceIte] at hb; simp only [hds, ↓reduceIte]; exact hb
              · have hds : doSync = false := by
                  cases hd : doSync
                  · rfl
                  · exfalso; rcases hsync_eq.2 hd with e | e <;> contradiction
                simp only [h1', h2', ↓reduceIte] at hb; simp only [hds, Bool.false_eq_true, ↓reduceIte, bind_ok]; exact hb
          obtain ⟨s4, hrun_wr, hsnap4, hw4, hvt4, hext4⟩ := spec_ex_fd hstep
          rw [← Aeneas.Std.bind_assoc] at hbody_eq
          rw [hrun_wr, bind_ok] at hbody_eq
          obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hbody_eq)
          set v1 := fl4VcpuRegSet field.val hval_san v
          set v2 := if doSync then syncVgicStatus v1 fl4NumLrs fl4GicV3 else v1
          set σ3 := updKSc (stUpdA σ σ.curThread x .restart) (specPtr vc) (.archObj (.vcpu v2))
          have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.writeReg (specPtr vc) field.val hval_san))).run
              (stUpdA σ σ.curThread x .restart)).1 := by
            unfold fl4ArchPerformInvocation NonDetE.liftE
            change (Except.ok [], σ3) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val hval_san) >>= _) _).1
            have hpf := fl4PerformVcpuInv_writeReg_eqA field.val hval_san J1.curVcpuNone hkv1
            have hne_lr : ¬ (field.val ≥ vrVgicLr0) := by unfold vrVgicLr0; omega
            simp only [hnot_ap, hne_lr, false_or, ↓reduceIte] at hpf
            rw [nd_bind_oneSc hpf]
            simp only [σ3, v2, v1, doSync, decide_eq_true_eq]
            exact Set.mem_singleton _
          obtain ⟨Ac', sysl', symL', bxi', us', j7'⟩ := hfin_mk σ3
          exact ⟨σ3, Ac', hperf, J1.of_vcpuNonLinkWrA hvc hkv1 hvt4 hext4 hw4 hAR1 hsnap4 sysl' symL' bxi' us' j7'⟩
        by_cases hg3 : g = 3#u64
        · have hfl : fl4GicV3 = true := by change Fl4SpecA64.config_ARM_GIC_V3 = true; rw [← hgb, decide_eq_true hg3]
          rw [if_pos hg3] at hdec
          obtain ⟨σ3, Ac', hperf, hJ3'⟩ := hwrite_body (by simp [hfl]) hdec
          exact ⟨x, field.val, hval_san, σ3, Ac', hkx, hpin, hst_spec, hperf, hJ3'⟩
        · have hfl : fl4GicV3 = false := by change Fl4SpecA64.config_ARM_GIC_V3 = false; rw [← hgb, decide_eq_false hg3]
          rw [if_neg hg3, vcpu_is_vgic_ap1r_eqA field, bind_ok] at hdec
          by_cases hap : fl4IsVgicAp1r field.val = true
          · rw [if_pos hap] at hdec
            obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hdec)
            have hperf : (.ok [], stUpdA σ σ.curThread x .restart) ∈
                ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.writeReg (specPtr vc) field.val hval_san))).run
                  (stUpdA σ σ.curThread x .restart)).1 := by
              unfold fl4ArchPerformInvocation NonDetE.liftE
              change (Except.ok [], _) ∈ ((fl4PerformVcpuInv (.writeReg (specPtr vc) field.val hval_san) >>= _) _).1
              have hpf := fl4PerformVcpuInv_writeReg_eqA field.val hval_san J1.curVcpuNone hkv1
              simp only [hfl, Bool.false_eq_true, not_false_eq_true, hap, and_self, ↓reduceIte] at hpf
              rw [nd_bind_oneSc hpf]; exact Set.mem_singleton _
            exact ⟨x, field.val, hval_san, stUpdA σ σ.curThread x .restart, Ac, hkx, hpin, hst_spec, hperf,
              { J1 with j := ⟨{ J1.j.1 with ar := hAR1 }, J1.j.2⟩ }⟩
          · rw [if_neg hap] at hdec
            obtain ⟨σ3, Ac', hperf, hJ3'⟩ := hwrite_body (by simp [hfl, hap]) hdec
            exact ⟨x, field.val, hval_san, σ3, Ac', hkx, hpin, hst_spec, hperf, hJ3'⟩

/-- **Label 61 (`ARMVCPUInjectIRQ`)** at a syscall entry (`JSyscallA → JStage3A`, Plan B `hpin`). -/
theorem JSyscallA.vcpuInjectIrqA {ar : machine.Arch A}
  (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
  (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
    (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
  (hfm : A64FrameMasks st s) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
  (C8 : Vcpu8bCA st Z s σ) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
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
  (hlbl : fl4LabelOf mi.miLabel = archL .armVCPUInjectIRQ)
  (hlen : length.val = args.length)
  (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
  (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPUInjectIRQ length slot (.Vcpu vc)
    blk call don fp buf extra = ok (core.result.Result.Ok (), s3, a3)) :
  ∃ (x : Fl4SpecA64.Tcb) (idx : Nat) (lr : Fl4SpecA64.Data) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
    σ.kheap σ.curThread = some (.tcb x) ∧
    VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.injectIrq (specPtr vc) idx lr))) ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
    (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.injectIrq (specPtr vc) idx lr))).run
      (stUpdA σ σ.curThread x .restart)).1 ∧
    JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m := by
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J3.j7
  have hpl := J3.vcPlacedA W
  have C := J.vcpuDecCtxA W C8 hCs hCsN h1 hvc
  have RS := J3.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hCs128 : ∀ c ∈ Z.Cs, c.val < 128 := by
    obtain ⟨n0, -, hn128, hcn⟩ := J3.j.1.csN; intro c hc; have := (hcn c).1 hc; omega
  have hdec0 := hdec
  unfold syscall.decode_invocation at hdec
  rw [show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  dsimp only at hdec; unfold vcpu.decode at hdec
  simp only [fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUSetTCB] at hdec
  rw [if_neg (by decide), if_pos trivial] at hdec
  unfold vcpu.decode_inject_irq at hdec
  by_cases hlen1 : length < 1#u64
  · rw [if_pos hlen1] at hdec; simp [error.truncated, bind_ok] at hdec
  rw [if_neg hlen1, show sched.cur_thread st s = ok (L.curW s) from eq_of_spec_fd (sched.cur_thread.spec s), bind_ok] at hdec
  have hge1 : 1 ≤ args.length := by have : ¬ length.val < 1 := hlen1; omega
  cases hargs_eq : args with
  | nil => simp [hargs_eq] at hge1
  | cons mr0 rest =>
    rw [hargs 0#u64 mr0 (by simp [hargs_eq]), bind_ok] at hdec
    have hsh16 : (mr0 >>> 16#i32) = ok ⟨mr0.bv >>> 16⟩ := u64_shr_okA mr0 16#i32 (by decide) (by decide)
    have hsh24 : (mr0 >>> 24#i32) = ok ⟨mr0.bv >>> 24⟩ := u64_shr_okA mr0 24#i32 (by decide) (by decide)
    have hsh32 : (mr0 >>> 32#i32) = ok ⟨mr0.bv >>> 32⟩ := u64_shr_okA mr0 32#i32 (by decide) (by decide)
    obtain ⟨g, hg, hgb⟩ := hP.gic a
    simp only [lift_okA, bind_ok, hsh16, hsh24, hsh32, vcpu_num_lrs_eqA hP a, hg] at hdec
    set virq : U64 := mr0 &&& 65535#u64
    set priority : U64 := ⟨mr0.bv >>> 16⟩ &&& 255#u64
    set group : U64 := ⟨mr0.bv >>> 24⟩ &&& 255#u64
    set index : U64 := ⟨mr0.bv >>> 32⟩ &&& 255#u64
    by_cases hidx_ge : index ≥ ⟨BitVec.ofNat 64 fl4NumLrs⟩
    · rw [if_pos hidx_ge] at hdec; unfold error.range at hdec; simp [bind_ok] at hdec
    rw [if_neg hidx_ge] at hdec
    have hidx_lt : index.val < fl4NumLrs := by
      have h1' : ¬ (fl4NumLrs ≤ index.val) := by
        intro hle; apply hidx_ge
        change (BitVec.ofNat 64 fl4NumLrs).toNat ≤ index.val
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fl4NumLrs_le_16; omega)]; exact hle
      omega
    by_cases hgrp_gt : group > 1#u64
    · rw [if_pos hgrp_gt] at hdec; unfold error.range at hdec; simp [bind_ok] at hdec
    rw [if_neg hgrp_gt] at hdec
    have hgrp_ok : ¬ (group.bv > 1) := hgrp_gt
    -- Collapse the `virq > 1019` branch split
    have hbody_and_ok : ¬ (virq.bv > 1019 ∧ ¬ (fl4GicV3 = true ∧ virq.bv ≥ 8192)) ∧
        (do
          let (s1, a1) ← vcpu.stall_vcpu st ar s a vc
          let lr_reg ← lift (core.num.U64.wrapping_add fl4_abi.consts.vcpu_reg.VGIC_LR0 index)
          let cur ← vcpu.reg_get st s1 vc lr_reg
          let b ← vcpu.lr_is_empty cur (g = 3#u64)
          if b then do
            let lr ←
              if g = 3#u64 then do
                let i4 ← 1#u64 <<< 62#i32; let i5 ← lift (group &&& 1#u64); let i6 ← i5 <<< 60#i32
                let i7 ← lift (i4 ||| i6); let i8 ← lift (priority &&& 255#u64); let i9 ← i8 <<< 48#i32
                let i10 ← lift (i7 ||| i9); let i11 ← 1#u64 <<< 41#i32; let i12 ← lift (i10 ||| i11)
                ok (i12 ||| virq)
              else do
                let i4 ← lift (group &&& 1#u64); let i5 ← i4 <<< 30#i32; let i6 ← 1#u64 <<< 28#i32
                let i7 ← lift (i5 ||| i6); let i8 ← lift (priority &&& 31#u64); let i9 ← i8 <<< 23#i32
                let i10 ← lift (i7 ||| i9); let i11 ← 1#u64 <<< 19#i32; let i12 ← lift (i10 ||| i11)
                let i13 ← lift (virq &&& 1023#u64); ok (i12 ||| i13)
            let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
            let s3' ← vcpu.reg_set st s2 vc lr_reg lr
            let s4 ← vcpu.sync_vgic_status st s3' vc ⟨BitVec.ofNat 64 fl4NumLrs⟩ (g = 3#u64)
            ok (core.result.Result.Ok (), s4, a1)
          else ok (core.result.Result.Err (error.Exc.Sys error.SysError.DeleteFirst), s1, a1)) =
        ok (core.result.Result.Ok (), s3, a3) := by
      by_cases hgt : virq > 1019#u64
      · rw [if_pos hgt] at hdec
        by_cases hg3 : g = 3#u64
        · have hfl : fl4GicV3 = true := by change Fl4SpecA64.config_ARM_GIC_V3 = true; rw [← hgb, decide_eq_true hg3]
          rw [if_pos hg3] at hdec
          by_cases hlpi : virq ≥ 8192#u64
          · rw [if_pos hlpi] at hdec; exact ⟨fun h => h.2 ⟨hfl, hlpi⟩, by simpa only [lift_okA, bind_ok] using hdec⟩
          · rw [if_neg hlpi] at hdec; unfold error.range at hdec; simp [bind_ok] at hdec
        · rw [if_neg hg3] at hdec; unfold error.range at hdec; simp [bind_ok] at hdec
      · rw [if_neg hgt] at hdec; exact ⟨fun h => hgt h.1, by simpa only [lift_okA, bind_ok] using hdec⟩
    obtain ⟨hvirq_ok, hbody⟩ := hbody_and_ok
    obtain ⟨⟨s1, a1⟩, hst_eq, hs1_eq, hAR1⟩ := spec_ex_fd (stall_vcpu_localA hAK J3.j.1.ar vc C.hStallT C.hStallC)
    dsimp only at hs1_eq hAR1; rw [hs1_eq] at hst_eq
    rw [hst_eq, bind_ok_pairA] at hbody
    rw [lift_okA, bind_ok] at hbody
    have hlrs16 := fl4NumLrs_le_16
    have hlr_reg_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index).val = vrVgicLr0 + index.val := by
      rw [wa_valP]; have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    have hlr_lt64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index).val < 64 := by
      rw [hlr_reg_val]; unfold vrVgicLr0; omega
    have hlr_eq : wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index = ⟨BitVec.ofNat 64 (vrVgicLr0 + index.val)⟩ := by
      apply UScalar.eq_of_val_eq; rw [hlr_reg_val]
      change _ = (BitVec.ofNat 64 _).toNat
      rw [BitVec.toNat_ofNat]; unfold vrVgicLr0; exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hlr_eq, vcpu_reg_get_eqA s vc (by unfold vrVgicLr0; omega), bind_ok,
        show (decide (g = 3#u64)) = fl4GicV3 from hgb, vcpu_lr_is_empty_eqA _ fl4GicV3, bind_ok] at hbody
    obtain ⟨v, hkv, -, -⟩ := J3.j.2.1.obj vc hvc
    have hcur_bv : (L.mem s (vcpuRegWA vc (vrVgicLr0 + index.val))).bv =
        fl4VcpuRegGet v (vrVgicLr0 + index.val) :=
      (J3.vcSnap.snap vc hvc v hkv).1 (vrVgicLr0 + index.val) (by unfold vrVgicLr0; omega)
    rw [hcur_bv] at hbody
    by_cases hemp : lrIsEmpty (fl4VcpuRegGet v (vrVgicLr0 + index.val)) fl4GicV3 = true
    · rw [if_pos hemp, vcpu_inject_lr_eqA virq priority group g hgb, bind_ok] at hbody
      have hvc_st : ∀ u ∈ Z.V, stA (L.curW s) ≠ u ∧ stA (L.curW s) ≠ wa u 24#u64 := fun u hu =>
        ⟨by rw [stA_eq_wa]; have := hpl.disj_tcb u hu _ J3.sr.curT 0#u64 3328#u64 (by simp) (by simp)
            have h0 : wa u 0#u64 = u := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
            rw [h0] at this; exact this.symm,
         by rw [stA_eq_wa]; exact (hpl.disj_tcb u hu _ J3.sr.curT 24#u64 3328#u64 (by simp) (by simp)).symm⟩
      obtain ⟨_, _, _, _, hpl_rs⟩ := RS.pl
      obtain ⟨x, hkx, hst_ok, hst_spec, J1, -, -, -⟩ :=
        J3.of_restartCurA hpl_rs J3.symL RS.run hnvm RS.cur RS.vs hvc_st
      obtain ⟨Pt1, Ub1, Pp1, Tb1, Hr1, Te1, Kt1, Lv1, Re1, bits1, KLv1, W1⟩ := J7A.unp J1.j7
      have hV1 := J1.vcpuRelA W1 (vcpu8bCA_of_restartA J3 hpl C8 hkx) hCsN
      have hksFit1 : (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)).val + ksSizeA ≤ 2 ^ 64 := J1.j.1.ksFit
      have hIdle1 : ∀ c ∈ Z.Cs, L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
          (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc =>
        J1.j.1.idleT c hc
      have hne_vc_ct : specPtr vc ≠ σ.curThread := fun h => by rw [h, hkx] at hkv; cases hkv
      have hkv1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr vc) = some (.archObj (.vcpu v)) := by
        unfold stUpdA setObjA; simp [Function.update, hne_vc_ct, hkv]
      simp only [hst_ok, bind_ok] at hbody
      set lrW := fl4InjectLr virq.bv priority.bv group.bv fl4GicV3
      have hstep := vcpu_reg_sync_wrA hV1 hksFit1 hCs128 hIdle1 hvc hkv1
        (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 index) hlr_lt64 ⟨lrW⟩
        (fun h => by rw [hlr_reg_val] at h; unfold vrVgicLr0 vrVgicHcr at h; omega) true
      simp only [↓reduceIte] at hstep
      rw [hlr_reg_val, hlr_eq] at hstep
      obtain ⟨s4, hrun_wr, hsnap4, hw4, hvt4, hext4⟩ := spec_ex_fd hstep
      rw [← Aeneas.Std.bind_assoc] at hbody
      rw [hrun_wr, bind_ok] at hbody
      obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj (okinj hbody)
      set v2 := syncVgicStatus (fl4VcpuRegSet (vrVgicLr0 + index.val) lrW v) fl4NumLrs fl4GicV3
      set σ3 := updKSc (stUpdA σ σ.curThread x .restart) (specPtr vc) (.archObj (.vcpu v2))
      have hd_arch (cptr : CapRef) : (fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf mi.miLabel)
          ((mr0 :: rest).map UScalar.bv) cptr sl (.vcpuCap (specPtr vc)) excaps).run σ =
          ({(.ok (.vcpu (.injectIrq (specPtr vc) index.val lrW)), σ)}, False) := by
        rw [hlbl]; unfold fl4ArchDecodeInvocation; simp only [archL, ↓reduceIte]
        have hd' : (decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) ((mr0 :: rest).map UScalar.bv)).run σ =
            ({(.ok (.injectIrq (specPtr vc) index.val lrW), σ)}, False) := by
          unfold decodeFl4VcpuInjectIrq
          have hni : ¬ (((mr0.bv >>> 32) &&& 0xff).toNat ≥ fl4NumLrs) := by change ¬ (index.val ≥ fl4NumLrs); omega
          rw [ndE_whenE_falseA (by simp), ndE_whenE_falseA (by simpa [the] using hni),
              ndE_whenE_falseA (by simpa [the, group] using hgrp_ok),
              ndE_whenE_falseA (by simpa [the, virq] using hvirq_ok)]
          have hidx_eq : ((the ((mr0 :: rest).map UScalar.bv)[0]? >>> 32) &&& 0xff).toNat = index.val := rfl
          rw [ndE_liftE_bindA _ _ _ () (fl4VcpuFlush_noneA J3.curVcpuNone (specPtr vc)),
              hidx_eq,
              ndE_liftE_bindA _ _ _ (fl4VcpuRegGet v (vrVgicLr0 + index.val))
                (fl4VcpuGet_eqA (vrVgicLr0 + index.val) hkv)]
          exact ndE_unlessE_trueA hemp _ _ _
        unfold NonDetE.liftME
        change ((decodeFl4VcpuInjectIrq (Z := Unit) (specPtr vc) _).run >>= _) σ = _
        rw [nd_bind_oneSc hd']; rfl
      have hpin : VcpuDecPinA call Z.th σ slot (.invokeArchObject (.vcpu (.injectIrq (specPtr vc) index.val lrW))) :=
        ⟨mi, sl, .archObjectCap (.vcpuCap (specPtr vc)), excaps, buffer, (mr0 :: rest).map UScalar.bv,
          hargs_eq ▸ hfp, fun cptr => fl4DecodeInvocation_vcpu_of_archA (by simpa [fl4ArchDecodeInvocation, hlbl] using hd_arch cptr)⟩
      have hperf : (.ok [], σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.vcpu (.injectIrq (specPtr vc) index.val lrW))).run
          (stUpdA σ σ.curThread x .restart)).1 := by
        unfold fl4ArchPerformInvocation NonDetE.liftE
        change (Except.ok [], σ3) ∈ ((fl4PerformVcpuInv (.injectIrq (specPtr vc) index.val lrW) >>= _) _).1
        rw [nd_bind_oneSc (fl4PerformVcpuInv_injectIrq_eqA index.val lrW hkv1)]
        exact Set.mem_singleton _
      obtain ⟨-, Ac', sysl', symL', bxi', us', j7'⟩ :=
        J.decodeFinA hA hM hPl hfm hslot hcov hcap hext hSC
          (by simp [DecArmS1aEnt, DecArmQH]) (fun _ h => by cases h) (fun _ h => by cases h)
          hdec0 σ3 m
      exact ⟨x, index.val, lrW, σ3, Ac', hkx, hpin, hst_spec, hperf,
        J1.of_vcpuNonLinkWrA hvc hkv1 hvt4 hext4 hw4 hAR1 hsnap4 sysl' symL' bxi' us' j7'⟩
    · rw [if_neg hemp] at hbody; exact absurd (okinj hbody) (by simp)

end arms

end
end Fl4ProofsA64.P3

